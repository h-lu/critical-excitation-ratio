module

public import Excitation.Literal
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Coordinate interpretation of the independent statement. The norm on square
matrices in this file is the operator norm induced by the Euclidean norm.
-/

@[expose] public section
noncomputable section
open Matrix WithLp MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace Excitation

abbrev RealMatrix (dim : ℕ) := Matrix (Fin dim) (Fin dim) ℝ
abbrev Coordinates (dim : ℕ) := Fin dim → ℝ

abbrev matrixAction (dim : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin dim)

variable {dim : ℕ} {plant : RealMatrix dim} {input gain : Coordinates dim}
    {signal : ℝ → ℝ} {start stop window ratio rate : ℝ}

/-- Columns are the iterates b, Ab, through A^(n−1)b. -/
def kalman (plant : RealMatrix dim) (input : Coordinates dim) : RealMatrix dim :=
  Matrix.of (fun i j => ((plant ^ j.val) *ᵥ input) i)

theorem controllable_iff_kalman (plant : RealMatrix dim) (input : Coordinates dim) :
    Controllable (matrixAction dim plant) (toLp 2 input) ↔ (kalman plant input).det ≠ 0 := by
  let unpack := WithLp.linearEquiv 2 ℝ (Coordinates dim)
  let iterates (idx : Fin dim) := (matrixAction dim plant ^ idx.val) (toLp 2 input)
  have columns : unpack.toLinearMap ∘ iterates = (kalman plant input).col := by
    funext idx
    change ofLp ((matrixAction dim plant ^ idx.val) (toLp 2 input)) = _
    rw [← map_pow, ofLp_toEuclideanCLM, ofLp_toLp]
    rfl
  have injective : LinearMap.ker unpack.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr unpack.injective
  change LinearIndependent ℝ iterates ↔ _
  rw [← unpack.toLinearMap.linearIndependent_iff injective, columns,
    Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

def rowOf (gain : Coordinates dim) : Row dim :=
  (InnerProductSpace.toDual ℝ (State dim)) (toLp 2 gain)

def entriesOf (gain : Row dim) : Coordinates dim :=
  ofLp ((InnerProductSpace.toDual ℝ (State dim)).symm gain)

@[simp] theorem rowOf_entriesOf (gain : Row dim) : rowOf (entriesOf gain) = gain := by
  simp [rowOf, entriesOf]

@[simp] theorem entriesOf_rowOf (gain : Coordinates dim) : entriesOf (rowOf gain) = gain := by
  simp [rowOf, entriesOf]

theorem rowOf_apply (gain : Coordinates dim) (state : State dim) :
    rowOf gain state = gain ⬝ᵥ ofLp state := by
  obtain ⟨coords, rfl⟩ := WithLp.toLp_surjective 2 state
  rw [rowOf, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_toLp_toLp, ofLp_toLp,
    star_trivial, dotProduct_comm]

theorem matrix_closed_loop (plant : RealMatrix dim) (input gain : Coordinates dim)
    (level : ℝ) (point : State dim) :
    matrixAction dim (plant - level • Matrix.vecMulVec input gain) point =
      matrixAction dim plant point - (level * rowOf gain point) • toLp 2 input := by
  apply ofLp_injective 2
  rw [ofLp_toEuclideanCLM, sub_mulVec, smul_mulVec, vecMulVec_mulVec, ofLp_sub,
    ofLp_toEuclideanCLM, ofLp_smul, ofLp_toLp, rowOf_apply]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  change level * (input i * (gain ⬝ᵥ ofLp point)) = _
  ring

/-- The transition matrix for any Lebesgue measurable input on the half-line. -/
def matrixTransition (plant : RealMatrix dim) (input gain : Coordinates dim)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) : RealMatrix dim :=
  (matrixAction dim).symm
    (transition (matrixAction dim plant) (toLp 2 input) (rowOf gain) valid hs ordered)

theorem matrix_trajectory_iff {path : ℝ → State dim} {initial : State dim}
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    Trajectory (matrixAction dim plant) (toLp 2 input) (rowOf gain) signal start stop initial path ↔
      AbsolutelyContinuousOnInterval path start stop ∧ path start = initial ∧
        ∀ᵐ time ∂volume.restrict (Icc start stop),
          HasDerivAt path (matrixAction dim (plant - signal time • Matrix.vecMulVec input gain)
            (path time)) time := by
  simp only [matrix_closed_loop, trajectory_iff_ode valid hs ordered]

theorem matrix_endpoint {path : ℝ → State dim} {initial : State dim}
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (sol : Trajectory (matrixAction dim plant) (toLp 2 input) (rowOf gain)
      signal start stop initial path) :
    ofLp (path stop) = matrixTransition plant input gain valid hs ordered *ᵥ ofLp initial := by
  rw [← ofLp_toEuclideanCLM, matrixTransition, StarAlgEquiv.apply_symm_apply,
    sol.endpoint valid hs ordered]

theorem matrix_transition_norm (plant : RealMatrix dim) (input gain : Coordinates dim)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    ‖matrixTransition plant input gain valid hs ordered‖ =
      ‖transition (matrixAction dim plant) (toLp 2 input) (rowOf gain) valid hs ordered‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, matrixTransition, StarAlgEquiv.apply_symm_apply]

/-- Formula (1.3) in matrix coordinates. The prefactor is any real number. -/
def MatrixAttainable (plant : RealMatrix dim) (input : Coordinates dim)
    (window ratio rate : ℝ) : Prop :=
  ∃ (gain : Coordinates dim) (prefactor : ℝ),
    ∀ signal (pe : PE window ratio signal) start stop (hs : 0 ≤ start) (ordered : start ≤ stop),
      ‖matrixTransition plant input gain pe.1 hs ordered‖ ≤
        prefactor * Real.exp (-rate * (stop - start))

theorem attainable_iff_matrix :
    Attainable (matrixAction dim plant) (toLp 2 input) window ratio rate ↔
      MatrixAttainable plant input window ratio rate := by
  rw [attainable_iff_operator]
  constructor
  · rintro ⟨gain, prefactor, _, bound⟩
    refine ⟨entriesOf gain, prefactor, fun signal pe start stop hs ordered => ?_⟩
    rw [matrix_transition_norm, rowOf_entriesOf]
    exact bound signal pe start stop hs ordered
  · rintro ⟨gain, prefactor, bound⟩
    refine ⟨rowOf gain, max prefactor 0, le_max_right _ _, fun signal pe start stop hs ordered => ?_⟩
    rw [← matrix_transition_norm]
    exact (bound signal pe start stop hs ordered).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

def matrixRateSup (plant : RealMatrix dim) (input : Coordinates dim) (window ratio : ℝ) : EReal :=
  sSup ((fun rate : ℝ => (rate : EReal)) '' {rate | MatrixAttainable plant input window ratio rate})

theorem rateSup_matrix (plant : RealMatrix dim) (input : Coordinates dim) (window ratio : ℝ) :
    rateSup (matrixAction dim plant) (toLp 2 input) window ratio =
      matrixRateSup plant input window ratio := by
  simp only [rateSup, matrixRateSup, attainable_iff_matrix]

def MatrixCritical (sequence : ℕ → ℝ) : Prop :=
  sequence 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      sequence dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < sequence dim) ∧
      ∀ (plant : RealMatrix dim) (input : Coordinates dim), (kalman plant input).det ≠ 0 →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            matrixRateSup plant input window ratio = ⊤ ↔ sequence dim < ratio) ∧
          ∃ bound : ℝ, ∀ rate : ℝ,
            MatrixAttainable plant input window (sequence dim) rate → rate ≤ bound

theorem critical_iff_matrix (sequence : ℕ → ℝ) :
    Critical sequence ↔ MatrixCritical sequence := by
  constructor
  · rintro ⟨one, all⟩
    refine ⟨one, fun dim pos => ?_⟩
    obtain ⟨range, positive, statements⟩ := all dim pos
    refine ⟨range, positive, fun plant input det window hw => ?_⟩
    obtain ⟨law, bound, bounded⟩ := statements _ _
      ((controllable_iff_kalman plant input).mpr det) window hw
    refine ⟨fun ratio allowed => ?_, bound, fun rate attained =>
      bounded rate (attainable_iff_matrix.mpr attained)⟩
    rw [← rateSup_matrix, rateSup_eq_top_iff]
    exact law ratio allowed
  · rintro ⟨one, all⟩
    refine ⟨one, fun dim pos => ?_⟩
    obtain ⟨range, positive, statements⟩ := all dim pos
    refine ⟨range, positive, fun plant input controlled window hw => ?_⟩
    obtain ⟨mat, rfl⟩ := (matrixAction dim).surjective plant
    obtain ⟨coords, rfl⟩ := WithLp.toLp_surjective 2 input
    obtain ⟨law, bound, bounded⟩ := statements mat coords
      ((controllable_iff_kalman mat coords).mp controlled) window hw
    refine ⟨fun ratio allowed => ?_, bound, fun rate attained =>
      bounded rate (attainable_iff_matrix.mp attained)⟩
    change ArbitrarilyFast (matrixAction dim mat) (toLp 2 coords) window ratio ↔ _
    rw [← rateSup_eq_top_iff, rateSup_matrix]
    exact law ratio allowed

def MatrixResult : Prop :=
  ∃ (sequence : ℕ → ℝ) (limit : ℝ), MatrixCritical sequence ∧ 1 < limit ∧
    Filter.Tendsto (fun dim : ℕ => (dim : ℝ) * (1 - sequence dim))
      Filter.atTop (nhds limit) ∧
    ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
      ∀ precision : ℚ, 0 < precision →
        Encloses sequence limit precision (algorithm (precision.num.toNat, precision.den))

theorem main_iff_matrix : MainResult ↔ MatrixResult := by
  unfold MainResult MatrixResult
  simp only [critical_iff_matrix, effective_iff_rational]

/-- On every prescribed interval and for every initial vector, the matrix
in the uniform estimate acts by the endpoint of the unique solution of
the original almost-everywhere differential equation. -/
theorem matrix_transition_spec (plant : RealMatrix dim) (input gain : Coordinates dim)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (initial : Coordinates dim) :
    let solves := fun path : ℝ → State dim =>
      AbsolutelyContinuousOnInterval path start stop ∧ path start = toLp 2 initial ∧
        ∀ᵐ time ∂volume.restrict (Icc start stop),
          HasDerivAt path (matrixAction dim (plant - signal time • Matrix.vecMulVec input gain)
            (path time)) time
    ∃ path, solves path ∧
      ofLp (path stop) = matrixTransition plant input gain valid hs ordered *ᵥ initial ∧
      ∀ other, solves other → EqOn path other (Icc start stop) := by
  obtain ⟨path, sol⟩ := trajectory_exists (matrixAction dim plant) (toLp 2 input)
    (rowOf gain) valid hs ordered (toLp 2 initial)
  refine ⟨path, (matrix_trajectory_iff valid hs ordered).mp sol, ?_, fun other solves => ?_⟩
  · simpa only [ofLp_toLp] using matrix_endpoint valid hs ordered sol
  exact trajectory_unique valid hs ordered sol ((matrix_trajectory_iff valid hs ordered).mpr solves)

end Excitation
