module

public import Excitation.MatrixView

/-!
The domain and codomain in (1.1) as subtypes, with Lebesgue measurability
on the half-line itself. Restricting a signal or extending it arbitrarily
to negative times preserves the moving windows and the transition matrix.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix WithLp
open scoped Matrix.Norms.L2Operator

namespace Excitation

abbrev NonnegativeTime := Ici (0 : ℝ)
abbrev HalfLineSignal := NonnegativeTime → Icc (0 : ℝ) 1

/-- Lebesgue measure on the nonnegative half-line. -/
def halfLineVolume : Measure NonnegativeTime := Measure.comap Subtype.val (volume : Measure ℝ)

/-- Measurability is with respect to the completion of Lebesgue measure.
The window here is a closed subset of the domain of the signal. -/
def HalfLinePE (window ratio : ℝ) (levels : HalfLineSignal) : Prop :=
  NullMeasurable levels halfLineVolume ∧
    ∀ start : NonnegativeTime, ratio * window ≤
      ∫ time in {x : NonnegativeTime | (start : ℝ) ≤ x.val ∧ x.val ≤ start.val + window},
        (levels time : ℝ) ∂halfLineVolume

/-- One particular extension for writing the differential equation. -/
def extendLevels (levels : HalfLineSignal) (time : ℝ) : ℝ :=
  if positive : 0 ≤ time then levels ⟨time, positive⟩ else 0

/-- Restriction also records the pointwise range at every nonnegative time. -/
def restrictLevels {signal : ℝ → ℝ} (valid : Signal signal) : HalfLineSignal :=
  fun time => ⟨signal time, valid.2 time time.property⟩

variable {signal : ℝ → ℝ} {levels : HalfLineSignal} {window ratio rate : ℝ}

/-- Agreement places no constraint on the negative real axis. -/
def Agrees (signal : ℝ → ℝ) (levels : HalfLineSignal) : Prop :=
  ∀ time : NonnegativeTime, signal time.val = (levels time : ℝ)

theorem extend_agrees (levels : HalfLineSignal) : Agrees (extendLevels levels) levels := by
  intro time
  simp only [extendLevels, dite_eq_left (show 0 ≤ time.val from time.property)]

theorem restrict_agrees (valid : Signal signal) : Agrees signal (restrictLevels valid) :=
  fun _ => rfl

theorem Agrees.measurable (same : Agrees signal levels) :
    Signal signal ↔ NullMeasurable levels halfLineVolume := by
  have eq : signal ∘ (Subtype.val : NonnegativeTime → ℝ) =
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ levels := funext same
  have iff : AEMeasurable signal (volume.restrict (Ici 0)) ↔
      AEMeasurable levels halfLineVolume := by
    rw [aemeasurable_restrict_iff_comap_subtype measurableSet_Ici, eq,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).aemeasurable_comp_iff]
    rfl
  refine ⟨fun valid => (iff.mp valid.1).nullMeasurable, fun valid =>
    ⟨iff.mpr valid.aemeasurable, ?_⟩⟩
  intro time ht
  exact (same ⟨time, ht⟩).symm ▸ (levels ⟨time, ht⟩).property

theorem Agrees.window_integral (same : Agrees signal levels) (hw : 0 < window) (start : NonnegativeTime) :
    (∫ time in start.val..start.val + window, signal time) =
      ∫ time in {x : NonnegativeTime | start.val ≤ x.val ∧ x.val ≤ start.val + window},
        (levels time : ℝ) ∂halfLineVolume := by
  have sub : Icc start.val (start.val + window) ⊆ Ici (0 : ℝ) :=
    fun _ member => (show 0 ≤ start.val from start.property).trans member.1
  have mass := (MeasurableEmbedding.subtype_coe (measurableSet_Ici (a := (0 : ℝ)))).setIntegral_map
    (μ := halfLineVolume) signal (Icc start.val (start.val + window))
  have map : Measure.map (Subtype.val : NonnegativeTime → ℝ) halfLineVolume =
      volume.restrict (Ici 0) := map_comap_subtype_coe measurableSet_Ici _
  rw [map, Measure.restrict_restrict_of_subset sub] at mass
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hw.le),
    ← integral_Icc_eq_integral_Ioc, mass]
  simp only [show ∀ x : NonnegativeTime, signal x.val = (levels x : ℝ) from same]
  rfl

theorem Agrees.pe (same : Agrees signal levels) (hw : 0 < window) :
    PE window ratio signal ↔ HalfLinePE window ratio levels := by
  constructor
  · rintro ⟨valid, all⟩
    refine ⟨same.measurable.mp valid, fun start => ?_⟩
    rw [← same.window_integral hw start]
    exact all start start.property
  · rintro ⟨valid, all⟩
    refine ⟨same.measurable.mpr valid, fun start nonneg => ?_⟩
    exact (all ⟨start, nonneg⟩).trans_eq (same.window_integral hw ⟨start, nonneg⟩).symm

variable {dim : ℕ} {plant : RealMatrix dim} {input gain : Coordinates dim}

theorem half_line_ae_iff (start stop : NonnegativeTime) (predicate : ℝ → Prop) :
    (∀ᵐ time ∂volume.restrict (Icc start.val stop.val), predicate time) ↔
      ∀ᵐ time ∂halfLineVolume.restrict (Icc start stop), predicate time.val := by
  have sub : Icc start.val stop.val ⊆ Ici (0 : ℝ) :=
    fun _ member => (show 0 ≤ start.val from start.property).trans member.1
  have map : Measure.map (Subtype.val : NonnegativeTime → ℝ) halfLineVolume =
      volume.restrict (Ici 0) := map_comap_subtype_coe measurableSet_Ici _
  rw [← Measure.restrict_restrict_of_subset sub, ← map, ae_restrict_iff' measurableSet_Icc,
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).ae_map_iff,
    ae_restrict_iff' measurableSet_Icc]
  rfl

/-- Transition using one extension. Its differential equation and independence of
the extension are proved below. -/
def halfLineTransition (plant : RealMatrix dim) (input gain : Coordinates dim)
    (valid : NullMeasurable levels halfLineVolume) {start stop : NonnegativeTime} (ordered : start ≤ stop) :
    RealMatrix dim :=
  matrixTransition plant input gain ((extend_agrees levels).measurable.mpr valid)
    (show 0 ≤ start.val from start.property) (show start.val ≤ stop.val from ordered)

/-- An arbitrary extension yields the same matrix on every interval in the domain. -/
theorem Agrees.transition_eq (same : Agrees signal levels) (valid : Signal signal)
    (plant : RealMatrix dim) (input gain : Coordinates dim)
    {start stop : NonnegativeTime} (ordered : start ≤ stop) :
    matrixTransition plant input gain valid (show 0 ≤ start.val from start.property)
      (show start.val ≤ stop.val from ordered) =
    halfLineTransition plant input gain (same.measurable.mp valid) ordered := by
  have hs : 0 ≤ start.val := start.property
  have le : start.val ≤ stop.val := ordered
  have extValid := (extend_agrees levels).measurable.mpr (same.measurable.mp valid)
  unfold matrixTransition halfLineTransition
  apply congrArg (matrixAction dim).symm
  ext initial : 1
  obtain ⟨path, sol⟩ := trajectory_exists (matrixAction dim plant) (toLp 2 input)
    (rowOf gain) valid hs le initial
  rw [← sol.endpoint valid hs le]
  apply Trajectory.endpoint _ extValid hs le
  refine ⟨sol.1, sol.2.1, ?_⟩
  intro left right hl hm hr
  rw [sol.2.2 left right hl hm hr]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hm]
  intro time member
  have nonneg := (hs.trans hl).trans member.1
  have eq : signal time = extendLevels levels time :=
    (same ⟨time, nonneg⟩).trans (extend_agrees levels ⟨time, nonneg⟩).symm
  simp only [eq]

/-- The original differential equation with the time of evaluation in the
half-line itself. The equation is required almost everywhere on [start, stop]. -/
theorem half_line_transition_spec (plant : RealMatrix dim) (input gain : Coordinates dim)
    (valid : NullMeasurable levels halfLineVolume) {start stop : NonnegativeTime} (ordered : start ≤ stop)
    (initial : Coordinates dim) :
    let solves := fun path : ℝ → State dim =>
      AbsolutelyContinuousOnInterval path start.val stop.val ∧ path start.val = toLp 2 initial ∧
        ∀ᵐ time ∂halfLineVolume.restrict (Icc start stop),
          HasDerivAt path (matrixAction dim (plant - (levels time : ℝ) • Matrix.vecMulVec input gain)
            (path time.val)) time.val
    ∃ path, solves path ∧
      ofLp (path stop.val) = halfLineTransition plant input gain valid ordered *ᵥ initial ∧
      ∀ other, solves other → EqOn path other (Icc start.val stop.val) := by
  have sol := matrix_transition_spec plant input gain
    ((extend_agrees levels).measurable.mpr valid)
    (show 0 ≤ start.val from start.property) (show start.val ≤ stop.val from ordered) initial
  simpa only [halfLineTransition, half_line_ae_iff start stop,
    show ∀ t : NonnegativeTime, extendLevels levels t.val = (levels t : ℝ) from extend_agrees levels]
    using sol

/-- Equation (1.3), quantifying only signals with the literal domain and codomain. -/
def HalfLineAttainable (plant : RealMatrix dim) (input : Coordinates dim)
    (window ratio rate : ℝ) : Prop :=
  ∃ (gain : Coordinates dim) (prefactor : ℝ),
    ∀ levels (pe : HalfLinePE window ratio levels) (start stop : NonnegativeTime) (ordered : start ≤ stop),
      ‖halfLineTransition plant input gain pe.1 ordered‖ ≤
        prefactor * Real.exp (-rate * (stop.val - start.val))

theorem matrix_iff_half_line (hw : 0 < window) :
    MatrixAttainable plant input window ratio rate ↔
      HalfLineAttainable plant input window ratio rate := by
  constructor
  · rintro ⟨gain, prefactor, bound⟩
    refine ⟨gain, prefactor, fun levels pe start stop ordered => ?_⟩
    exact bound (extendLevels levels) (((extend_agrees levels).pe hw).mpr pe)
      start.val stop.val start.property ordered
  · rintro ⟨gain, prefactor, bound⟩
    refine ⟨gain, prefactor, fun signal pe start stop hs ordered => ?_⟩
    have same := restrict_agrees pe.1
    have le : (⟨start, hs⟩ : NonnegativeTime) ≤ ⟨stop, hs.trans ordered⟩ := ordered
    have estimate := bound _ ((same.pe hw).mp pe) _ _ le
    rw [same.transition_eq pe.1 plant input gain le]
    exact estimate

def halfLineRateSup (plant : RealMatrix dim) (input : Coordinates dim) (window ratio : ℝ) : EReal :=
  sSup ((fun rate : ℝ => (rate : EReal)) '' {rate | HalfLineAttainable plant input window ratio rate})

theorem matrix_sup_half_line (plant : RealMatrix dim) (input : Coordinates dim)
    (hw : 0 < window) (ratio : ℝ) :
    matrixRateSup plant input window ratio = halfLineRateSup plant input window ratio := by
  simp only [matrixRateSup, halfLineRateSup, matrix_iff_half_line hw]

def HalfLineCritical (sequence : ℕ → ℝ) : Prop :=
  sequence 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      sequence dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < sequence dim) ∧
      ∀ (plant : RealMatrix dim) (input : Coordinates dim), (kalman plant input).det ≠ 0 →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            halfLineRateSup plant input window ratio = ⊤ ↔ sequence dim < ratio) ∧
          ∃ bound : ℝ, ∀ rate : ℝ,
            HalfLineAttainable plant input window (sequence dim) rate → rate ≤ bound

theorem matrix_critical_half_line (sequence : ℕ → ℝ) :
    MatrixCritical sequence ↔ HalfLineCritical sequence := by
  simp (config := {contextual := true}) only [MatrixCritical, HalfLineCritical, matrix_sup_half_line,
    matrix_iff_half_line]

/-- The entire Theorem 1.1 with the signal and both time variables on the half-line. -/
def HalfLineResult : Prop :=
  ∃ (sequence : ℕ → ℝ) (limit : ℝ), HalfLineCritical sequence ∧ 1 < limit ∧
    Filter.Tendsto (fun dim : ℕ => (dim : ℝ) * (1 - sequence dim))
      Filter.atTop (nhds limit) ∧
    ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
      ∀ precision : ℚ, 0 < precision →
        Encloses sequence limit precision (algorithm (precision.num.toNat, precision.den))

theorem main_iff_half_line : MainResult ↔ HalfLineResult := by
  rw [main_iff_matrix]
  simp only [MatrixResult, HalfLineResult, matrix_critical_half_line]

end Excitation
