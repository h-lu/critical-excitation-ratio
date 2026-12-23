module

public import Analysis46.Denominator
public import Analysis46.Fourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Matrix
variable {m : ℕ} {b : X m} {k : Gain m} {D F : Op m} {z : ℂ} {N : Gauge (X m)}

def OrbitBound (D : Op m) (b : X m) := ∀ k : Gain m, Kernel (impulse D b k)

theorem orbit_of_flow (hd : FlowCap N D 0) (b : X m) : OrbitBound D b := by
  intro k
  refine ⟨(impulse_cont ..).continuousOn,‖k‖ * (N.inverse * N.size b),fun t ht => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (k.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (N.norm_le _).trans (mul_le_mul_of_nonneg_left (by simpa using hd t ht b) N.inverse_pos.le)

def stateLap (D : Op m) (b : X m) (z : ℂ) : CV m :=
  fun i => laplace (impulse D b (coordinate i)) z

theorem row_lap (good : OrbitBound D b) (hz : 0 < z.re) (k : Gain m) :
    row k ⬝ᵥ stateLap D b z = laplace (impulse D b k) z := by
  simp only [row,dotProduct,stateLap,laplace]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    funext t
    unfold impulse
    rw [readout_sum k]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coordinate_apply]
    ring
  intro i _
  exact ((good (coordinate i)).lap_int hz).const_mul _

theorem state_eq (good : OrbitBound D b) (hz : 0 < z.re) :
    pencil D z⁻¹ *ᵥ stateLap D b z = z⁻¹ • vec b := by
  have ne : z ≠ 0 := by intro eq; simp [eq] at hz
  rw [pencil,sub_mulVec,one_mulVec,smul_mulVec]
  funext i
  let k : Gain m := (coordinate i).comp D
  have hd (t : ℝ) : HasDerivAt (impulse D b (coordinate i)) (impulse D b k t) t :=
    (coordinate i).hasFDerivAt.comp_hasDerivAt t (evolve_point D b t)
  have e := laplace_deriv (good (coordinate i)) (good k) hd hz
  rw [show impulse D b (coordinate i) 0 = b i by simp [impulse]] at e
  change laplace (impulse D b (coordinate i)) z - z⁻¹ * (row k ⬝ᵥ stateLap D b z) =
    z⁻¹ * (b i : ℂ)
  rw [row_lap good hz]
  field_simp
  linear_combination e

theorem re_inv_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr (by intro e; simp [e] at hz))

theorem delta_ne (hd : FlowCap N D 0) (hz : 0 < z.re) : delta D z ≠ 0 := by
  let V : CM m := Matrix.of fun i j => z⁻¹ * stateLap D (axis j) z⁻¹ i
  have eq : pencil D z * V = 1 := by
    ext i j
    change (pencil D z *ᵥ (z⁻¹ • stateLap D (axis j) z⁻¹)) i = _
    have id := state_eq (orbit_of_flow hd (axis j)) (re_inv_pos hz)
    rw [inv_inv] at id
    rw [mulVec_smul,id,inv_smul_smul₀ (by intro e; simp [e] at hz)]
    exact (congrArg (fun M : CM m => M i j) (mat_one (m := m)))
  exact left_ne_zero_of_mul (show delta D z * V.det ≠ 0 by
    rw [delta,← Matrix.det_mul,eq,Matrix.det_one]; exact one_ne_zero)

theorem rank_lap (good : OrbitBound D b) (eq : F = D + k.smulRight b)
    (hz : 0 < z.re) (nz : delta D z⁻¹ ≠ 0) :
    1 - laplace (impulse D b k) z = delta F z⁻¹ / delta D z⁻¹ := by
  rw [eq,pencil_rank _ _ _ _ _ (state_eq good hz),row_lap good hz,mul_div_cancel_left₀ _ nz]

theorem finite_lap {a : ℝ} (good : OrbitBound (fixed a k) (actuator m))
    (hz : 0 < z.re) (nz : denom a k z⁻¹ ≠ 0) :
    1 - laplace (finiteKernel a k) z = transfer a k z⁻¹ := by
  have ok : delta (fixed a k) z⁻¹ ≠ 0 := by rwa [delta_fixed]
  rw [finiteKernel,rank_lap good (fixed_rank k a) hz ok,delta_free,delta_fixed,transfer]

theorem inverse_quotient (hd : FlowCap N (B k) 0) :
    Inverse (quotient k) (finiteKernel (d m) k) := by
  have good : OrbitBound (fixed (d m) k) (actuator m) := orbit_of_flow hd _
  refine ⟨good _,fun z hz => ?_⟩
  have ne : denom (d m) k z⁻¹ ≠ 0 := by
    rw [← delta_fixed]
    exact delta_ne hd (re_inv_pos hz)
  rw [finite_lap good hz ne,quotient_eq,inv_div]
  rfl

end Pricing
