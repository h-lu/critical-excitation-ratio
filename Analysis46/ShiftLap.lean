module

public import Analysis46.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Matrix

variable {m : ℕ} {N : Gauge (X m)} {D R : Op m} {k : Gain m} {s c : ℝ} {z : ℂ}

theorem Resolves.matrix (r : Resolves N s c D R) : mat R * pencil D s = 1 := by
  have eq : R * (1 - s • D) = 1 := by
    apply ContinuousLinearMap.ext
    exact r.left
  rw [pencil,← mat_smul,← mat_one,← mat_sub,← mat_mul,eq]

theorem Resolves.det (r : Resolves N s c D R) : delta D s ≠ 0 := by
  apply right_ne_zero_of_mul (a := (mat R).det)
  rw [delta,← Matrix.det_mul,r.matrix,Matrix.det_one]
  exact one_ne_zero

theorem Resolves.translate (r : Resolves N s c D R) (hs : Small s) (z : ℂ) :
    delta (yosida s R) z = delta D (s+z) / delta D s := by
  rw [eq_div_iff r.det,delta,delta,delta,← Matrix.det_mul]
  apply congrArg Matrix.det
  rw [r.correction hs,pencil,mat_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_assoc,r.matrix,Matrix.mul_one]
  rw [pencil,pencil,add_smul,sub_sub]

theorem delta_A (m : ℕ) (z : ℂ) : delta (A m) z = openPower m z := delta_free m (d m) z

theorem delta_B (k : Gain m) (z : ℂ) : delta (B k) z = denom (d m) k z := delta_fixed _ _ _

theorem quotient_delta (k : Gain m) (z : ℂ) :
    quotient k z = delta (B k) z / delta (A m) z := by
  rw [delta_A,delta_B,quotient_eq]

def shifted (k : Gain m) (s : ℝ) (z : ℂ) := quotient k s / quotient k (s+z)

theorem Frame.ne (f : Frame k s c) : quotient k s ≠ 0 := by
  rw [quotient_delta]
  exact div_ne_zero f.onOp.det f.off.det

theorem Frame.lap (f : Frame k s c) : Tracks (shifted k s) f.kernel := by
  refine ⟨f.valid,fun w hw => ?_⟩
  rw [kernel,rank_lap (orbit_of_flow f.braked _) f.rank hw (delta_ne f.braked (re_inv_pos hw)),
    drive,brake,f.off.translate f.small,f.onOp.translate f.small,shifted,
    quotient_delta,quotient_delta]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem Frame.lipschitz (f : Frame k s c) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖f.kernel y - f.kernel x‖ ≤ 3/s * (2/s) * ‖y-x‖ := by
  let g (t : ℝ) := f.out (f.brake (evolve f.brake t f.col))
  have der (t : ℝ) : HasDerivAt f.kernel (g t) t := by
    simpa only [zero_apply,zero_add] using!
      (hasDerivAt_const t f.out).clm_apply (evolve_point f.brake f.col t)
  refine (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (der t).hasDerivWithinAt) ?_ hx hy
  intro t ht
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_right _ (f.N.positive f.col_ne)
  have le : f.N.size (evolve f.brake t f.col) ≤ f.N.size f.col := by
    simpa using f.braked t ht f.col
  have pos := f.small.1
  rw [mul_assoc]
  exact (f.read_loose _).trans (mul_le_mul_of_nonneg_left
    ((f.onOp.contract f.small _).trans (mul_le_mul_of_nonneg_left le (by positivity)))
      (by positivity))

end Pricing
