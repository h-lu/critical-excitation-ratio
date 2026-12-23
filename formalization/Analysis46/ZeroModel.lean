module

public import Analysis46.ExchangeNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a r s c α : ℝ} {w : Block} {z y : ℂ}

theorem axis_mono (h : Exact w) (hz : z.re = 0) (hy : y.re = 0)
    (large : 1 ≤ ‖w.1‖ * ‖y‖) (le : ‖y‖ ≤ ‖z‖) :
    ‖factor w y‖ ≤ ‖factor w z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [axis_formula h hy,axis_formula h hz]
  refine pow_le_pow_left₀ (axis_nonneg ..) ?_ _
  apply le_of_sq_le_sq _ (axis_nonneg ..)
  rw [axis_sq,axis_sq]
  have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ ‖w.1‖*‖y‖)
    (mul_le_mul_of_nonneg_left le (norm_nonneg _)) 2
  apply add_le_add
  · rw [← neg_sub ((‖w.1‖*‖y‖)^2) 1,← neg_sub ((‖w.1‖*‖z‖)^2) 1,neg_sq,neg_sq]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (one_le_pow₀ large)) (sub_le_sub b le_rfl) 2
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq (sq_nonneg _)) (by norm_num)

theorem zero_norm (d : Data a 0 (eraseSet 0 α r) (additions L c s r))
    (hp : 0 < α) (hr : 0 < r) (hz : z.re = 0) :
    ‖exchange a 0 L α c s r z‖ =
      (‖retained L r (s*r) z‖ * ‖(1+r*z)^extraCount L c r‖)⁻¹ := by
  rw [norm_cancellation d hp hr hz]
  simp [blockProd,rest,model,mu,not_le.mpr (mul_pos hp hr)]

theorem exchange_zero (v : Valid true L) (hp : 0 < α)
    (hs : 0 < s) (hr : 0 < r) (d : Data a 0 (eraseSet 0 α r) (additions L c s r))
    (hz : z.re = 0) (big : 1 ≤ r*‖z‖) :
    ‖exchange a 0 L α c s r z‖ ≤ ‖exchange a 0 L α c s r (line 0 r⁻¹)‖ := by
  let y := line 0 r⁻¹
  have hy : y.re = 0 := line_re ..
  have ny : ‖y‖ = r⁻¹ := by rw [show y = line 0 r⁻¹ from rfl,line_zero_norm,abs_of_pos (by positivity)]
  have le : ‖y‖ ≤ ‖z‖ := ny.trans_le ((inv_le_iff_one_le_mul₀ hr).mpr (by rwa [mul_comm]))
  have on : r * ‖y‖ = 1 := by rw [ny,mul_inv_cancel₀ hr.ne']
  have n := mul_pos (norm_pos_iff.mpr (v.retained_ne r (mul_pos hs hr).le hy.ge))
    (zero_lt_one.trans_le (extra_one hr hy (extraCount L c r)))
  rw [zero_norm d hp hr hz,zero_norm d hp hr hy,← one_div,← one_div _]
  apply one_div_le_one_div_of_le n
  apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
  · rw [retained,retained,norm_prod,norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j hj
    have lr := ((v.cut_mem hr).mp hj).trans (norm_push (mul_pos hs hr).le (v.re j))
    exact axis_mono (v.pushed (mul_pos hs hr) j).2 hz hy
      (on.ge.trans (mul_le_mul_of_nonneg_right lr (norm_nonneg _))) le
  rw [norm_pow,norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simpa [factor] using axis_mono (realBlock hr).2 hz hy
    (by rw [show ((r:ℂ),false).1 = r from rfl,Complex.norm_of_nonneg hr.le,on]) le

end Pricing
