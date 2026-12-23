module

public import Analysis46.Exchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a b r s c α β : ℝ} {z y : ℂ}

theorem norm_split (v : Valid true L) (a : ℝ) (hr : 0 < r) (hz : z.re = 0) :
    ‖product a L z‖ = ‖retained L r 0 z‖ * ‖blockProd (rest L r) z‖ := by
  change ‖Complex.exp (a*z) * blockProd L z‖ = _
  rw [v.split_old hr,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,hz,mul_zero,
    exp_zero,one_mul,norm_mul]

theorem norm_cancellation (d : Data a b (eraseSet b α r) (additions L c s r))
    (hp : 0 < α) (hr : 0 < r) (hz : z.re = 0) :
    ‖exchange a b L α c s r z‖ =
      (‖retained L r (s*r) z‖ *
        (‖blockProd (rest (model b) (α*r)) z‖ * ‖(1+r*z)^extraCount L c r‖))⁻¹ := by
  have m := model_valid d.pos
  have pos := norm_ne_zero_iff.mpr (m.retained_ne (α*r) le_rfl hz.ge)
  rw [exchange_norm d hz.ge,← model_twin _ d.pos hz.ge,norm_split m a (mul_pos hp hr) hz,
    mul_inv,mul_right_comm,inv_mul_cancel₀ pos,one_mul,div_eq_mul_inv,mul_inv,mul_inv,mul_inv]
  ring

theorem retained_larger (v : Valid true L) (r : ℝ) (hs : 0 ≤ s) (hz : z ∈ half) :
    ‖retained L r 0 z‖ ≤ ‖retained L r s z‖ := by
  rw [retained,retained,norm_prod,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [show pushReal 0 (L j) = L j by simp [pushReal]]
  exact push_norm (v.re j) hs hz

theorem exchange_outer (v : Valid true L) (hp : 0 < α) (ac : α < c) (cl : c < 1)
    (hs : 0 < s) (hr : 0 < r) (sep : Separated L (model b) α c r)
    (d : Data a b (eraseSet b α r) (additions L c s r)) (hz : z.re = 0)
    (small : r*‖z‖ ≤ 1) : ‖exchange a b L α c s r z‖ ≤ ‖(product a L z)⁻¹‖ := by
  by_cases z0 : z = 0
  · simp [z0,exchange,source,deletions,insertions,straight]
  have pos := norm_pos_iff.mpr (v.closed_ne a hz.ge)
  rw [norm_cancellation d hp hr hz,norm_inv]
  rw [← one_div,← one_div ‖product a L z‖]
  apply one_div_le_one_div_of_le pos
  rw [norm_split v a hr hz]
  exact mul_le_mul (retained_larger v r (mul_pos hs hr).le hz.ge)
    (outer_compare v (model_valid d.pos) hp ac cl hr sep hz (norm_pos_iff.mpr z0) small)
    (norm_nonneg _) (norm_nonneg _)

theorem extra_one (_hr : 0 < r) (hz : z.re = 0) (k : ℕ) : 1 ≤ ‖(1+r*z)^k‖ := by
  rw [norm_pow]
  exact one_le_pow₀ (Excitation.norm_one_add_ge (by rw [Complex.re_ofReal_mul,hz,mul_zero]))

theorem exchange_inner (v : Valid true L) (hr : 0 < r) (hs : 0 < s)
    (d : Data a b (eraseSet b α r) (additions L c s r)) (hz : z.re = 0)
    (hi : ‖retained (model b) (α*r) 0 z‖ ≤ ‖retained L r (s*r) z‖) :
    ‖exchange a b L α c s r z‖ ≤ Q := by
  have ne := norm_pos_iff.mpr (twin_ne (a := a) d.pos hz.ge)
  have lo : ‖twin a b z‖⁻¹ ≤ Q := by
    rw [inv_le_iff_one_le_mul₀ ne]
    simpa [hz] using twin_le (a := a) d.pos hz.ge
  have p := norm_pos_iff.mpr (v.retained_ne r (mul_pos hs hr).le hz.ge)
  have e := extra_one hr hz (extraCount L c r)
  rw [exchange_norm d hz.ge,div_le_iff₀ (mul_pos p (zero_lt_one.trans_le e))]
  exact mul_le_mul lo (hi.trans (le_mul_of_one_le_right p.le e)) (norm_nonneg _) Q_pos.le

end Pricing
