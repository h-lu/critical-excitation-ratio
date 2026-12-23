module

public import Analysis46.InnerTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {w : Block} {R r s b u x B t : ℝ} {z : ℂ}

theorem cut_mono (v : Valid true L) (ht : 0 < t) (le : t ≤ r) : cut L r ⊆ cut L t :=
  fun _ hj => (v.cut_mem ht).mpr (le.trans ((v.cut_mem (ht.trans_le le)).mp hj))

theorem clipped_sum (v : Valid true L) (ht : 0 < t) (le : t ≤ r) (B u : ℝ) :
    (∑ j ∈ cut L t, (mult (L j):ℝ)*clipped B u (‖(L j).1‖/r)) = potential L r B u := by
  have hr := ht.trans_le le
  rw [← Finset.sum_subset (cut_mono v ht le)]
  · exact Finset.sum_congr rfl fun j hj => by
      rw [clipped,ite_eq_left ((one_le_div hr).mpr ((v.cut_mem hr).mp hj))]
  intro j _ hj
  rw [clipped,ite_eq_right (fun e => hj ((v.cut_mem hr).mpr ((one_le_div hr).mp e))),mul_zero]

theorem retained_low (v : Valid true L) (hr : 0 < r) (hs : 0 < s)
    (hz : z.re = 0) (big : 1 ≤ r*‖z‖) :
    count L r * log ((r*‖z‖)^2) + potential L r (log (s^2)) ((r*‖z‖)⁻¹) ≤
      2 * log ‖retained L r (s*r) z‖ := by
  have zp : 0 < ‖z‖ := pos_of_mul_pos_right (zero_lt_one.trans_le big) hr.le
  rw [log_retained v r (mul_pos hs hr).le hz,v.count_eq hr,Finset.sum_mul,
    potential,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (inner_lower (v.re j) hr zp big ((v.cut_mem hr).mp hj) hs) (Nat.cast_nonneg _)

theorem retained_high (hb : 0 < b) (ht : 0 < t) (le : t ≤ r) (B : ℝ)
    (hz : z.re = 0) (big : 1 ≤ r*‖z‖) :
    2 * log ‖retained (model b) t 0 z‖ ≤
      count (model b) t * log ((r*‖z‖)^2) + potential (model b) r B ((r*‖z‖)⁻¹) +
        count (model b) t * (surcharge B b*r) := by
  have hr := ht.trans_le le
  have zp : 0 < ‖z‖ := pos_of_mul_pos_right (zero_lt_one.trans_le big) hr.le
  have m := model_valid hb.le
  rw [log_retained m t le_rfl hz,← clipped_sum m ht le,m.count_eq ht,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add,← mul_add,show pushReal 0 (model b j) = model b j by simp [pushReal]]
  exact mul_le_mul_of_nonneg_left (inner_upper hb hr zp big B j) (Nat.cast_nonneg _)

theorem retained_compare (v : Valid true L) (hb : 0 < b)
    (ht : 0 < t) (le : t ≤ r) (hs : 0 < s)
    (size : count (model b) t ≤ count L r)
    (gap : ∀ u ∈ unitRange, count (model b) t * (surcharge (log (s^2)) b*r) ≤
      potential L r (log (s^2)) u - potential (model b) r (log (s^2)) u)
    (hz : z.re = 0) (big : 1 ≤ r*‖z‖) :
    ‖retained (model b) t 0 z‖ ≤ ‖retained L r (s*r) z‖ := by
  have hr := ht.trans_le le
  have p := (model_valid hb.le).retained_ne t le_rfl hz.ge
  have q := v.retained_ne r (mul_pos hs hr).le hz.ge
  apply (log_le_log_iff (norm_pos_iff.mpr p) (norm_pos_iff.mpr q)).mp
  have hu : (r*‖z‖)⁻¹ ∈ unitRange := ⟨by positivity,inv_le_one_of_one_le₀ big⟩
  have ld := mul_le_mul_of_nonneg_right size (log_nonneg (one_le_pow₀ big (n := 2)))
  linarith only [ld,gap _ hu,retained_low v hr hs hz big,
    retained_high hb ht le (log (s^2)) hz big]

end Pricing
