module

public import Analysis46.OuterLayers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L M : ℕ → Block} {w : Block} {r R c α a : ℝ}

def weights (L : ℕ → Block) (R : ℝ) (j : ℕ) := (mult (L j):ℝ) * reward (L j) R
def rewardSum (L : ℕ → Block) (R : ℝ) := ∑' j, weights L R j

theorem reward_bd (p : 0 < R) (e : ‖w.1‖*R ≤ c) (lt : c < 1) :
    reward w R ≤ (‖w.1‖*R)^2 / (1-c^2) := by
  have nn : 0 ≤ ‖w.1‖*R := by positivity
  have l : 0 < 1-c^2 := sub_pos.mpr (pow_lt_one₀ (nn.trans e) lt (by decide))
  have high := sub_le_sub_left (pow_le_pow_left₀ nn e 2) (1:ℝ)
  have hp := l.trans_le high
  have t := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at t
  exact t.trans ((show (1-(‖w.1‖*R)^2)⁻¹ - 1 = (‖w.1‖*R)^2/(1-(‖w.1‖*R)^2)
    by rw [← one_div,div_sub' hp.ne',div_left_inj₀ hp.ne']; ring).trans_le (div_le_div_of_nonneg_left (sq_nonneg _) l high))

theorem weights_sum (v : Valid true L) (p : 0 < R) (e : ∀ j, ‖(L j).1‖*R ≤ c) (lt : c < 1) :
    Summable (weights L R) := by
  have n (j : ℕ) := reward_pos ((e j).trans_lt lt) p.le
  apply (v.squares.mul_right (2*R^2/(1-c^2))).of_nonneg_of_le
    (fun j => mul_nonneg (Nat.cast_nonneg _) (n j))
  intro j
  refine (mul_le_mul (mult_le _) (reward_bd p (e j) lt) (n j) (by norm_num)).trans_eq ?_
  ring

theorem Separated.rewards (v : Valid true L) (m : Valid true M)
    (ha : 0 < α) (ac : α < c) (cl : c < 1) (hr : 0 < r)
    (e : Separated L M α c r) (p : 0 < R) (small : r*R ≤ 1) :
    rewardSum (Pricing.rest M (α*r)) R ≤ rewardSum (Pricing.rest L r) (c*R) := by
  have cp := ha.trans ac
  have h := mul_pos ha hr
  have j := mul_pos cp p
  have old (i : ℕ) : ‖(Pricing.rest L r i).1‖ * (c*R) ≤ c := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right cp.le
      ((mul_le_mul_of_nonneg_right (rest_lt L hr i).le p.le).trans small)
  have new (i : ℕ) : ‖(Pricing.rest M (α*r) i).1‖*R ≤ α :=
    (mul_le_mul_of_nonneg_right (rest_lt M h i).le p.le).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right ha.le small)
  have left := weights_sum (m.rest h) p new (ac.trans cl)
  have right := weights_sum (v.rest hr) j old cl
  have first := slice_integral (L := Pricing.rest M (α*r))
    (fun i => reward_pos ((new i).trans_lt (ac.trans cl)) p.le) left
  have second := slice_integral (L := Pricing.rest L r)
    (fun i => reward_pos ((old i).trans_lt cl) j.le) right
  unfold rewardSum weights
  rw [first.2,second.2]
  apply integral_mono first.1 second.1
  intro y
  dsimp only
  by_cases hy : 0 < y
  · rw [slice_count p (fun i => (new i).trans_lt (ac.trans cl)) hy,
      slice_count j (fun i => (old i).trans_lt cl) hy,mul_comm c R,← div_div]
    exact e.rest v m ha ac hr (div_pos (sqrt_pos.mpr (sub_pos.mpr
      (exp_lt_one_iff.mpr (neg_neg_of_pos hy)))) p)
  simp [slices,indicator,hy]

end Pricing
