module

public import Analysis46.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L M : ℕ → Block} {r x a c α : ℝ}

theorem rest_count (v : Valid true L) (hx : 0 < x) (le : x ≤ r) :
    count (rest L r) x = count L x - count L r := by
  rw [count,count,count,← (v.count_sum hx).tsum_sub (v.count_sum (hx.trans_le le))]
  apply tsum_congr
  intro j
  unfold rest
  by_cases h : r ≤ ‖(L j).1‖
  · simp [h,le.trans h,not_le.mpr hx]
  simp [h]

theorem rest_count_zero (L : ℕ → Block) (hr : 0 < r) (le : r ≤ x) :
    count (rest L r) x = 0 := by
  have ne (j : ℕ) : ¬ x ≤ ‖(rest L r j).1‖ := (lt_of_lt_of_le (rest_lt L hr j) le).not_ge
  simp [count,ne]

theorem Separated.rest (v : Valid true L) (m : Valid true M) (ha : 0 < α) (ac : α < c)
    (hr : 0 < r) (e : Separated L M α c r) (hx : 0 < x) :
    count (Pricing.rest M (α*r)) x ≤ count (Pricing.rest L r) (x/c) := by
  rcases le_total x (α*r) with le|le
  · have p := ha.trans ac
    have h : x/c ≤ r := (div_le_iff₀' p).mpr (le.trans (mul_le_mul_of_nonneg_right ac.le hr.le))
    rw [rest_count m hx le,rest_count v (div_pos hx p) h]
    exact e.2 x ⟨hx,le⟩
  rw [rest_count_zero M (mul_pos ha hr) le]
  exact count_nonneg ..

def slices (L : ℕ → Block) (F : ℕ → ℝ) (j : ℕ) :=
  (Ioc (0:ℝ) (F j)).indicator (fun _ => (mult (L j):ℝ))

theorem slice_integral {F : ℕ → ℝ} (p : ∀ j, 0 ≤ F j)
    (d : Summable (fun j => mult (L j) * F j)) :
    Integrable (fun y => ∑' j, slices L F j y) ∧
    ∑' j, mult (L j) * F j = ∫ y, ∑' j, slices L F j y := by
  have i (j : ℕ) : Integrable (slices L F j) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have l (j : ℕ) : (∫ y, slices L F j y) = (mult (L j):ℝ) * F j := by
    rw [slices,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc,
      sub_zero,max_eq_left (p j),smul_eq_mul,mul_comm]
  have n (j : ℕ) (y : ℝ) : 0 ≤ slices L F j y :=
    indicator_nonneg (fun _ _ => Nat.cast_nonneg _) _
  have s : Summable (fun j => ∫ y, ‖slices L F j y‖) := by
    simp_rw [Real.norm_of_nonneg (n _ _),l]
    exact d
  have eq := integral_tsum_of_summable_integral_norm i s
  simp_rw [l] at eq
  refine ⟨?_,eq⟩
  by_cases z : ∀ j, F j = 0
  · simp [slices,z]
  push Not at z
  obtain ⟨j,hj⟩ := z
  have pj := (p j).lt_of_ne' hj
  have l' := d.tsum_pos (fun i => mul_nonneg (Nat.cast_nonneg _) (p i)) j
    (mul_pos (zero_lt_one.trans_le (mult_ge _)) pj)
  exact Integrable.of_integral_ne_zero (eq.symm ▸ l'.ne')

def reward (w : Block) (R : ℝ) := -log (1-(‖w.1‖*R)^2)

theorem reward_pos {w : Block} (h : ‖w.1‖*a < 1) (p : 0 ≤ a) : 0 ≤ reward w a :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (pow_le_one₀ (by positivity) h.le))
    (sub_le_self _ (sq_nonneg _)))

theorem reward_iff {w : Block} {y : ℝ} (h : ‖w.1‖*a < 1) (p : 0 < a) (_hy : 0 < y) :
    y ≤ reward w a ↔ √(1-exp (-y))/a ≤ ‖w.1‖ := by
  have t : 0 < 1-(‖w.1‖*a)^2 := sub_pos.mpr (pow_lt_one₀ (by positivity) h (by decide))
  rw [reward,le_neg,log_le_iff_le_exp t,div_le_iff₀ p,sqrt_le_iff,
    and_iff_right (by positivity : 0 ≤ ‖w.1‖*a)]
  constructor <;> intro e <;> linarith

theorem slice_count (p : 0 < a) (h : ∀ j, ‖(L j).1‖*a < 1) {y : ℝ} (hy : 0 < y) :
    (∑' j, slices L (fun j => reward (L j) a) j y) = count L (√(1-exp (-y))/a) := by
  apply tsum_congr
  intro j
  simp only [slices,indicator,mem_Ioc,and_iff_right hy,reward_iff (h j) p hy]

end Pricing
