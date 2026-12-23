module

public import Analysis46.TestDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-- Number of finite poles of modulus at least r, with multiplicities, for r positive. -/
def count (L : ℕ → Block) (r : ℝ) : ℝ :=
  ∑' j, if r ≤ ‖(L j).1‖ then (mult (L j) : ℝ) else 0

open Real
variable {L : ℕ → Block} {x r a b y t : ℝ} {u : Bool}

def cutoffSet (L : ℕ → Block) (r : ℝ) := {j | r ≤ ‖(L j).1‖}

theorem Valid.finite_cut (v : Valid u L) (hr : 0 < r) : (cutoffSet L r).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (v.norm_zero.eventually (gt_mem_nhds hr))
  exact (Set.finite_le_nat N).subset fun j hj => le_of_not_gt fun h => (hN j h.le).not_ge hj

def cut (L : ℕ → Block) (r : ℝ) : Finset ℕ := by
  classical
  exact if h : (cutoffSet L r).Finite then h.toFinset else ∅

theorem Valid.cut_mem (v : Valid u L) (hr : 0 < r) {j : ℕ} :
    j ∈ cut L r ↔ r ≤ ‖(L j).1‖ := by
  rw [cut,dite_eq_left (v.finite_cut hr),Set.Finite.mem_toFinset]
  rfl

theorem Valid.count_sum (v : Valid u L) (hr : 0 < r) :
    Summable (fun j => if r ≤ ‖(L j).1‖ then (mult (L j) : ℝ) else 0) :=
  summable_of_ne_finset_zero (s := cut L r) fun _ h => ite_eq_right (mt (v.cut_mem hr).mpr h)

theorem Valid.count_eq (v : Valid u L) (hr : 0 < r) :
    count L r = ∑ j ∈ cut L r, (mult (L j):ℝ) := by
  rw [count,tsum_eq_sum (s := cut L r) (fun _ h => ite_eq_right (mt (v.cut_mem hr).mpr h))]
  exact Finset.sum_congr rfl (fun _ h => ite_eq_left ((v.cut_mem hr).mp h))

theorem count_nonneg (L : ℕ → Block) (r : ℝ) : 0 ≤ count L r :=
  tsum_nonneg fun _ => by split <;> positivity

theorem chart_anti {s : ℝ} (hs : 0 ≤ s) (st : s < t) : chart t < chart s := by
  unfold chart
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)

theorem chart_one : chart 1 = 1/2 := by norm_num [chart]

theorem position_iff (w : Block) (hx : 0 < x) :
    1/2 ≤ position w x ↔ x⁻¹ ≤ ‖w.1‖ := by
  have h := amount_nn w x
  rw [position,le_div_iff₀ (by positivity),inv_eq_one_div,div_le_iff₀ hx,amount]
  have := mul_nonneg (norm_nonneg w.1) hx.le
  constructor <;> intro e <;> nlinarith

def ramp (a b y : ℝ) := max 0 (min 1 ((y-a)/(b-a)))
def taper (a b y : ℝ) := ramp a b y / max a y

theorem taper_test (ha : 0 < a) (b : ℝ) : Test (taper a b) := by
  unfold Test taper ramp
  fun_prop (disch := intros; positivity)

theorem ramp_zero (ab : a < b) (hy : y ≤ a) : ramp a b y = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hy) (sub_nonneg.mpr ab.le)))

theorem ramp_one (ab : a < b) (hy : b ≤ y) : ramp a b y = 1 := by
  rw [ramp,min_eq_left ((one_le_div (sub_pos.mpr ab)).mpr (by linarith)),max_eq_right zero_le_one]

theorem taper_val (ha : 0 < a) (ab : a < b) (y : ℝ) :
    y*taper a b y = ramp a b y := by
  unfold taper
  rcases le_total y a with h|h
  · rw [ramp_zero ab h,zero_div,mul_zero]
  have := ha.trans_le h
  rw [max_eq_right h]
  field_simp

theorem ramp_bounds (a b y : ℝ) : ramp a b y ∈ unitRange :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem obs_taper (w : Block) (x : ℝ) (ha : 0 < a) (ab : a < b) :
    obsTerm w x (taper a b) = (mult w : ℝ) * ramp a b (position w x) := by
  rw [obsTerm,mul_assoc,taper_val ha ab]

theorem count_squeeze (v : Valid u L) (hx : 0 < x) (ha : 0 < a) (hl : a < 1/2)
    (hb : 1/2 < b) :
    average L (taper (1/2) b) x ≤ count L x⁻¹ / x ∧
    count L x⁻¹ / x ≤ average L (taper a (1/2)) x := by
  have p : (0:ℝ) < 1/2 := by norm_num
  have co := v.count_sum (inv_pos.mpr hx)
  constructor
  · refine div_le_div_of_nonneg_right
      ((obs_sum v (taper_test p b) x).tsum_le_tsum (fun j => ?_) co) hx.le
    rw [obs_taper _ _ p hb]
    split
    · exact mul_le_of_le_one_right (by positivity) (ramp_bounds _ _ _).2
    next h => rw [ramp_zero hb (lt_of_not_ge (mt (position_iff _ hx).mp h)).le,mul_zero]
  refine div_le_div_of_nonneg_right
    (co.tsum_le_tsum (fun j => ?_) (obs_sum v (taper_test ha (1/2)) x)) hx.le
  rw [obs_taper _ _ ha hl]
  split
  next h => rw [ramp_one hl ((position_iff _ hx).mpr h),mul_one]
  exact mul_nonneg (by positivity) (ramp_bounds _ _ _).1

end Pricing
