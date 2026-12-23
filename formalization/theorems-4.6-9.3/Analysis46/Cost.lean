module

public import Analysis46.Split
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {h u r : ℝ → ℝ} {l c M : ℝ}

/-- Uniform exponential bounds in the definition of the cost. -/
def charges (h : ℝ → ℝ) := {c : ℝ | 0 ≤ c ∧ ∃ M : ℝ, ∀ l ≥ 0, S h l ≤ M * exp (c*l)}

theorem Kernel.charges_nonempty (hh : Kernel h) : (charges h).Nonempty := by
  obtain ⟨M,hm,b⟩ := hh.bound
  refine ⟨M,hm.le,M,fun l hl => ?_⟩
  rw [mul_comm]
  exact S_le hh hl fun w hr le => hr.bound w hm.le (fun _ hi => b _ hi.1) le

theorem Kernel.cost_glb (hh : Kernel h) : IsGLB (charges h) (cost h) :=
  isGLB_csInf hh.charges_nonempty ⟨0,fun _ hc => hc.1⟩

theorem cost_nonneg (hh : Kernel h) : 0 ≤ cost h :=
  hh.cost_glb.2 (fun _ hc => hc.1)

theorem cost_le (hc : 0 ≤ c) (b : ∀ l ≥ 0, S h l ≤ M * exp (c*l)) : cost h ≤ c :=
  csInf_le (s := charges h) ⟨0,fun _ hc => hc.1⟩ ⟨hc,M,b⟩

theorem cost_bound (hh : Kernel h) (hc : cost h < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ l ≥ 0, S h l ≤ M * exp (c*l) := by
  obtain ⟨a, ⟨_,K,b⟩, ha⟩ := exists_lt_of_csInf_lt hh.charges_nonempty hc
  refine ⟨|K|+1,by positivity,fun l hl => (b l hl).trans ?_⟩
  exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le hl)) (exp_pos _).le (by positivity)

/-- The one-budget bound, before the restriction to integers in (4.11). -/
def quoteAt (h : ℝ → ℝ) (l : ℝ) := log (1 + l * S h l) / l

theorem cost_le_quote (hh : Kernel h) (hl : 0 < l) : cost h ≤ quoteAt h l := by
  have one : 1 ≤ 1 + l * S h l := le_add_of_nonneg_right (mul_nonneg hl.le (S_nonneg hh hl.le))
  have q : 0 ≤ quoteAt h l := div_nonneg (log_nonneg one) hl.le
  have eq : exp (quoteAt h l * l) = 1 + l * S h l := by
    rw [quoteAt, div_mul_cancel₀ _ hl.ne', exp_log (zero_lt_one.trans_le one)]
  have step (n : ℕ) : S h (n*l) ≤ S h 0 * exp (quoteAt h l * (n*l)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n : ℝ) * l),mul_add,exp_add,eq]
      refine (S_split hh hl.le (by positivity)).trans ?_
      rw [mul_left_comm (S h 0)]
      exact mul_le_mul_of_nonneg_left ih (zero_le_one.trans one)
  apply cost_le (M := S h 0 * exp (quoteAt h l * l)) q
  intro x hx
  let n := ⌈x/l⌉₊
  have left : x ≤ (n : ℝ)*l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have right : (n : ℝ)*l ≤ l+x := by
    have le := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hx hl.le)).le hl.le
    rwa [add_mul,div_mul_cancel₀ _ hl.ne',one_mul,add_comm x] at le
  rw [mul_assoc,← exp_add,← mul_add]
  exact ((S_mono hh hx left).trans (step n)).trans <|
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left right q))
      (S_nonneg hh le_rfl)

theorem quote_lt_iff (hh : Kernel h) (hl : 0 < l) :
    quoteAt h l < c ↔ 1 + l * S h l < exp (c * l) := by
  have pos := S_nonneg hh hl.le
  rw [quoteAt,div_lt_iff₀ hl,log_lt_iff_lt_exp (by positivity)]

theorem large_budget (ha : 0 ≤ l) (_hm : 0 < M) (hc : l < c) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 + (n : ℝ) * (M * exp (l*n)) < exp (c*n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (2 * M / (c-l)^2))
  have one : 1 < (n : ℝ) := (le_max_left ..).trans_lt hn
  have np : 0 < (n : ℝ) := zero_lt_one.trans one
  have le := (div_lt_iff₀ (pow_pos (sub_pos.mpr hc) 2)).mp ((le_max_right ..).trans_lt hn)
  have two : n * M < ((c-l) * (n : ℝ))^2 / 2 := by
    nlinarith [mul_lt_mul_of_pos_left le np]
  have prod := mul_nonneg (sub_nonneg.mpr hc.le) np.le
  have b : 1 + n * M < exp ((c-l)*n) := by
    linarith [quadratic_le_exp_of_nonneg prod]
  refine ⟨n,by exact_mod_cast one.le, ?_⟩
  have scale := mul_lt_mul_of_pos_right b (exp_pos (l*n))
  rw [← exp_add, sub_mul,sub_add_cancel,add_mul,one_mul] at scale
  rw [← mul_assoc]
  exact lt_of_le_of_lt (add_le_add_left (one_le_exp (mul_nonneg ha np.le)) _) scale

theorem cost_lt_iff (hh : Kernel h) :
    cost h < c ↔ ∃ n : ℕ, 1 ≤ n ∧ quoteAt h n < c := by
  constructor
  · intro high
    obtain ⟨a,ha,ha'⟩ := exists_between high
    obtain ⟨M,hm,b⟩ := cost_bound hh ha
    obtain ⟨n,hn,e⟩ := large_budget ((cost_nonneg hh).trans ha.le) hm ha'
    refine ⟨n,hn,(quote_lt_iff hh (by exact_mod_cast hn : (0 : ℝ) < n)).mpr ?_⟩
    exact lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonneg_left (b n (by positivity)) (by positivity)) _) e
  · rintro ⟨n,hn,le⟩
    exact (cost_le_quote hh (by exact_mod_cast hn : (0 : ℝ) < n)).trans_lt le

end Pricing
