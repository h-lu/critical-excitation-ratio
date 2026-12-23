module

public import Analysis46.Ranges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {z : ℂ} {r s a C : ℝ} {w : Block}

def pushReal (s : ℝ) (w : Block) : Block := (w.1+s,w.2)
def relocate (L : ℕ → Block) (r s : ℝ) (j : ℕ) :=
  if r ≤ ‖(L j).1‖ then pushReal s (L j) else L j
def rest (L : ℕ → Block) (r : ℝ) (j : ℕ) : Block :=
  if r ≤ ‖(L j).1‖ then (0,false) else L j

def attach (L : ℕ → Block) (s : ℝ) : ℕ → ℕ → Block
  | 0 => L
  | k+1 => front (s,false) (attach L s k)

theorem push_mult (s : ℝ) (w : Block) : mult (pushReal s w) = mult w := rfl

theorem Valid.pushed (v : Valid true L) (hs : 0 < s) (j : ℕ) :
    Positive (pushReal s (L j)) :=
  ⟨by simpa [pushReal] using add_pos_of_nonneg_of_pos (v.re j) hs,
   fun h => by simpa [pushReal] using v.exact j h⟩

theorem Valid.relocate (v : Valid true L) (hr : 0 < r) (hs : 0 < s) :
    Valid true (Pricing.relocate L r s) := by
  constructor
  · intro j
    unfold Pricing.relocate
    split
    · have p := v.pushed hs j
      exact ⟨⟨p.1.le,fun _ _ => p.1⟩,p.2⟩
    exact v.1 j
  refine (summable_congr_atTop ?_).mpr v.2
  filter_upwards [v.norm_zero.eventually (gt_mem_nhds hr)] with j hj
  simp [Pricing.relocate,not_le.mpr hj]

theorem Valid.rest (v : Valid true L) (hr : 0 < r) : Valid true (Pricing.rest L r) := by
  constructor
  · intro j
    unfold Pricing.rest
    split
    · simp
    exact v.1 j
  refine (summable_congr_atTop ?_).mpr v.2
  filter_upwards [v.norm_zero.eventually (gt_mem_nhds hr)] with j hj
  simp [Pricing.rest,not_le.mpr hj]

theorem realBlock (hs : 0 < s) : Positive (s,false) :=
  ⟨hs,fun _ => Complex.ofReal_im _⟩

theorem Valid.attach (v : Valid true L) (hs : 0 < s) (k : ℕ) :
    Valid true (Pricing.attach L s k) := by
  induction k with
  | zero => exact v
  | succ k ih => exact ih.cons (realBlock hs)

theorem Valid.attach_prod (v : Valid true L) (hs : 0 < s) (k : ℕ) (a : ℝ) (z : ℂ) :
    product a (Pricing.attach L s k) z = (1+s*z)^k * product a L z := by
  induction k with
  | zero => simp [Pricing.attach]
  | succ k ih =>
    rw [Pricing.attach,(v.attach hs k).front (realBlock hs),ih,pow_succ']
    simp [factor,mul_assoc]

theorem norm_push (s0 : 0 ≤ s) (h : 0 ≤ w.1.re) : ‖w.1‖ ≤ ‖(pushReal s w).1‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [pushReal,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  nlinarith

theorem Density.relocate (d : Density L C) (v : Valid true L) (hr : 0 < r) (hs : 0 ≤ s) :
    Density (Pricing.relocate L r s) C := by
  apply Tendsto.congr' _ d
  filter_upwards [right_zero.eventually (gt_mem_nhds hr)] with x hx
  apply congrArg (x * ·)
  refine tsum_congr fun j => ?_
  by_cases le : r ≤ ‖(L j).1‖
  · rw [Pricing.relocate,ite_eq_left le]
    have a := hx.le.trans le
    rw [ite_eq_left a,ite_eq_left (a.trans (norm_push hs (v.re j))),push_mult]
  rw [Pricing.relocate,ite_eq_right le]

theorem Density.attach (d : Density L C) (v : Valid true L) (hs : 0 < s) (k : ℕ) :
    Density (Pricing.attach L s k) C := by
  induction k with
  | zero => exact d
  | succ k ih =>
    have lim := right_zero.add (show Tendsto _ rightZero (𝓝 C) from ih)
    rw [zero_add] at lim
    apply lim.congr'
    filter_upwards [right_pos,right_zero.eventually (gt_mem_nhds hs)] with x xp xl
    have eq : count (Pricing.attach L s (k+1)) x = 1 + count (Pricing.attach L s k) x := by
      rw [count,← ((v.attach hs (k+1)).count_sum xp).sum_add_tsum_nat_add 1,
        Finset.sum_range_one]
      congr 1
      simp [Pricing.attach,front,abs_of_pos hs,xl.le,mult]
    rw [eq,mul_add,mul_one]

theorem rest_lt (L : ℕ → Block) (hr : 0 < r) (j : ℕ) :
    ‖(rest L r j).1‖ < r := by
  unfold rest
  split
  · simpa
  exact lt_of_not_ge ‹_›

theorem total_ge (v : Valid true L) (r : ℝ) :
    totalMass (Pricing.rest L r) ≤ totalMass L := by
  have le (j : ℕ) : mass (Pricing.rest L r j) ≤ mass (L j) := by
    unfold Pricing.rest
    split
    · simpa [mass] using mass_nonneg (v.re j)
    exact le_rfl
  have n (j : ℕ) : 0 ≤ mass (Pricing.rest L r j) := by
    unfold Pricing.rest
    split
    · simp [mass]
    exact mass_nonneg (v.re j)
  exact (v.mass.of_nonneg_of_le n le).tsum_le_tsum le v.mass

end Pricing
