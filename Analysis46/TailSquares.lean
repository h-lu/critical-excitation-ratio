module

public import Analysis46.Move
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real

variable {L : ℕ → Block} {h : ℝ → ℝ} {a D C r t : ℝ}

/-- Inputs after a dilation, with room to decrease the exponential coefficient. -/
structure StrictPair (a D : ℝ) (L : ℕ → Block) (h : ℝ → ℝ) : Prop where
  exponent : 1 < a
  valid : Valid true L
  inverse : Inverse (product a L) h
  large : 2 < D
  growth : TypeLimit (product a L) D
  bound : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ half, ‖(product a L z)⁻¹‖ ≤ K * (1+‖z‖)^2 * exp (-2*z.re)

/-- The reciprocal growth and counting conditions in Definition 6.1. -/
structure Decays (a β : ℝ) (L : ℕ → Block) : Prop where
  exponent : 1 < a
  valid : Valid true L
  nonneg : 0 ≤ β
  large : 2 < a+β
  density : Density L (2*β/π)
  decay : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ half, ‖(product a L z)⁻¹‖ * (1+‖z‖)^2 ≤ K

theorem Decays.regular {β : ℝ} (g : Decays a β L) : Regular (fun z => (product a L z)⁻¹) := by
  obtain ⟨K,k,b⟩ := g.decay
  apply of_origin (g.valid.origin a).inv
    ((g.valid.entire a).continuous.continuousOn.inv₀ fun z hz => g.valid.closed_ne a hz)
  exact ⟨K,fun z hz => (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)) (n := 2))).trans (b _ hz)⟩

theorem pow_right {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t : ℝ => t^n) rightZero rightZero := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,right_pos.mono fun t ht => pow_pos ht _⟩
  simpa [zero_pow hn] using right_zero.pow n

theorem right_pow_lt {n : ℕ} (hn : n ≠ 0) (hp : 0 < C) :
    ∀ᶠ t in rightZero, t^n < C :=
  (pow_right hn).eventually (right_zero.eventually (gt_mem_nhds hp))

def squares (L : ℕ → Block) := ∑' j, ‖(L j).1‖^2

theorem total_nonneg (v : Valid true L) : 0 ≤ totalMass L :=
  tsum_nonneg fun j => mass_nonneg (v.re j)

theorem Density.bound (g : Density L C) :
    ∀ᶠ r in rightZero, r * count L r ≤ C+1 :=
  (Tendsto.eventually g (gt_mem_nhds (lt_add_one C))).mono fun _ h => h.le

theorem rest_square_one (hr : 0 < r) (L : ℕ → Block) (j : ℕ) :
    ‖(rest L r j).1‖^2 ≤ 2*r^2 * stTerm (L j) 1 r⁻¹ := by
  unfold rest
  split
  · simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (by positivity) (st_nonneg _ zero_le_one _)
  next lt =>
    let w := L j
    have small : amount (L j) r⁻¹ ≤ 1 := by
      unfold amount
      apply pow_le_one₀ (by positivity)
      rw [← div_eq_mul_inv,div_le_one hr]
      exact (not_le.mp lt).le
    have np := amount_nn (L j) r⁻¹
    rw [stTerm,one_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖(L j).1‖^2 * (1+1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2*r^2*(1*amount (L j) r⁻¹) := by unfold amount; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mult_ge _) np) (by positivity)

theorem rest_squares (v : Valid true L) (hr : 0 < r) :
    squares (rest L r) ≤ 2 * stieltjes L 1 r⁻¹ * r := by
  refine ((v.rest hr).squares.tsum_le_tsum (rest_square_one hr L)
    ((v.st_sum zero_le_one r⁻¹).mul_left _)).trans_eq ?_
  rw [tsum_mul_left,stieltjes,div_inv_eq_mul]
  ring

theorem square_tail_bound (v : Valid true L) (g : TypeLimit (product a L) D) :
    ∀ᶠ r in rightZero, squares (rest L r) ≤ 2*(D-a+1)*r := by
  have lim := (stieltjes_limit v g zero_lt_one).comp tendsto_inv_nhdsGT_zero
  rw [sqrt_one,div_one] at lim
  filter_upwards [right_pos,lim.eventually (gt_mem_nhds (lt_add_one _))] with r hr b
  exact (rest_squares v hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b.le (by norm_num)) hr.le)

end Pricing
