module

public import Analysis46.ShiftProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {w : Block} {L : ℕ → Block} {s : ℝ} {x : ℂ} {b : Bool}

def walk (s : ℝ) (w : Block) : Block := (warp s w.1,w.2)

theorem Exact.walk (h : Exact w) (s : ℝ) : Exact (walk s w) := by
  intro e
  apply Complex.conj_eq_iff_im.mp
  change conj (warp s w.1) = _
  rw [warp_conj,Complex.conj_eq_iff_im.mpr (h e)]
  rfl

theorem Valid.norm_zero (v : Valid b L) :
    Tendsto (fun j => ‖(L j).1‖) atTop (𝓝 0) := by
  simpa only [sqrt_zero,sqrt_sq (norm_nonneg _)] using v.squares.tendsto_atTop_zero.sqrt

theorem Valid.small (v : Valid b L) : Tendsto (fun j => (L j).1) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr v.norm_zero

theorem Valid.denom (v : Valid b L) (s : ℝ) :
    ∀ᶠ j in atTop, 1/2 ≤ ‖1+s*(L j).1‖ := by
  have lim : Tendsto (fun j => ‖1+s*(L j).1‖) atTop (𝓝 1) := by
    simpa using ((v.small.const_mul (s:ℂ)).const_add 1).norm
  exact lim.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))

theorem Valid.forward (v : Valid b L) (hs : 0 < s) :
    Valid true (fun j => walk s (L j)) := by
  refine ⟨fun j => ⟨⟨warp_half hs.le (v.re j),fun _ =>
    round_pos hs (warp_round hs.le (v.re j))⟩,(v.exact j).walk s⟩,?_⟩
  apply ((v.real_sum.add (v.squares.mul_left s)).add v.squares).of_nonneg_of_le
  · intro j
    exact add_nonneg (warp_half hs.le (v.re j)) (sq_nonneg _)
  intro j
  exact add_le_add (warp_re_le hs.le (v.re j))
    (pow_le_pow_left₀ (norm_nonneg _) (warp_le hs.le (v.re j)) 2)

theorem unwarp_hp (h : Round s x) : 0 ≤ (warp (-s) x).re := by
  rw [warp_re,neg_mul,← sub_eq_add_neg]
  exact div_nonneg (sub_nonneg.mpr h) (sq_nonneg _)

theorem unwarp_bound (hs : 0 ≤ s) (h : Round s x) (le : 1/2 ≤ ‖1+(-s:ℝ)*x‖) :
    (warp (-s) x).re + ‖warp (-s) x‖^2 ≤ 4*(x.re + ‖x‖^2) := by
  rw [warp_re,warp,norm_div,div_pow,← add_div,neg_mul]
  have hp := round_nonneg hs h
  have b := div_le_div₀ (add_nonneg hp (sq_nonneg ‖x‖))
    (show x.re + -(s*‖x‖^2) + ‖x‖^2 ≤ x.re + ‖x‖^2 by
      linarith [mul_nonneg hs (sq_nonneg ‖x‖)])
    (show 0 < (1/2:ℝ)^2 by norm_num) (pow_le_pow_left₀ (by norm_num) le 2)
  exact b.trans_eq (by ring)

theorem Valid.back (v : Valid b L) (hs : 0 < s) (h : ∀ j, Round s (L j).1) :
    Valid false (fun j => walk (-s) (L j)) := by
  refine ⟨fun j => ⟨⟨unwarp_hp (h j),by simp⟩,(v.exact j).walk _⟩,?_⟩
  apply Summable.of_norm_bounded_eventually (v.2.mul_left 4)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [v.denom (-s)] with j le
  simp only [walk]
  rw [Real.norm_of_nonneg (add_nonneg (unwarp_hp (h j)) (sq_nonneg _))]
  exact unwarp_bound hs.le (h j) le

end Pricing
