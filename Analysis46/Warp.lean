module

public import Analysis46.ShiftLap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {s : ℝ} {z x : ℂ}

def warp (s : ℝ) (x : ℂ) := x / (1 + s*x)
def Round (s : ℝ) (x : ℂ) := s * ‖x‖^2 ≤ x.re

theorem round_nonneg (hs : 0 ≤ s) (h : Round s x) : 0 ≤ x.re :=
  (mul_nonneg hs (sq_nonneg _)).trans h

theorem round_pos (hs : 0 < s) (h : Round s x) (hn : x ≠ 0) : 0 < x.re :=
  (mul_pos hs (pow_pos (norm_pos_iff.mpr hn) _)).trans_le h

theorem round_ne (hs : 0 < s) (h : Round s x) (hz : z ∈ half) : 1+x*z ≠ 0 := by
  by_cases hn : x = 0
  · simp [hn]
  exact factor_ne_half (round_pos hs h hn) hz

theorem half_factor_ne (hx : x ∈ half) (hz : 0 < z.re) : 1+x*z ≠ 0 := by
  rw [mul_comm]
  exact factor_ne_half hz hx

theorem warp_denom (hs : 0 ≤ s) (hx : x ∈ half) : 1+s*x ≠ 0 := by
  rcases hs.eq_or_lt with e | e
  · simp [← e]
  exact factor_ne_half e hx

theorem warp_re (s : ℝ) (x : ℂ) :
    (warp s x).re = (x.re+s*‖x‖^2)/‖1+s*x‖^2 := by
  rw [warp,Complex.div_re,← add_div,Complex.sq_norm,Complex.sq_norm]
  congr 1
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.normSq_apply]
  ring

theorem warp_round (_hs : 0 ≤ s) (hx : x ∈ half) : Round s (warp s x) := by
  rw [Round,warp_re,warp,norm_div,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hx) (sq_nonneg _)

theorem warp_ne (hs : 0 ≤ s) (hx : x ∈ half) (hn : x ≠ 0) : warp s x ≠ 0 :=
  div_ne_zero hn (warp_denom hs hx)

theorem warp_half (hs : 0 ≤ s) (hx : x ∈ half) : warp s x ∈ half :=
  round_nonneg hs (warp_round hs hx)

theorem warp_conj (s : ℝ) (x : ℂ) : conj (warp s x) = warp s (conj x) := by simp [warp]

theorem warp_le (hs : 0 ≤ s) (hx : x ∈ half) : ‖warp s x‖ ≤ ‖x‖ := by
  have b : 1 ≤ ‖1+s*x‖ := norm_one_add_ge
    (by rw [Complex.re_ofReal_mul]; exact mul_nonneg hs hx)
  rw [warp,norm_div]
  exact div_le_self (norm_nonneg _) b

theorem warp_re_le (hs : 0 ≤ s) (hx : x ∈ half) : (warp s x).re ≤ x.re+s*‖x‖^2 := by
  have b : 1 ≤ ‖1+s*x‖ := norm_one_add_ge
    (by rw [Complex.re_ofReal_mul]; exact mul_nonneg hs hx)
  rw [warp_re]
  exact div_le_self (add_nonneg hx (mul_nonneg hs (sq_nonneg _))) (one_le_pow₀ b)

theorem warp_factor (hs : 0 ≤ s) (hx : x ∈ half) (z : ℂ) :
    (1+x*s) * (1 + warp s x*z) = 1 + x*(s+z) := by
  rw [mul_comm x (s:ℂ),warp]
  have := warp_denom hs hx
  field_simp
  ring

theorem warp_cancel (ne : 1+s*x ≠ 0) : 1+(-s:ℝ)*warp s x = (1+s*x)⁻¹ := by
  rw [warp,Complex.ofReal_neg]
  field_simp
  ring

theorem warp_back (ne : 1+s*x ≠ 0) : warp (-s) (warp s x) = x := by
  rw [warp,warp_cancel ne,warp,div_inv_eq_mul,div_mul_cancel₀ _ ne]

theorem unwarp_left (hs : 0 ≤ s) (hx : x ∈ half) : warp (-s) (warp s x) = x :=
  warp_back (warp_denom hs hx)

end Pricing
