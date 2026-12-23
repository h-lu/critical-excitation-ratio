module

public import Excitation.Counting
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {term point moved param : ℂ} {width eps scalar : ℝ}

theorem log_linear (small : ‖term‖ ≤ 1 / 2) :
    ‖Complex.log (1 + term) - term‖ ≤ ‖term‖ ^ 2 := by
  apply (Complex.norm_log_one_add_sub_self_le (by linarith : ‖term‖ < 1)).trans
  have le : (1 - ‖term‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  linarith [mul_le_mul_of_nonneg_left le (sq_nonneg ‖term‖)]

theorem log_quadratic (small : ‖term‖ ≤ 1 / 2) :
    ‖Complex.log (1 + term) - (term - term ^ 2 / 2)‖ ≤ ‖term‖ ^ 3 := by
  have est := Complex.norm_log_sub_logTaylor_le 2 (by linarith : ‖term‖ < 1)
  have eq : Complex.logTaylor (2 + 1) term = term - term ^ 2 / 2 := by
    norm_num [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [eq] at est
  apply est.trans
  have le : (1 - ‖term‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  norm_num
  linarith [mul_le_mul_of_nonneg_left le (pow_nonneg (norm_nonneg term) 3),
    pow_nonneg (norm_nonneg term) 3]

theorem log_linear_scaled (dim : ℕ) (pos : 0 ≤ scalar) (hp : ‖point‖ ≤ width)
    (small : scalar * width ≤ 1 / 2) :
    ‖(dim : ℂ) * Complex.log (1 - (scalar : ℂ) * point) +
      (dim : ℂ) * scalar * point‖ ≤ dim * scalar ^ 2 * width ^ 2 := by
  have bound : ‖-((scalar : ℂ) * point)‖ ≤ scalar * width := by
    rw [norm_neg, norm_mul, Complex.norm_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left hp pos
  have le := log_linear (bound.trans small)
  rw [sub_neg_eq_add, ← sub_eq_add_neg] at le
  rw [mul_assoc, ← mul_add, norm_mul, Complex.norm_natCast, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (le.trans (pow_le_pow_left₀ (norm_nonneg _) bound 2))
    (Nat.cast_nonneg _)

theorem log_quadratic_scaled (count : ℕ) (pos : 0 ≤ scalar) (hp : ‖point‖ ≤ width)
    (small : scalar * width ≤ 1 / 2) :
    ‖(count : ℂ) * Complex.log (1 + (scalar : ℂ) * point) -
      (count : ℂ) * ((scalar : ℂ) * point - ((scalar : ℂ) * point) ^ 2 / 2)‖ ≤
    count * scalar ^ 3 * width ^ 3 := by
  have bound : ‖(scalar : ℂ) * point‖ ≤ scalar * width := by
    rw [norm_mul, Complex.norm_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left hp pos
  rw [← mul_sub, norm_mul, Complex.norm_natCast, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left ((log_quadratic (bound.trans small)).trans
    (pow_le_pow_left₀ (norm_nonneg _) bound 3)) (Nat.cast_nonneg _)

def logChange (param point moved : ℂ) : ℂ :=
  Complex.log (1 + param * (moved - point) / (1 + param * point))

theorem logChange_bound (pos : 0 ≤ eps) (hp : ‖point‖ ≤ width)
    (distance : ‖moved - point‖ ≤ eps * width ^ 2) (short : eps * width ≤ 1)
    (small : ‖param‖ * width ≤ 1 / 4) :
    ‖logChange param point moved - param * (moved - point)‖ ≤
      6 * eps * width ^ 3 * ‖param‖ ^ 2 := by
  let delta := param * (moved - point)
  let base := param * point
  have nonneg := (norm_nonneg _).trans hp
  have low : ‖base‖ ≤ ‖param‖ * width := by
    rw [show base = param * point from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have high : ‖delta‖ ≤ ‖param‖ * (eps * width ^ 2) := by
    unfold delta
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left distance (norm_nonneg _)
  have large : 1 / 2 ≤ ‖1 + base‖ := by
    have aux := norm_sub_le (1 + base) base
    rw [add_sub_cancel_right, norm_one] at aux
    linarith
  have nz := norm_pos_iff.mp (show 0 < ‖1 + base‖ by linarith)
  have bound : ‖delta / (1 + base)‖ ≤ 2 * (‖param‖ * (eps * width ^ 2)) := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr nz)]
    nlinarith [mul_le_mul_of_nonneg_left large (show 0 ≤ ‖param‖ * (eps * width ^ 2) by positivity)]
  have half : ‖delta / (1 + base)‖ ≤ 1 / 2 := by
    refine bound.trans ?_
    nlinarith [mul_le_mul small short (mul_nonneg pos nonneg) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have first := (log_linear half).trans (pow_le_pow_left₀ (norm_nonneg _) bound 2)
  have second : ‖delta / (1 + base) - delta‖ ≤
      2 * (‖param‖ * (eps * width ^ 2)) * (‖param‖ * width) := by
    rw [show delta / (1 + base) - delta = -(delta / (1 + base) * base) by field_simp; ring,
      norm_neg, norm_mul]
    exact mul_le_mul bound low (norm_nonneg _) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (delta / (1 + base)) _).trans
    ((add_le_add first second).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right short
    (show 0 ≤ 4 * eps * width ^ 3 * ‖param‖ ^ 2 by positivity)]

theorem logChange_exp (nonzero : 1 + param * point ≠ 0)
    (other : 1 + param * moved ≠ 0) :
    Complex.exp (logChange param point moved) = (1 + param * moved) / (1 + param * point) := by
  rw [logChange, show 1 + param * (moved - point) / (1 + param * point) =
      (1 + param * moved) / (1 + param * point) by field_simp; ring]
  exact Complex.exp_log (div_ne_zero other nonzero)

end Excitation
