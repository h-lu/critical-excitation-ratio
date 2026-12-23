module

public import Excitation.Inflation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial
namespace Excitation

variable {dim width : ℕ} {point term : ℂ} {rate : ℝ}

theorem power_log (positive : 0 < dim) (small : (dim : ℝ) * ‖term‖ ≤ 1 / 2) :
    let value := (dim : ℂ) * Complex.log (1 + term)
    Complex.exp value = (1 + term) ^ dim ∧
      ‖value‖ ≤ 3 / 2 * ((dim : ℝ) * ‖term‖) ∧
      ‖value - (dim : ℂ) * term‖ ≤ ((dim : ℝ) * ‖term‖) ^ 2 := by
  have large : (1 : ℝ) ≤ dim := by exact_mod_cast positive
  have tiny := (le_mul_of_one_le_left (norm_nonneg _) large).trans small
  have nz : 1 + term ≠ 0 := by
    simpa using one_minus_ne (term := -term) (by rwa [norm_neg])
  dsimp only
  rw [Complex.exp_nat_mul, Complex.exp_log nz, norm_mul, Complex.norm_natCast, ← mul_sub,
    norm_mul, Complex.norm_natCast, mul_pow]
  refine ⟨rfl, ?_, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Complex.norm_log_one_add_half_le_self tiny) (Nat.cast_nonneg _)
  · exact mul_le_mul (show (dim : ℝ) ≤ (dim : ℝ) ^ 2 by nlinarith)
      (log_linear tiny) (norm_nonneg _) (sq_nonneg _)

theorem power_linear (positive : 0 < dim) (small : (dim : ℝ) * ‖term‖ ≤ 1 / 2) :
    ‖(1 + term) ^ dim - 1‖ ≤ 3 * ((dim : ℝ) * ‖term‖) := by
  obtain ⟨eq, bound, _⟩ := power_log positive small
  rw [← eq]
  refine (Complex.norm_exp_sub_one_le (by linarith)).trans ?_
  linarith

theorem power_quadratic (positive : 0 < dim) (small : (dim : ℝ) * ‖term‖ ≤ 1 / 2) :
    ‖(1 + term) ^ dim - 1 - (dim : ℂ) * term‖ ≤ 4 * ((dim : ℝ) * ‖term‖) ^ 2 := by
  obtain ⟨eq, bound, error⟩ := power_log positive small
  let value := (dim : ℂ) * Complex.log (1 + term)
  rw [← eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ value _).trans ((add_le_add
    (Complex.norm_exp_sub_one_sub_id_le (by linarith)) error).trans ?_)
  linarith [pow_le_pow_left₀ (norm_nonneg _) bound 2, sq_nonneg ((dim : ℝ) * ‖term‖)]

theorem pulse_error (positive : 0 < width) (small : |rate| * ‖point‖ ≤ 1 / 2) :
    ‖(pulsePoly width rate).eval point - 1 - (rate : ℂ) * point‖ ≤
      4 * rate ^ 2 * ‖point‖ ^ 2 := by
  let term := ((rate / (width : ℝ) : ℝ) : ℂ) * point
  have pos : 0 < (width : ℝ) := by exact_mod_cast positive
  have scale : (width : ℝ) * ‖term‖ = |rate| * ‖point‖ := by
    rw [show term = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos pos, ← mul_assoc, mul_div_cancel₀ _ pos.ne']
  have ident : (width : ℂ) * term = (rate : ℂ) * point := by
    have nz : (width : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
    unfold term
    rw [Complex.ofReal_div, Complex.ofReal_natCast, ← mul_assoc,
      mul_div_cancel₀ _ nz]
  have cost := power_quadratic positive (scale.trans_le small)
  rw [scale, ident, mul_pow, sq_abs, ← mul_assoc] at cost
  rw [pulse_eval]
  exact cost

theorem pulse_errors (positive : 0 < width) (pos : 0 < rate) (small : rate * ‖point‖ ≤ 1 / 2) :
    ‖(evenPoly width rate).eval point - 1‖ ≤ 4 * rate ^ 2 * ‖point‖ ^ 2 ∧
    ‖(oddPoly width rate).eval point - point‖ ≤ 4 * rate * ‖point‖ ^ 2 := by
  have first := pulse_error positive (rate := rate) (point := point)
    (by rwa [abs_of_pos pos])
  have second := pulse_error positive (rate := -rate) (point := point)
    (by rwa [abs_neg, abs_of_pos pos])
  rw [Complex.ofReal_neg, neg_sq] at second
  let left := (pulsePoly width rate).eval point - 1 - (rate : ℂ) * point
  let right := (pulsePoly width (-rate)).eval point - 1 - (-(rate : ℂ)) * point
  have nz := Complex.ofReal_ne_zero.mpr pos.ne'
  constructor
  · rw [even_eval, show _ - 1 = (left + right) / 2 by unfold left right; ring,
      norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact ((norm_add_le _ _).trans (add_le_add first second)).trans_eq (by ring)
  · have eq : ((pulsePoly width rate).eval point - (pulsePoly width (-rate)).eval point) /
        (2 * (rate : ℂ)) - point = (left - right) / (2 * (rate : ℂ)) := by
      unfold left right
      field_simp
      ring
    rw [odd_eval, eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg pos.le,
      div_le_iff₀ (by positivity)]
    exact ((norm_sub_le _ _).trans (add_le_add first second)).trans_eq (by ring)

end Excitation
