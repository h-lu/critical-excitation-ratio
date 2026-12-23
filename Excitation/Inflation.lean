module

public import Excitation.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set
open scoped ComplexConjugate
namespace Excitation

variable {dim width : ℕ} {poly : ℂ[X]} {point : ℂ} {rate cap : ℝ}

def pulsePoly (width : ℕ) (rate : ℝ) : ℂ[X] :=
  linearFactor 1 ((rate / (width : ℝ) : ℝ) : ℂ) ^ width

def evenPoly (width : ℕ) (rate : ℝ) : ℂ[X] :=
  C (2 : ℂ)⁻¹ * (pulsePoly width rate + pulsePoly width (-rate))

def oddPoly (width : ℕ) (rate : ℝ) : ℂ[X] :=
  C (2 * (rate : ℂ))⁻¹ * (pulsePoly width rate - pulsePoly width (-rate))

def inflate (dim width : ℕ) (rate : ℝ) (poly : ℂ[X]) :=
  polarPoly dim poly (evenPoly width rate) (oddPoly width rate)

theorem pulse_eval (width : ℕ) (rate : ℝ) (point : ℂ) :
    (pulsePoly width rate).eval point = (1 + ((rate / (width : ℝ) : ℝ) : ℂ) * point) ^ width := by
  rw [pulsePoly, eval_pow, linearFactor_eval]

theorem pulse_neg_eval (width : ℕ) (rate : ℝ) (point : ℂ) :
    (pulsePoly width (-rate)).eval point = (1 - ((rate / (width : ℝ) : ℝ) : ℂ) * point) ^ width := by
  rw [pulse_eval, neg_div, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

theorem even_eval (width : ℕ) (rate : ℝ) (point : ℂ) :
    (evenPoly width rate).eval point =
      ((pulsePoly width rate).eval point + (pulsePoly width (-rate)).eval point) / 2 := by
  rw [evenPoly, eval_mul, eval_C, eval_add, div_eq_inv_mul]

theorem odd_eval (width : ℕ) (rate : ℝ) (point : ℂ) :
    (oddPoly width rate).eval point =
      ((pulsePoly width rate).eval point - (pulsePoly width (-rate)).eval point) / (2 * rate) := by
  rw [oddPoly, eval_mul, eval_C, eval_sub, div_eq_inv_mul]

theorem pulse_degree (width : ℕ) (rate : ℝ) : (pulsePoly width rate).natDegree ≤ width := by
  rw [pulsePoly, natDegree_pow]
  simpa using Nat.mul_le_mul_left width (linearFactor_degree 1 ((rate / (width : ℝ) : ℝ) : ℂ))

theorem inflate_degree (dim width : ℕ) (rate : ℝ) (poly : ℂ[X]) :
    (inflate dim width rate poly).natDegree ≤ dim * width := by
  apply polar_degree
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
      (max_le (pulse_degree _ _) (pulse_degree _ _)))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (pulse_degree _ _) (pulse_degree _ _)))

theorem inflate_real (dim width : ℕ) (rate : ℝ) (real : poly.map conj = poly) :
    (inflate dim width rate poly).map conj = inflate dim width rate poly := by
  apply polar_real _ real
  · simp [evenPoly, pulsePoly, linearFactor, Complex.conj_ofNat]
  · simp [oddPoly, pulsePoly, linearFactor, Complex.conj_ofNat]

theorem pulse_strict (positive : 0 < width) (pos : 0 < rate) (hp : 0 < point.re) :
    ‖(pulsePoly width (-rate)).eval point‖ < ‖(pulsePoly width rate).eval point‖ := by
  rw [pulse_neg_eval, pulse_eval, norm_pow, norm_pow]
  apply pow_lt_pow_left₀ _ (norm_nonneg _) positive.ne'
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_one_sub_sq, norm_one_add_sq,
    Complex.re_ofReal_mul]
  linarith [mul_pos (show 0 < rate / (width : ℝ) by positivity) hp]

theorem inflate_right (positive : 0 < width) (pos : 0 < rate) (hp : 0 < point.re) :
    (evenPoly width rate).eval point ≠ 0 ∧
      0 ≤ ((oddPoly width rate).eval point / (evenPoly width rate).eval point).re := by
  obtain ⟨nz, right⟩ := half_map (pulse_strict positive pos hp)
  have nonzero : (rate : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  rw [odd_eval, even_eval]
  refine ⟨div_ne_zero nz (by norm_num), ?_⟩
  have eq (left right : ℂ) (sum : left + right ≠ 0) :
      (left - right) / (2 * (rate : ℂ)) / ((left + right) / 2) =
      ((rate⁻¹ : ℝ) : ℂ) * ((left - right) / (left + right)) := by
    rw [Complex.ofReal_inv]
    field_simp
  rw [eq _ _ nz, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr pos.le) right.le

theorem even_odd_sum (pos : 0 < rate) (width : ℕ) (point : ℂ) :
    (evenPoly width rate).eval point + (rate : ℂ) * (oddPoly width rate).eval point =
      (pulsePoly width rate).eval point := by
  have nonzero : (rate : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  rw [odd_eval, even_eval]
  field_simp
  ring

theorem Shield.inflate (valid : Shield dim rate cap poly) (positive : 0 < width) (pos : 0 < rate) :
    Shield (dim * width) (rate / (width : ℝ)) cap (Excitation.inflate dim width rate poly) := by
  refine ⟨inflate_degree _ _ _ _, inflate_real _ _ _ valid.real, fun point hp => ?_⟩
  refine right_extension (left := fun point => ‖1 + ((rate / (width : ℝ) : ℝ) : ℂ) * point‖ ^
      (dim * width)) (right := fun point => cap * ‖(Excitation.inflate dim width rate poly).eval point‖)
    (by fun_prop) (continuous_const.mul (Polynomial.continuous _).norm) ?_ hp
  intro test ht
  obtain ⟨nz, right⟩ := inflate_right positive pos ht
  have bound := mul_le_mul_of_nonneg_left (valid.covers _ right)
    (pow_nonneg (norm_nonneg ((evenPoly width rate).eval test)) dim)
  rw [← mul_pow, ← norm_mul, mul_add, mul_one, mul_left_comm _ (rate : ℂ),
    mul_div_cancel₀ _ nz, even_odd_sum pos, pulse_eval, norm_pow, ← pow_mul, Nat.mul_comm] at bound
  rw [Excitation.inflate, polar_eval valid.degree _ nz, norm_mul, norm_pow, mul_left_comm cap]
  exact bound

end Excitation
