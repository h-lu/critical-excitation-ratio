module

public import Excitation.PolyGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial
namespace Excitation

variable {dim : ℕ} {point pole : ℂ} {poly : ℂ[X]}

def deflate (dim : ℕ) (poly : ℂ[X]) := poly - C (dim : ℂ)⁻¹ * (X * poly.derivative)

theorem deflate_eval (dim : ℕ) (poly : ℂ[X]) (point : ℂ) :
    (deflate dim poly).eval point =
      poly.eval point - (dim : ℂ)⁻¹ * (point * poly.derivative.eval point) := by
  simp [deflate]

theorem polar_re (hp : 0 ≤ point.re) (nz : point ≠ 0) (left : pole.re < 0) :
    0 < (point - point ^ 2 * (1 / (point - pole))).re := by
  have nonzero : pole ≠ 0 := by intro eq; simp [eq] at left
  have diff : point - pole ≠ 0 := by
    intro eq
    rw [sub_eq_zero.mp eq] at hp
    exact left.not_ge hp
  have first : 0 ≤ point⁻¹.re := by
    rw [Complex.inv_re]
    exact div_nonneg hp (Complex.normSq_nonneg _)
  have second : pole⁻¹.re < 0 := by
    rw [Complex.inv_re]
    exact div_neg_of_neg_of_pos left (Complex.normSq_pos.mpr nonzero)
  have pos : 0 < (point⁻¹ - pole⁻¹).re := by rw [Complex.sub_re]; linarith
  have gap : point⁻¹ - pole⁻¹ ≠ 0 := by intro eq; simp [eq] at pos
  have eq : point - point ^ 2 * (1 / (point - pole)) = (point⁻¹ - pole⁻¹)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    field_simp
    ring
  rw [eq, Complex.inv_re]
  exact div_pos pos (Complex.normSq_pos.mpr gap)

theorem deflate_ne (positive : 0 < dim) (degree : poly.natDegree ≤ dim)
    (safe : ∀ point : ℂ, 0 ≤ point.re → poly.eval point ≠ 0) (hp : 0 ≤ point.re) :
    (deflate dim poly).eval point ≠ 0 := by
  have nonzero := safe point hp
  by_cases zero : point = 0
  · rw [deflate_eval, zero, zero_mul, mul_zero, sub_zero]
    exact safe 0 (by simp)
  by_cases constant : poly.natDegree = 0
  · have deriv : poly.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero constant, derivative_C]
    simpa [deflate_eval, deriv] using nonzero
  have polyNZ : poly ≠ 0 := by intro eq; simp [eq] at nonzero
  let size := poly.natDegree
  have sizePos : 0 < size := Nat.pos_of_ne_zero constant
  let _ : NeZero size := ⟨constant⟩
  obtain ⟨terms, listing⟩ := list_roots poly (show poly.natDegree = size from rfl)
  have left (idx : Fin size) : (terms idx).re < 0 := by
    have hit : terms idx ∈ poly.roots := by
      rw [listing, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨idx, rfl⟩
    exact lt_of_not_ge (fun right => safe (terms idx) right ((mem_roots polyNZ).mp hit))
  have low := Finset.sum_pos (s := Finset.univ) (fun idx _ => polar_re hp zero (left idx))
    Finset.univ_nonempty
  rw [← Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at low
  have ratio := (IsAlgClosed.splits poly).eval_derivative_div_eval_of_ne_zero nonzero
  rw [listing, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at ratio
  simp only [Function.comp_apply] at ratio
  rw [← ratio] at low
  intro eq
  rw [deflate_eval, sub_eq_zero] at eq
  have width : (dim : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  have ident : point ^ 2 * (poly.derivative.eval point / poly.eval point) = (dim : ℂ) * point := by
    field_simp at eq
    field_simp
    linear_combination -eq
  rw [ident, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_re, Complex.natCast_im, Complex.natCast_im, zero_mul, sub_zero, sub_zero] at low
  exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_right
    (show (size : ℝ) ≤ dim by exact_mod_cast degree) hp)).not_gt low

theorem deflate_coeff (dim : ℕ) (poly : ℂ[X]) (idx : ℕ) :
    (deflate dim poly).coeff idx = poly.coeff idx * (1 - (idx : ℂ) / dim) := by
  rw [deflate, coeff_sub, coeff_C_mul]
  cases idx with
  | zero => simp
  | succ idx =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem deflate_degree (positive : 0 < dim) (degree : poly.natDegree ≤ dim) :
    (deflate dim poly).natDegree ≤ dim - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro idx large
  rw [deflate_coeff]
  rcases eq_or_lt_of_le (show dim ≤ idx by omega) with eq | lt
  · rw [eq, div_self (by exact_mod_cast (show idx ≠ 0 by omega) : (idx : ℂ) ≠ 0), sub_self, mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (degree.trans_lt lt), zero_mul]

theorem deflate_linear (dim : ℕ) (first second : ℂ[X]) (scale : ℂ) :
    deflate dim (first + C scale * second) = deflate dim first + C scale * deflate dim second := by
  ext idx
  simp only [deflate_coeff, coeff_add, coeff_C_mul]
  ring

theorem deflate_power (positive : 0 < dim) (rate : ℝ) :
    deflate dim (linearFactor 1 rate ^ dim) = linearFactor 1 rate ^ (dim - 1) := by
  have nz : (dim : ℂ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [deflate, derivative_pow]
  have deriv : derivative (linearFactor 1 rate) = C (rate : ℂ) := by simp [linearFactor]
  rw [deriv, show linearFactor 1 rate ^ dim =
    linearFactor 1 rate ^ (dim - 1) * linearFactor 1 rate from
    (pow_sub_one_mul positive.ne' _).symm]
  have cancel : C ((dim : ℂ)⁻¹) * C (dim : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ nz, C_1]
  unfold linearFactor
  rw [C_1]
  linear_combination -(X * (1 + C (rate : ℂ) * X) ^ (dim - 1) * C (rate : ℂ)) * cancel

end Excitation
