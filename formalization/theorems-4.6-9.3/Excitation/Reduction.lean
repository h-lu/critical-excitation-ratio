module

public import Excitation.Deflate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set
open scoped ComplexConjugate
namespace Excitation

variable {dim : ℕ} {rate total cap : ℝ} {poly : ℂ[X]}

theorem Shield.perturb (valid : Shield dim rate cap poly) (pos : 0 ≤ rate)
    {scalar : ℂ} (small : cap * ‖scalar‖ < 1) {point : ℂ} (hp : 0 ≤ point.re) :
    (poly + C scalar * linearFactor 1 rate ^ dim).eval point ≠ 0 := by
  intro zero
  rw [eval_add, eval_mul, eval_C, eval_pow, linearFactor_eval, add_eq_zero_iff_eq_neg] at zero
  have bound := valid.covers point hp
  rw [zero, norm_neg, norm_mul, norm_pow, ← mul_assoc] at bound
  exact small.not_ge (le_of_mul_le_mul_right (by rwa [one_mul])
    (pow_pos (norm_pos_iff.mpr (realFactor_ne pos hp)) dim))

theorem Shield.deflated (valid : Shield dim rate cap poly) (pos : 0 ≤ rate)
    (positive : 0 < dim) :
    Shield (dim - 1) rate cap (deflate dim poly) := by
  refine ⟨deflate_degree positive valid.degree, ?_, ?_⟩
  · ext idx
    simp only [coeff_map, deflate_coeff, _root_.map_mul, valid.coeff_real,
      _root_.map_sub, map_one, map_div₀, map_natCast]
  intro point hp
  by_contra! high
  let scalar := -(deflate dim poly).eval point / (1 + (rate : ℂ) * point) ^ (dim - 1)
  have small : cap * ‖scalar‖ < 1 := by
    rw [show scalar = _ from rfl, norm_div, norm_neg, norm_pow, ← mul_div_assoc,
      div_lt_iff₀ (pow_pos (norm_pos_iff.mpr (realFactor_ne pos hp)) (dim - 1)), one_mul]
    exact high
  have degree : (poly + C scalar * linearFactor 1 rate ^ dim).natDegree ≤ dim := by
    refine (natDegree_add_le _ _).trans (max_le valid.degree ((natDegree_C_mul_le _ _).trans ?_))
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left dim (linearFactor_degree 1 rate)
  have nonzero := deflate_ne positive degree (fun _ member => valid.perturb pos small member) hp
  rw [deflate_linear, deflate_power positive, eval_add, eval_mul, eval_C, eval_pow,
    linearFactor_eval] at nonzero
  apply nonzero
  unfold scalar
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (realFactor_ne pos hp)), add_neg_cancel]

def stretch (poly : ℂ[X]) (scalar : ℝ) : ℂ[X] := poly.comp (C (scalar : ℂ) * X)

theorem stretch_eval (poly : ℂ[X]) (scalar : ℝ) (point : ℂ) :
    (stretch poly scalar).eval point = poly.eval ((scalar : ℂ) * point) := by
  rw [stretch, eval_comp, eval_mul, eval_C, eval_X]

theorem stretch_coeff (poly : ℂ[X]) (scalar : ℝ) (idx : ℕ) :
    (stretch poly scalar).coeff idx = poly.coeff idx * (scalar : ℂ) ^ idx := by
  induction poly using Polynomial.induction_on' with
  | add first second ih jh =>
    rw [stretch, add_comp, coeff_add, ← stretch, ← stretch, ih, jh, coeff_add, add_mul]
  | monomial deg coeff =>
    rw [← C_mul_X_pow_eq_monomial, stretch, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← mul_assoc, ← C_pow, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases eq : idx = deg <;> simp [eq]

theorem Shield.stretched (valid : Shield dim rate cap poly) {scalar : ℝ} (pos : 0 ≤ scalar) :
    Shield dim (rate * scalar) cap (stretch poly scalar) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stretch, natDegree_comp]
    exact (Nat.mul_le_mul valid.degree ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
      (Nat.mul_one _).le
  · simp only [stretch, Polynomial.map_comp, valid.real, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Complex.conj_ofReal]
  · intro point hp
    rw [stretch_eval, Complex.ofReal_mul, mul_assoc]
    exact valid.covers _ (by rw [Complex.re_ofReal_mul]; exact mul_nonneg pos hp)

def reduction (dim : ℕ) (poly : ℂ[X]) :=
  stretch (deflate (dim + 1) poly) (((dim + 1 : ℕ) : ℝ) / dim)

theorem Shield.reduction (valid : Shield (dim + 1) (total / ((dim + 1 : ℕ) : ℝ)) cap poly)
    (pos : 0 ≤ total) :
    Shield dim (total / dim) cap (Excitation.reduction dim poly) := by
  have large : 0 < ((dim + 1 : ℕ) : ℝ) := by positivity
  have eq : total / ((dim + 1 : ℕ) : ℝ) * (((dim + 1 : ℕ) : ℝ) / dim) = total / dim := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ large.ne']
  have step := (valid.deflated (by positivity) (Nat.succ_pos dim)).stretched
    (show 0 ≤ ((dim + 1 : ℕ) : ℝ) / dim by positivity)
  rw [eq] at step
  exact step

def correctionFactor (dim idx : ℕ) : ℝ :=
  (1 - (idx : ℝ) / ((dim + 1 : ℕ) : ℝ)) * (((dim + 1 : ℕ) : ℝ) / dim) ^ idx

theorem reduction_coeff (dim : ℕ) (poly : ℂ[X]) (idx : ℕ) :
    (reduction dim poly).coeff idx = poly.coeff idx * (correctionFactor dim idx : ℂ) := by
  simp only [reduction, stretch_coeff, deflate_coeff, correctionFactor, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, mul_assoc]

theorem correctionFactor_mem (positive : 0 < dim) {idx : ℕ} (le : idx ≤ dim + 1) :
    correctionFactor dim idx ∈ Icc (0 : ℝ) 1 := by
  let size := ((dim + 1 : ℕ) : ℝ)
  have large : 0 < (dim : ℝ) := by exact_mod_cast positive
  have pos : 0 < size := by unfold size; positivity
  have eq : size = (dim : ℝ) + 1 := by simp [size]
  have limit : (idx : ℝ) ≤ size := by unfold size; exact_mod_cast le
  have low : 0 ≤ 1 - (idx : ℝ) / size := by rw [sub_nonneg, div_le_iff₀ pos]; linarith
  change (1 - (idx : ℝ) / size) * (size / dim) ^ idx ∈ Icc (0 : ℝ) 1
  refine ⟨by positivity, ?_⟩
  have shift : 1 + -(1 / size) = (dim : ℝ) / size := by field_simp; linarith
  have lower := one_add_mul_le_pow (show -2 ≤ -(1 / size) by
    have := div_le_self zero_le_one (show 1 ≤ size by linarith)
    linarith) idx
  rw [shift, mul_neg, ← mul_div_assoc, mul_one, ← sub_eq_add_neg, ← inv_div size (dim : ℝ), inv_pow] at lower
  rw [← one_div] at lower
  exact (le_div_iff₀ (by positivity : 0 < (size / (dim : ℝ)) ^ idx)).mp lower

theorem correctionFactor_gap (positive : 0 < dim) {idx : ℕ} (le : idx ≤ dim + 1) :
    1 - correctionFactor dim idx ≤ (idx : ℝ) ^ 2 / ((dim + 1 : ℕ) : ℝ) ^ 2 := by
  let size := ((dim + 1 : ℕ) : ℝ)
  have large : 0 < (dim : ℝ) := by exact_mod_cast positive
  have pos : 0 < size := by unfold size; positivity
  have eq : size = (dim : ℝ) + 1 := by simp [size]
  have limit : (idx : ℝ) ≤ size := by unfold size; exact_mod_cast le
  have low : 0 ≤ 1 - (idx : ℝ) / size := by rw [sub_nonneg, div_le_iff₀ pos]; linarith
  have step : 1 + (idx : ℝ) / size ≤ (size / (dim : ℝ)) ^ idx := by
    have aux := one_add_mul_le_pow (show -2 ≤ 1 / (dim : ℝ) by
      linarith [one_div_pos.mpr large]) idx
    rw [show 1 + 1 / (dim : ℝ) = size / dim by field_simp; linarith,
      ← mul_div_assoc, mul_one] at aux
    exact (add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) large
      (show (dim : ℝ) ≤ size by linarith)) _).trans aux
  have result := mul_le_mul_of_nonneg_left step low
  change 1 - (1 - (idx : ℝ) / size) * (size / dim) ^ idx ≤ (idx : ℝ) ^ 2 / size ^ 2
  rw [← div_pow]
  linarith

end Excitation
