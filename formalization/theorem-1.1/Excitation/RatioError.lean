module

public import Excitation.Resize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set
namespace Excitation

variable {dim target : ℕ} {poly next : ℂ[X]} {point : ℂ} {base rate other : ℝ}

theorem Tall.linear_cost (tall : Tall base dim) (high : Huge base) (pos : 0 ≤ rate)
    (small : (dim : ℝ) * rate ≤ 1) (inside : ‖point‖ ≤ base ^ 300) :
    ‖(dim : ℂ) * Complex.log (1 - (rate : ℂ) * point) +
      (dim : ℂ) * rate * point‖ ≤ 1 / base ^ 1400 := by
  have positive := high.pos
  have le := tall.short high small
  have short : rate * base ^ 300 ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ base ^ 300)).trans ?_
    field_simp
    linarith [high.big (expon := 1700) (by decide)]
  refine (log_linear_scaled dim pos inside short).trans ?_
  calc
    _ = ((dim : ℝ) * rate) * rate * (base ^ 300) ^ 2 := by ring
    _ ≤ 1 * (1 / base ^ 2000) * (base ^ 300) ^ 2 := by gcongr
    _ ≤ _ := by field_simp; norm_num

theorem Tall.factor_ne (tall : Tall base dim) (high : Huge base) (pos : 0 ≤ rate)
    (small : (dim : ℝ) * rate ≤ 1) (inside : ‖point‖ ≤ base ^ 300) :
    1 - (rate : ℂ) * point ≠ 0 := by
  have positive := high.pos
  apply one_minus_ne
  rw [norm_mul, Complex.norm_of_nonneg pos]
  refine (mul_le_mul (tall.short high small) inside (norm_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith [high.big (expon := 1700) (by decide)]

theorem numerator_change (high : Huge base) (old : Tall base dim) (many : Tall base target)
    (pos : 0 ≤ rate) (opos : 0 ≤ other) (mass : (dim : ℝ) * rate ≤ 1)
    (same : (target : ℝ) * other = dim * rate) (inside : ‖point‖ ≤ base ^ 300) :
    ∃ factor : ℂ, ‖factor - 1‖ ≤ 1 / base ^ 1000 ∧
      (1 - (other : ℂ) * point) ^ target = factor * (1 - (rate : ℂ) * point) ^ dim := by
  have positive := high.pos
  let left := (target : ℂ) * Complex.log (1 - (other : ℂ) * point)
  let right := (dim : ℂ) * Complex.log (1 - (rate : ℂ) * point)
  have identity : (target : ℂ) * other = (dim : ℂ) * rate := by exact_mod_cast same
  have bound := many.linear_cost high opos (same.trans_le mass) inside
  rw [identity] at bound
  have cost : ‖left - right‖ ≤ 2 / base ^ 1400 := by
    rw [← add_sub_add_right_eq_sub left right ((dim : ℂ) * rate * point)]
    refine ((norm_sub_le _ _).trans (add_le_add bound
      (old.linear_cost high pos mass inside))).trans_eq ?_
    ring
  have low : 2 / base ^ 1400 ≤ 1 := by
    field_simp
    linarith [high.big (expon := 1400) (by decide)]
  refine ⟨Complex.exp (left - right), ?_, ?_⟩
  · refine (Complex.norm_exp_sub_one_le (cost.trans low)).trans
      ((mul_le_mul_of_nonneg_left cost (by norm_num : (0 : ℝ) ≤ 2)).trans ?_)
    field_simp
    linarith [high.big (expon := 400) (by decide)]
  · have nz := old.factor_ne high pos mass inside
    unfold left right
    rw [Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_log nz,
      Complex.exp_log (many.factor_ne high opos (same.trans_le mass) inside),
      div_mul_cancel₀ _ (pow_ne_zero dim nz)]

theorem ratio_product {first second : ℂ} {size : ℝ} (left : ‖first - 1‖ ≤ size)
    (right : ‖second - 1‖ ≤ size) (small : size ≤ 1) :
    ‖first * second - 1‖ ≤ 3 * size := by
  have le := norm_sub_norm_le second (1 : ℂ)
  rw [norm_one] at le
  have upper : ‖second‖ ≤ 2 := by linarith
  have nonneg := (norm_nonneg _).trans left
  rw [show first * second - 1 = (first - 1) * second + (second - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul left upper (norm_nonneg _) nonneg) right).trans_eq (by ring)

structure Resized (base : ℝ) (dim target : ℕ) (rate other : ℝ) (poly next : ℂ[X]) : Prop where
  high : Huge base
  old : Tall base dim
  many : Tall base target
  pos : 0 < rate
  opos : 0 < other
  mass : (dim : ℝ) * rate ≤ 1
  same : (target : ℝ) * other = dim * rate
  before : Shield dim rate (base ^ 104) poly
  after : Shield target other (base ^ 104) next
  close : ∀ point : ℂ, ‖point‖ ≤ base ^ 300 → ‖next.eval point - poly.eval point‖ ≤ 1 / base ^ 1000
  normal : ‖fraction dim rate (valueOf poly) 1‖⁻¹ ≤ base

variable (pair : Resized base dim target rate other poly next)
include pair

theorem Resized.relative (hp : 0 ≤ point.re) (inside : ‖point‖ ≤ base ^ 300) :
    ∃ factor : ℂ, ‖factor - 1‖ ≤ 1 / base ^ 700 ∧
      fraction target other (valueOf next) point = factor * fraction dim rate (valueOf poly) point := by
  obtain ⟨factor, cost, eq⟩ := numerator_change pair.high pair.old pair.many pair.pos.le
    pair.opos.le pair.mass pair.same inside
  have nz := pair.after.eval_ne pair.opos.le hp
  have prior := pair.before.eval_ne pair.pos.le hp
  have positive := pair.high.pos
  have shifted : ‖poly.eval point / next.eval point - 1‖ ≤ 1 / base ^ 800 := by
    rw [div_sub_one nz, norm_div, norm_sub_rev, div_eq_mul_inv]
    refine (mul_le_mul (pair.close point inside) (pair.after.inverse_bound pair.opos.le hp)
      (by positivity) (by positivity)).trans ?_
    field_simp
    exact one_le_pow₀ pair.high.one
  refine ⟨factor * (poly.eval point / next.eval point), ?_, ?_⟩
  · refine (ratio_product (cost.trans (pair.high.recip (by decide : 800 ≤ 1000))) shifted
      (div_le_self zero_le_one (one_le_pow₀ pair.high.one))).trans ?_
    field_simp
    linarith [pair.high.big (expon := 100) (by decide)]
  · rw [fraction, fraction, valueOf, valueOf, eq]
    field_simp

theorem Resized.anchor :
    ∃ factor : ℂ, ‖factor - 1‖ ≤ 1 / base ^ 700 ∧ 1 / 2 ≤ ‖factor‖ ∧
      fraction target other (valueOf next) 1 = factor * fraction dim rate (valueOf poly) 1 := by
  obtain ⟨factor, cost, eq⟩ := pair.relative (point := 1) (by simp)
    (by rw [norm_one]; exact one_le_pow₀ pair.high.one)
  refine ⟨factor, cost, ?_, eq⟩
  have lower := norm_sub_norm_le (1 : ℂ) factor
  rw [norm_one, norm_sub_rev] at lower
  linarith [pair.high.tiny (expon := 700) (by decide)]

theorem Resized.new_normal :
    ‖fraction target other (valueOf next) 1‖⁻¹ ≤ 2 * base := by
  obtain ⟨factor, _, low, eq⟩ := pair.anchor
  rw [eq, norm_mul, mul_inv, mul_comm]
  have le : ‖factor‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  exact mul_le_mul pair.normal le (by positivity) pair.high.pos.le |>.trans_eq (mul_comm _ _)

theorem Resized.original_bound (hp : 0 ≤ point.re) :
    ‖normalized dim rate (valueOf poly) point‖ ≤ base ^ 105 := by
  rw [normalized, norm_div, div_eq_mul_inv, pow_succ base 104]
  exact mul_le_mul (pair.before.fraction_bound pair.pos.le hp) pair.normal
    (by positivity) (by positivity)

theorem Resized.charge :
    Charge (fun point => ‖normalized target other (valueOf next) point -
      normalized dim rate (valueOf poly) point‖) (1 / base ^ 7) := by
  have high := pair.high
  have pos := high.pos
  apply patch_charge high
  · intro point hp inside
    obtain ⟨factor, cost, eq⟩ := pair.relative hp.ge inside
    obtain ⟨central, center, low, eq'⟩ := pair.anchor
    have nz := norm_pos_iff.mp (show 0 < ‖central‖ by linarith)
    have tiny : ‖factor / central - 1‖ ≤ 4 / base ^ 700 := by
      rw [div_sub_one nz, norm_div, div_le_iff₀ (norm_pos_iff.mpr nz)]
      rw [← sub_sub_sub_cancel_right factor central 1]
      refine ((norm_sub_le _ _).trans (add_le_add cost center)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 4 / base ^ 700))
      ring_nf
      exact le_rfl
    have identity : normalized target other (valueOf next) point =
        (factor / central) * normalized dim rate (valueOf poly) point := by
      rw [normalized, normalized, eq, eq', div_mul_div_comm]
    rw [identity, ← sub_one_mul, norm_mul]
    refine (mul_le_mul tiny (pair.original_bound hp.ge) (norm_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith [high.big (expon := 587) (by decide)]
  · intro point hp
    have upper : ‖normalized target other (valueOf next) point‖ ≤ 2 * base ^ 105 := by
      rw [normalized, norm_div, div_eq_mul_inv]
      exact (mul_le_mul (pair.after.fraction_bound pair.opos.le hp.ge) pair.new_normal
        (by positivity) (by positivity)).trans_eq (by ring)
    refine (norm_sub_le _ _).trans ((add_le_add upper (pair.original_bound hp.ge)).trans ?_)
    rw [show 2 * base ^ 105 + base ^ 105 = 3 * base ^ 105 by ring]
    field_simp
    linarith [high.big (expon := 95) (by decide)]

end Excitation
