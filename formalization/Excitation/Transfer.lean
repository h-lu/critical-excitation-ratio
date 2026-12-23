module

public import Excitation.Robust
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling : ℝ} {gain : Readout order} {measure : Gauge (Chain order)}

def liftRow (root : ℝ) (row : Readout order) (freq : ℂ) : ℂ :=
  ∑ idx : Fin (order + 1), (row (axis idx) : ℂ) * freq ^ (order - idx.val) *
    (1 - (root : ℂ) * freq) ^ idx.val

def denom (root : ℝ) (gain : Readout order) (freq : ℂ) : ℂ :=
  (1 - (root : ℂ) * freq) ^ (order + 1) + freq * liftRow root gain freq

def transfer (root : ℝ) (gain : Readout order) (freq : ℂ) : ℂ :=
  (1 - (root : ℂ) * freq) ^ (order + 1) / denom root gain freq

def outputAt (root : ℝ) (gain row : Readout order) (freq : ℂ) : ℂ :=
  liftRow root row freq / denom root gain freq

theorem shift_axis_zero (order : ℕ) : shift order (axis 0) = 0 := by
  funext idx
  cases idx using Fin.lastCases <;> simp [axis]

theorem shift_axis_succ (idx : Fin order) :
    shift order (axis idx.succ) = axis idx.castSucc := by
  funext other
  cases other using Fin.lastCases with
  | last => simp [axis]
  | cast other => simp [axis, Pi.single_apply]

theorem liftRow_zero (root : ℝ) (row : Readout order) : liftRow root row 0 = row (actuator order) := by
  rw [liftRow, Finset.sum_eq_single_of_mem (Fin.last order) (Finset.mem_univ _)]
  · simp [axis, actuator]
  intro idx _ different
  have pos : 0 < order - idx.val := Nat.sub_pos_of_lt
    (show idx < Fin.last order from lt_of_le_of_ne (Fin.le_last idx) different)
  simp [zero_pow pos.ne']

@[simp] theorem denom_zero (root : ℝ) (gain : Readout order) : denom root gain 0 = 1 := by
  simp [denom]

@[simp] theorem outputAt_zero (root : ℝ) (gain row : Readout order) :
    outputAt root gain row 0 = row (actuator order) := by
  simp [outputAt, liftRow_zero]

theorem liftRow_shift (root : ℝ) (row : Readout order) (freq : ℂ) :
    freq * liftRow root (row.comp (shift order)) freq =
      (1 - (root : ℂ) * freq) * liftRow root row freq -
      row (actuator order) * (1 - (root : ℂ) * freq) ^ (order + 1) := by
  unfold liftRow
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun idx : Fin (order + 1) =>
    (row (axis idx) : ℂ) * freq ^ (order - idx.val) * (1 - (root : ℂ) * freq) ^ idx.val)]
  simp only [ContinuousLinearMap.comp_apply, shift_axis_zero, map_zero, Complex.ofReal_zero,
    zero_mul, zero_add, Fin.val_last, Nat.sub_self, pow_zero, mul_one, mul_add]
  rw [show axis (Fin.last order) = actuator order from rfl, pow_succ, mul_left_comm _ (row _ : ℂ),
    mul_comm (1 - (root : ℂ) * freq) ((1 - (root : ℂ) * freq) ^ order),
    add_sub_cancel_right, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx _
  rw [shift_axis_succ, Fin.val_succ, Fin.val_castSucc,
    show order - idx.val = order - (idx.val + 1) + 1 by omega, pow_succ, pow_succ freq]
  ring

theorem liftRow_fixed (root : ℝ) (gain row : Readout order) (freq : ℂ) :
    liftRow root (row.comp (fixed root gain)) freq =
      liftRow root (row.comp (shift order)) freq + root * liftRow root row freq -
        row (actuator order) * liftRow root gain freq := by
  unfold liftRow
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro idx _
  simp only [ContinuousLinearMap.comp_apply, fixed_apply, free_apply, map_sub, map_add, map_smul,
    smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem outputAt_rec (row : Readout order) {freq : ℂ} (nz : denom root gain freq ≠ 0) :
    outputAt root gain row freq =
      row (actuator order) + freq * outputAt root gain (row.comp (fixed root gain)) freq := by
  rw [outputAt, outputAt, liftRow_fixed]
  field_simp
  unfold denom
  linear_combination -liftRow_shift root row freq

theorem transfer_eq {freq : ℂ} (nz : denom root gain freq ≠ 0) :
    transfer root gain freq = 1 - freq * outputAt root gain gain freq := by
  rw [transfer, outputAt]
  field_simp
  unfold denom
  ring

theorem denom_characteristic (root : ℝ) (gain : Readout order) {freq : ℂ} (nz : freq ≠ 0) :
    denom root gain freq = freq ^ (order + 1) *
      (characteristic (-gain)).eval (freq⁻¹ - root) := by
  simp only [denom, characteristic, lowerPoly, eval_sub, eval_pow, eval_X, eval_finsetSum,
    eval_mul, eval_C, neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    mul_add]
  congr 1
  · rw [← mul_pow, mul_sub, mul_inv_cancel₀ nz, mul_comm freq]
  rw [liftRow, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx _
  rw [show 1 - (root : ℂ) * freq = freq * (freq⁻¹ - root) by
    rw [mul_sub, mul_inv_cancel₀ nz, mul_comm freq], mul_pow, pow_succ]
  have cancel := pow_sub_mul_pow freq (show idx.val ≤ order by omega)
  linear_combination (freq * (gain (axis idx) : ℂ) * (freq⁻¹ - root) ^ idx.val) * cancel

theorem denom_product (root : ℝ) (gain : Readout order) (poles : Fin (order + 1) → ℂ)
    (product : ∀ value, (characteristic (-gain)).eval value = ∏ idx, (value - poles idx))
    (freq : ℂ) :
    denom root gain freq = ∏ idx, (1 - ((root : ℂ) + poles idx) * freq) := by
  by_cases zero : freq = 0
  · simp [zero]
  rw [denom_characteristic root gain zero, product,
    show freq ^ (order + 1) = ∏ _idx : Fin (order + 1), freq by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro idx _
  rw [mul_sub, mul_sub, mul_inv_cancel₀ zero]
  ring

theorem Accepts.den_ne (good : Accepts root ceiling gain measure) {freq : ℂ} (inside : ‖freq‖ < 1) :
    denom root gain freq ≠ 0 := by
  obtain ⟨poles, hit, product, _⟩ := gain_spectrum gain
  rw [denom_product root gain poles product, Finset.prod_ne_zero_iff]
  intro idx _
  apply sub_ne_zero.mpr
  intro eq
  have small := (mul_le_of_le_one_left (norm_nonneg freq) (good.pole (hit idx))).trans_lt inside
  rw [← norm_mul, ← eq, norm_one] at small
  exact lt_irrefl _ small

theorem diff_liftRow (root : ℝ) (row : Readout order) : Differentiable ℂ (liftRow root row) := by
  unfold liftRow
  fun_prop

theorem diff_denom (root : ℝ) (gain : Readout order) : Differentiable ℂ (denom root gain) := by
  have := diff_liftRow root gain
  unfold denom
  fun_prop

end Excitation
