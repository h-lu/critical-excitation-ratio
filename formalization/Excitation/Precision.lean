module

public import Excitation.Ratio
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

def Huge (base : ℝ) : Prop := 10 ^ 30 ≤ base

variable {base : ℝ}

theorem Huge.one (high : Huge base) : 1 ≤ base := by unfold Huge at high; linarith
theorem Huge.pos (high : Huge base) : 0 < base := zero_lt_one.trans_le high.one

theorem Huge.pow (high : Huge base) {expon : ℕ} (pos : 0 < expon) : base ≤ base ^ expon := by
  simpa using pow_le_pow_right₀ high.one (show 1 ≤ expon from pos)

theorem Huge.big (high : Huge base) {expon : ℕ} (pos : 0 < expon) : 10 ^ 30 ≤ base ^ expon :=
  le_trans high (high.pow pos)

theorem Huge.monotone (high : Huge base) {low large : ℕ} (le : low ≤ large) :
    base ^ low ≤ base ^ large := pow_le_pow_right₀ high.one le

theorem Huge.recip (high : Huge base) {low large : ℕ} (le : low ≤ large) :
    1 / base ^ large ≤ 1 / base ^ low :=
  one_div_le_one_div_of_le (pow_pos high.pos _) (high.monotone le)

theorem Huge.tiny (high : Huge base) {expon : ℕ} (pos : 0 < expon) :
    1 / base ^ expon ≤ 1 / 1000000000000 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [high.big pos])

theorem Huge.eps (high : Huge base) : 1 / base ^ 100 ∈ Ioc (0 : ℝ) 1 :=
  ⟨one_div_pos.mpr (pow_pos high.pos _), by linarith [high.tiny (expon := 100) (by decide)]⟩

theorem Huge.decay (high : Huge base) : Real.exp (-(base / 1000)) ≤ 1 / base ^ 500 := by
  have pos := high.pos
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have low : base ≤ Real.exp (base / 1000000) ^ 2 := by
    have aux : base ≤ (base / 1000000) ^ 2 := by
      unfold Huge at high
      nlinarith [mul_le_mul_of_nonneg_left high pos.le]
    exact aux.trans (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (base / 1000000)]) 2)
  refine (pow_le_pow_left₀ pos.le low 500).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

theorem Huge.exp_small (high : Huge base) : Real.exp 16 ≤ base := by
  have eq : (16 : ℝ) = (16 : ℕ) * (1 : ℝ) := by norm_num
  rw [eq, Real.exp_nat_mul]
  have bound : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le bound 16).trans (by unfold Huge at high; linarith)

structure Precision (base : ℝ) (dim count : ℕ) (rate eps : ℝ) : Prop where
  high : Huge base
  dimension : base ^ 500 ≤ (dim : ℝ)
  number : (count : ℝ) = base ^ 90
  damping : eps = 1 / base ^ 100
  mass : (dim : ℝ) * rate ∈ Icc (1 / base) 1

variable {dim count : ℕ} {params : Fin dim → ℂ} {rate eps : ℝ}

theorem Precision.width (spec : Precision base dim count rate eps) :
    0 < (dim : ℝ) := (pow_pos spec.high.pos 500).trans_le spec.dimension

theorem Precision.num (spec : Precision base dim count rate eps) : 1 ≤ (count : ℝ) :=
  spec.number.symm ▸ one_le_pow₀ spec.high.one

theorem Precision.damp (spec : Precision base dim count rate eps) : eps ∈ Ioc (0 : ℝ) 1 :=
  spec.damping.symm ▸ spec.high.eps

theorem Precision.pos (spec : Precision base dim count rate eps) : 0 < rate :=
  pos_of_mul_pos_right ((one_div_pos.mpr spec.high.pos).trans_le spec.mass.1) spec.width.le

theorem Precision.small (spec : Precision base dim count rate eps) :
    rate ≤ 1 / base ^ 500 := by
  rw [le_div_iff₀ (pow_pos spec.high.pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_right spec.dimension spec.pos.le).trans spec.mass.2

theorem Precision.roots (spec : Precision base dim count rate eps)
    (good : Profile params rate) :
    ((bigSet params count).card : ℝ) ≤ 84 * base ^ 90 ∧
      (∑ idx ∈ smallSet params count, ‖params idx‖ ^ 2) ≤ 84 / base ^ 90 := by
  rw [← spec.number]
  exact good.count spec.pos.le spec.mass.2 spec.num

theorem Precision.shift (spec : Precision base dim count rate eps)
    (good : Profile params rate) : (bigSet params count).card * eps ≤ 84 / base ^ 10 := by
  have pos := spec.high.pos
  refine (mul_le_mul_of_nonneg_right (spec.roots good).1 spec.damp.1.le).trans ?_
  rw [spec.damping]
  field_simp
  norm_num

theorem Precision.allowance (spec : Precision base dim count rate eps)
    (good : Profile params rate) : (bigSet params count).card * eps ≤ 1 / base := by
  have pos := spec.high.pos
  apply (spec.shift good).trans
  field_simp
  linarith [spec.high.big (expon := 9) (by decide)]

theorem Precision.long (spec : Precision base dim count rate eps) :
    4 * (2 * base ^ 51) ≤ (count : ℝ) := by
  have pos := spec.high.pos
  rw [spec.number]
  field_simp
  linarith [spec.high.big (expon := 39) (by decide)]

end Excitation
