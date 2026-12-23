module

public import Excitation.Exclusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Excitation

abbrev FractionCode := ℕ × ℕ × ℕ

namespace FractionCode

def denom (code : FractionCode) : ℕ := code.2.2 + 1

noncomputable def value (code : FractionCode) : ℝ :=
  ((code.1 : ℝ) - code.2.1) / code.denom

def ratio (plus minus divisor : ℕ) : FractionCode := (plus, minus, divisor - 1)

def whole (num : ℕ) : FractionCode := (num, 0, 0)

def add (left right : FractionCode) : FractionCode :=
  ratio (left.1 * right.denom + right.1 * left.denom)
    (left.2.1 * right.denom + right.2.1 * left.denom) (left.denom * right.denom)

def neg (code : FractionCode) : FractionCode := (code.2.1, code.1, code.2.2)

def mul (left right : FractionCode) : FractionCode :=
  ratio (left.1 * right.1 + left.2.1 * right.2.1)
    (left.1 * right.2.1 + left.2.1 * right.1) (left.denom * right.denom)

def power (code : FractionCode) (degree : ℕ) : FractionCode :=
  (List.range degree).foldr (fun _ total => code.mul total) (whole 1)

def absolute (code : FractionCode) : FractionCode :=
  if code.1 < code.2.1 then code.neg else code

def lt (left right : FractionCode) : Bool :=
  decide (left.1 * right.denom + right.2.1 * left.denom <
    right.1 * left.denom + left.2.1 * right.denom)

theorem denom_pos (code : FractionCode) : 0 < code.denom := Nat.succ_pos _

theorem denom_pos_real (code : FractionCode) : 0 < (code.denom : ℝ) := by
  exact_mod_cast code.denom_pos

theorem value_ratio (plus minus : ℕ) {divisor : ℕ} (pos : 0 < divisor) :
    (ratio plus minus divisor).value = ((plus : ℝ) - minus) / divisor := by
  simp [value, ratio, denom, Nat.sub_add_cancel pos]

@[simp] theorem value_whole (num : ℕ) : (whole num).value = (num : ℝ) := by
  simp [value, whole, denom]

@[simp] theorem value_add (left right : FractionCode) :
    (left.add right).value = left.value + right.value := by
  rw [add, value_ratio _ _ (Nat.mul_pos left.denom_pos right.denom_pos)]
  unfold value
  push_cast
  have := left.denom_pos_real
  have := right.denom_pos_real
  field_simp
  ring

@[simp] theorem value_neg (code : FractionCode) : code.neg.value = -code.value := by
  simp only [neg, value, denom, ← neg_div, neg_sub]

@[simp] theorem value_mul (left right : FractionCode) :
    (left.mul right).value = left.value * right.value := by
  rw [mul, value_ratio _ _ (Nat.mul_pos left.denom_pos right.denom_pos)]
  unfold value
  push_cast
  rw [div_mul_div_comm]
  congr 1
  ring

@[simp] theorem value_power (code : FractionCode) (degree : ℕ) :
    (code.power degree).value = code.value ^ degree := by
  have all : ∀ indices : List ℕ, (indices.foldr (fun _ total => code.mul total)
      (whole 1)).value = code.value ^ indices.length := by
    intro indices
    induction indices with
    | nil => simp
    | cons head tail ih => simp [ih, pow_succ']
  simpa [power] using all (List.range degree)

@[simp] theorem value_absolute (code : FractionCode) : code.absolute.value = |code.value| := by
  unfold absolute
  split
  next lt =>
    rw [value_neg, abs_of_neg]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast lt)) code.denom_pos_real
  next ge =>
    rw [abs_of_nonneg]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt ge)) code.denom_pos_real.le

@[simp] theorem lt_iff (left right : FractionCode) :
    left.lt right = true ↔ left.value < right.value := by
  rw [lt, decide_eq_true_eq, value, value,
    div_lt_div_iff₀ left.denom_pos_real right.denom_pos_real]
  have cast : (left.1 * right.denom + right.2.1 * left.denom <
      right.1 * left.denom + left.2.1 * right.denom) ↔
      ((left.1 : ℝ) * right.denom + right.2.1 * (left.denom : ℝ) <
        right.1 * (left.denom : ℝ) + left.2.1 * (right.denom : ℝ)) := by norm_cast
  rw [cast]
  constructor <;> intro <;> linarith

end FractionCode
end Excitation
