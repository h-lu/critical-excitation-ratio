module

public import Excitation.WordCode

@[expose] public section
namespace Excitation
open FractionCode

def checkEntry (dim : ℕ) (root ceiling : FractionCode) (row : List FractionCode)
    (steps : List Bool) (left right : ℕ) : Bool :=
  let entry := lookup (wordCode dim root row steps right) left
  ((whole dim).mul entry.absolute).lt (billCode ceiling steps)

def checkBlock (dim : ℕ) (root ceiling : FractionCode) (row : List FractionCode)
    (length : ℕ) : Bool :=
  decide (0 < length) && (allWords length).all fun steps =>
    (List.range dim).all fun left => (List.range dim).all (checkEntry dim root ceiling row steps left)

def checkHigh (dim : ℕ) (root ceiling error : FractionCode) (row : List FractionCode)
    (steps : List Bool) : Bool :=
  let signal := dotCode dim row (wordCode dim root row steps (dim - 1))
  (((whole 3).mul (billCode ceiling steps)).add error).lt signal.absolute

def checkReject (dim : ℕ) (root ceiling : FractionCode) (row : List FractionCode)
    (length : ℕ) : Bool :=
  let error := ratio 1 0 (length + 1)
  (((lookup row 0).absolute.add error).lt ((root.add (whole 1).neg).power dim)) ||
    (shortWords length).any (checkHigh dim root ceiling error row)

theorem all_range_iff (dim : ℕ) (test : ℕ → Bool) :
    (List.range dim).all test = true ↔ ∀ idx : Fin dim, test idx.val = true := by
  simp only [List.all_eq_true, List.mem_range, Fin.forall_iff]

variable {order : ℕ}

theorem checkEntry_iff (root ceiling : FractionCode) (row : List FractionCode)
    (steps : List Bool) (left right : Fin (order + 1)) :
    checkEntry (order + 1) root ceiling row steps left.val right.val = true ↔
      ((order + 1 : ℕ) : ℝ) * |word root.value (gridGain order row) steps (axis right) left| <
        bill ceiling.value steps := by
  simp only [checkEntry, lt_iff, value_mul, value_whole, value_absolute, billCode_correct,
    ← decode_word]
  rfl

theorem checkBlock_iff (order : ℕ) (root ceiling : FractionCode) (row : List FractionCode)
    (length : ℕ) :
    checkBlock (order + 1) root ceiling row length = true ↔
      Block root.value ceiling.value (gridGain order row) length := by
  simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true
    (l := allWords length), mem_allWords, all_range_iff, checkEntry_iff, Block]

theorem checkHigh_iff (order : ℕ) (root ceiling error : FractionCode) (row : List FractionCode)
    (steps : List Bool) :
    checkHigh (order + 1) root ceiling error row steps = true ↔
      3 * bill ceiling.value steps + error.value <
        |gridGain order row (word root.value (gridGain order row) steps (actuator order))| := by
  rw [checkHigh, lt_iff, value_add, value_mul, value_whole, billCode_correct, Nat.cast_ofNat,
    value_absolute, dotCode_correct]
  change _ < |gridGain order row
    (decode order (wordCode _ _ _ _ (Fin.last order).val))| ↔ _
  rw [decode_word]
  rfl

theorem checkReject_iff (order : ℕ) (root ceiling : FractionCode) (row : List FractionCode)
    (length : ℕ) :
    checkReject (order + 1) root ceiling row length = true ↔
      Reject root.value ceiling.value (gridGain order row) length := by
  have error : (ratio 1 0 (length + 1)).value = tolerance length := by
    rw [value_ratio _ _ (Nat.succ_pos _)]
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, tolerance]
  have first : gridGain order row (axis 0) = (lookup row 0).value := by
    rw [gridGain, makeGain_axis]
    rfl
  simp only [checkReject, Bool.or_eq_true, lt_iff, value_add, value_neg, value_power,
    value_whole, Nat.cast_one, value_absolute, List.any_eq_true, mem_shortWords, checkHigh_iff,
    error, Reject, first, sub_eq_add_neg]

end Excitation
