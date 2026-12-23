module

public import Excitation.Grid

@[expose] public section
namespace Excitation
open FractionCode

def dotCode (dim : ℕ) (row column : List FractionCode) : FractionCode :=
  (List.range dim).foldr (fun idx total => ((lookup row idx).mul (lookup column idx)).add total)
    (whole 0)

def startCode (dim column : ℕ) : List FractionCode :=
  (List.range dim).map fun index => if index = column then whole 1 else whole 0

def stepCode (dim : ℕ) (root : FractionCode) (row : List FractionCode) (loss : Bool)
    (column : List FractionCode) : List FractionCode :=
  (List.range dim).map fun index =>
    let extra := if index + 1 < dim then lookup column (index + 1)
      else bif loss then whole 0 else (dotCode dim row column).neg
    (root.mul (lookup column index)).add extra

def wordCode (dim : ℕ) (root : FractionCode) (row : List FractionCode)
    (steps : List Bool) (column : ℕ) : List FractionCode :=
  steps.foldr (stepCode dim root row) (startCode dim column)

def billCode (ceiling : FractionCode) (steps : List Bool) : FractionCode :=
  steps.foldr (fun loss total => bif loss then ceiling.mul total else total) (whole 1)

variable {order : ℕ}

theorem dotCode_correct (order : ℕ) (row column : List FractionCode) :
    (dotCode (order + 1) row column).value = gridGain order row (decode order column) := by
  let term := fun idx => (lookup row idx).value * (lookup column idx).value
  have all : ∀ indices : List ℕ,
      (indices.foldr (fun idx total => ((lookup row idx).mul (lookup column idx)).add total)
        (whole 0)).value = (indices.map term).sum := by
    intro indices
    induction indices with
    | nil => simp
    | cons head tail ih => simp [ih, term]
  rw [dotCode, all, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range, readout_sum]
  simp only [gridGain, makeGain_axis, decode]

theorem lookup_range {index dim : ℕ} (lt : index < dim) (entry : ℕ → FractionCode) :
    lookup ((List.range dim).map entry) index = entry index := by
  have valid : index < (List.range dim).length := by simpa only [List.length_range] using lt
  simp [lookup, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem valid]

theorem decode_start (idx : Fin (order + 1)) :
    decode order (startCode (order + 1) idx.val) = axis idx := by
  funext index
  rw [decode, startCode, lookup_range index.isLt, axis, Pi.single_apply]
  by_cases eq : index = idx
  · simp [eq]
  · simp [eq, show index.val ≠ idx.val from fun same => eq (Fin.ext same)]

theorem decode_step (order : ℕ) (root : FractionCode) (row column : List FractionCode)
    (loss : Bool) :
    decode order (stepCode (order + 1) root row loss column) =
      letter root.value (gridGain order row) loss (decode order column) := by
  funext index
  induction index using Fin.lastCases with
  | last =>
    rw [decode, stepCode, lookup_range (Fin.last order).isLt]
    cases loss
    · change _ = fixed _ _ _ _
      rw [fixed_last]
      simp [dotCode_correct, sub_eq_add_neg, decode]
    · change _ = free _ _ _ _
      rw [free_apply, Pi.add_apply, shift_last]
      simp [decode]
  | cast idx =>
    rw [decode, stepCode, lookup_range idx.castSucc.isLt]
    have lt : idx.castSucc.val + 1 < order + 1 := Nat.succ_lt_succ idx.isLt
    simp only [ite_eq_left lt, value_add, value_mul]
    cases loss
    · change _ = fixed _ _ _ _
      rw [fixed_early, add_comm]
      rfl
    · change _ = free _ _ _ _
      rw [free_apply, Pi.add_apply, shift_early, add_comm]
      rfl

theorem decode_word (root : FractionCode) (row : List FractionCode) (steps : List Bool)
    (column : Fin (order + 1)) :
    decode order (wordCode (order + 1) root row steps column.val) =
      word root.value (gridGain order row) steps (axis column) := by
  induction steps with
  | nil => exact decode_start column
  | cons loss steps ih =>
    rw [wordCode, List.foldr_cons, decode_step]
    unfold wordCode at ih
    rw [ih]
    rfl

@[simp] theorem billCode_correct (ceiling : FractionCode) (steps : List Bool) :
    (billCode ceiling steps).value = bill ceiling.value steps := by
  induction steps with
  | nil => simp [billCode, bill]
  | cons loss steps ih =>
    cases loss <;> simp only [billCode, List.foldr_cons, Bool.cond_false, Bool.cond_true, value_mul,
      bill_loss, bill_on] at * <;> rw [ih]

end Excitation
