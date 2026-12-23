module

public import Excitation.Fraction
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Excitation
open Set FractionCode

def tuples {Item : Type} (alphabet : List Item) (length : ℕ) : List (List Item) :=
  (List.range length).foldr (fun _ prev =>
    alphabet.flatMap fun symbol => prev.map (symbol :: ·)) [[]]

theorem mem_tuples {Item : Type} {alphabet values : List Item} {length : ℕ} :
    values ∈ tuples alphabet length ↔ values.length = length ∧ ∀ item ∈ values, item ∈ alphabet := by
  have all : ∀ indices : List ℕ, ∀ items : List Item,
      items ∈ indices.foldr (fun _ prev =>
        alphabet.flatMap fun symbol => prev.map (symbol :: ·)) [[]] ↔
        items.length = indices.length ∧ ∀ item ∈ items, item ∈ alphabet := by
    intro indices
    induction indices with
    | nil => intro items; cases items <;> simp
    | cons head tail ih =>
      intro items
      cases items with
      | nil => simp
      | cons first rest =>
        simp only [List.foldr_cons, List.mem_flatMap, List.mem_map, List.cons.injEq,
          List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
        constructor
        · rintro ⟨_, member, _, prev, rfl, rfl⟩
          exact ⟨((ih _).mp prev).1, member, ((ih _).mp prev).2⟩
        · rintro ⟨eq, member, others⟩
          exact ⟨first, member, rest, (ih _).mpr ⟨eq, others⟩, rfl, rfl⟩
  simpa [tuples] using all (List.range length) values

def allWords (length : ℕ) : List (List Bool) := tuples [true, false] length
def shortWords (length : ℕ) : List (List Bool) := (List.range (length + 1)).flatMap allWords

@[simp] theorem mem_allWords {steps : List Bool} {length : ℕ} :
    steps ∈ allWords length ↔ steps.length = length := by
  rw [allWords, mem_tuples, and_iff_left]
  intro item _
  cases item <;> simp

@[simp] theorem mem_shortWords {steps : List Bool} {length : ℕ} :
    steps ∈ shortWords length ↔ steps.length ≤ length := by
  simp [shortWords, List.mem_flatMap]

def gridDigits (dim length : ℕ) : List FractionCode :=
  let offset := boxSize dim * gridSize dim length
  (List.range (2 * offset + 1)).map fun index => ratio index offset (gridSize dim length)

def grid (dim length : ℕ) : List (List FractionCode) := tuples (gridDigits dim length) dim

def lookup (codes : List FractionCode) (idx : ℕ) : FractionCode := codes.getD idx (whole 0)

noncomputable def decode (order : ℕ) (codes : List FractionCode) : Chain order :=
  fun idx => (lookup codes idx.val).value

noncomputable def gridGain (order : ℕ) (codes : List FractionCode) : Readout order :=
  makeGain (decode order codes)

variable {order dim length : ℕ} {code : FractionCode} {codes : List FractionCode}

theorem digit_bound (member : code ∈ gridDigits dim length) : |code.value| ≤ (boxSize dim : ℝ) := by
  obtain ⟨index, inRange, rfl⟩ := List.mem_map.mp member
  have le : (index : ℝ) ≤ 2 * ((boxSize dim : ℝ) * gridSize dim length) := by
    exact_mod_cast Nat.le_of_lt_succ (List.mem_range.mp inRange)
  have pos : 0 < (gridSize dim length : ℝ) := by exact_mod_cast gridSize_pos dim length
  rw [value_ratio _ _ (gridSize_pos _ _), Nat.cast_mul, abs_le, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) index]

theorem digit_round (dim length : ℕ) {entry : ℝ} (bound : |entry| ≤ (boxSize dim : ℝ)) :
    ∃ code ∈ gridDigits dim length, |entry - code.value| ≤ mesh dim length := by
  have pos : 0 < (gridSize dim length : ℝ) := by exact_mod_cast gridSize_pos dim length
  let offset := boxSize dim * gridSize dim length
  let shifted := entry * gridSize dim length + offset
  have low : 0 ≤ shifted := by
    unfold shifted offset
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp bound).1 pos.le]
  have high : shifted ≤ ((2 * offset : ℕ) : ℝ) := by
    unfold shifted offset
    push_cast
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp bound).2 pos.le]
  refine ⟨ratio ⌊shifted⌋₊ offset (gridSize dim length), List.mem_map.mpr ⟨⌊shifted⌋₊,
    List.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩, ?_⟩
  · simpa only [Nat.floor_natCast] using Nat.floor_mono high
  rw [value_ratio _ _ (gridSize_pos _ _), mesh, ← mul_div_cancel_right₀ entry pos.ne',
    ← sub_div, abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos, abs_le]
  have lower := Nat.floor_le low
  have upper := Nat.lt_floor_add_one shifted
  unfold shifted at *
  constructor <;> linarith

theorem grid_inside (member : codes ∈ grid (order + 1) length) :
    InBox (gridGain order codes) := by
  obtain ⟨eq, valid⟩ := mem_tuples.mp member
  intro idx
  have lt : idx.val < codes.length := eq.symm ▸ idx.isLt
  rw [gridGain, makeGain_axis, decode, lookup, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt]
  exact digit_bound (valid _ (List.getElem_mem lt))

theorem grid_round (length : ℕ) {gain : Readout order} (inside : InBox gain) :
    ∃ codes ∈ grid (order + 1) length,
      Neighbor gain (gridGain order codes) (mesh (order + 1) length) := by
  choose digits member close using fun idx => digit_round (order + 1) length (inside idx)
  refine ⟨List.ofFn digits, mem_tuples.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
  · intro item mem
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp mem
    exact member idx
  intro idx
  have lt : idx.val < (List.ofFn digits).length := by simpa using idx.isLt
  rw [gridGain, makeGain_axis, decode, lookup, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_ofFn]
  exact close idx

end Excitation
