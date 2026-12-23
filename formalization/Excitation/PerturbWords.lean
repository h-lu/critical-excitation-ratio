module

public import Excitation.GainBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {order length : ℕ} {root ceiling distance : ℝ} {gain other : Readout order}

theorem InBox.product_le (bounded : InBox gain) (hr : root ∈ Ioc (1 : ℝ) 2) (steps : List Bool) :
    ‖word root gain steps‖ ≤ (gridBase (order + 1) : ℝ) ^ steps.length := by
  induction steps with
  | nil => simp [word]
  | cons loss steps ih =>
    rw [word, List.length_cons, pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ((bounded.letter_bound hr loss).trans ?_) ih
      (norm_nonneg _) (by positivity))
    exact_mod_cast (show ampSize (order + 1) ≤ gridBase (order + 1) by unfold gridBase; omega)

theorem Neighbor.word_le (close : Neighbor gain other distance) (pos : 0 ≤ distance)
    (bounded : InBox gain) (inside : InBox other) (hr : root ∈ Ioc (1 : ℝ) 2)
    (steps : List Bool) :
    ‖word root gain steps - word root other steps‖ ≤
      (gridBase (order + 1) : ℝ) ^ steps.length * distance := by
  induction steps with
  | nil => simpa [word] using pos
  | cons loss steps ih =>
    rw [word, word, List.length_cons, pow_succ']
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (letter root gain loss * word root other steps) _).trans ?_
    rw [← mul_sub, ← sub_mul]
    have first := (norm_mul_le _ _).trans (mul_le_mul (bounded.letter_bound hr loss) ih
      (norm_nonneg _) (Nat.cast_nonneg _))
    have last := (norm_mul_le _ _).trans (mul_le_mul (close.letter_le pos root loss)
      (inside.product_le hr steps) (norm_nonneg _) (by positivity))
    refine (add_le_add first last).trans_eq ?_
    rw [gridBase, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem Neighbor.entry_le (close : Neighbor gain other (mesh (order + 1) length))
    (bounded : InBox gain) (inside : InBox other) (hr : root ∈ Ioc (1 : ℝ) 2)
    {steps : List Bool} (le : steps.length ≤ length) (left right : Fin (order + 1)) :
    |word root gain steps (axis right) left - word root other steps (axis right) left| ≤
      tolerance length := by
  let mat := word root gain steps - word root other steps
  have bound : ‖mat‖ ≤ tolerance length :=
    (close.word_le (mesh_pos _ _).le bounded inside hr steps).trans (mesh_control (by omega))
  have cost := (norm_le_pi_norm (mat (axis right)) left).trans (mat.le_of_opNorm_le bound _)
  rw [axis_norm, mul_one, Real.norm_eq_abs] at cost
  exact cost

theorem Neighbor.read_le (close : Neighbor gain other (mesh (order + 1) length))
    (bounded : InBox gain) (inside : InBox other) (hr : root ∈ Ioc (1 : ℝ) 2)
    {steps : List Bool} (le : steps.length ≤ length) :
    |gain (word root gain steps (actuator order)) - other (word root other steps (actuator order))| ≤
      tolerance length := by
  have pos := (mesh_pos (order + 1) length).le
  have delta := close.word_le pos bounded inside hr steps
  have first := (word root gain steps - word root other steps).le_of_opNorm_le delta (actuator order)
  have last := (word root other steps).le_of_opNorm_le (inside.product_le hr steps) (actuator order)
  rw [actuator_norm, mul_one, sub_apply] at first
  rw [actuator_norm, mul_one] at last
  refine (abs_sub_le _ (gain (word root other steps (actuator order))) _).trans ?_
  rw [← map_sub, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  have left := (gain.le_opNorm _).trans
    (mul_le_mul (show ‖gain‖ ≤ ampSize (order + 1) by linarith [bounded.norm_le])
      first (norm_nonneg _) (Nat.cast_nonneg _))
  have right := ((gain - other).le_opNorm _).trans
    (mul_le_mul (close.norm_le pos) last (norm_nonneg _) (by positivity))
  refine (add_le_add left right).trans (le_trans ?_ (mesh_control (dim := order + 1)
    (Nat.succ_le_succ le)))
  rw [pow_succ', gridBase, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem nearby_block (close : Neighbor gain other (mesh (order + 1) length))
    (bounded : InBox gain) (inside : InBox other) (hr : root ∈ Ioc (1 : ℝ) 2) (hc : 1 ≤ ceiling)
    (large : 2 * (order + 1) ≤ length)
    (small : ∀ steps : List Bool, steps.length = length → ∀ left right : Fin (order + 1),
      ((order + 1 : ℕ) : ℝ) * |word root gain steps (axis right) left| ≤
        1 / 2 * bill ceiling steps) :
    Block root ceiling other length := by
  refine ⟨by omega, fun steps eq left right => ?_⟩
  have tiny : ((order + 1 : ℕ) : ℝ) * tolerance length < 1 / 2 := by
    rw [tolerance, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [one_mul, mul_comm]
    exact_mod_cast (by omega : 2 * (order + 1) < length + 1)
  have diff := close.entry_le bounded inside hr eq.le left right
  rw [abs_sub_comm] at diff
  have low := (abs_sub_abs_le_abs_sub _ _).trans diff
  have use := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) (order + 1))
  linarith [small steps eq left right, bill_ge_one hc steps]

end Excitation
