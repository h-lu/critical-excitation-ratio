module

public import Excitation.FiniteProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open Set
namespace Excitation
open FractionCode

def rootCode (dim scale : ℕ) : FractionCode :=
  (whole 1).add (ratio 4 0 (scale * dim))

def roofCode (scale index : ℕ) : FractionCode :=
  (whole 1).add (ratio (4 * index) 0 (scale * scale))

def validate (dim scale index length : ℕ) : Bool :=
  decide (scale ≤ 10 * index) && decide (index ≤ scale) &&
    blockFound dim (rootCode dim scale) (roofCode scale (index + 200)) length &&
    allExcluded dim (rootCode dim scale) (roofCode scale index) length

theorem prim_rootCode : Primrec₂ rootCode := by
  open Primrec in
    exact Primrec₂.mk (prim_add.comp (const (whole 1))
      (prim_ratio (const 4) (const 0) (nat_mul.comp snd fst)))

theorem prim_roofCode : Primrec₂ roofCode := by
  open Primrec in
    exact Primrec₂.mk (prim_add.comp (const (whole 1))
      (prim_ratio (nat_mul.comp (const 4) snd) (const 0) (nat_mul.comp fst fst)))

theorem prim_validate {Input : Type} [Primcodable Input] {dim scale index length : Input → ℕ}
    (hd : Primrec dim) (hs : Primrec scale) (hi : Primrec index) (hl : Primrec length) :
    Primrec (fun arg => validate (dim arg) (scale arg) (index arg) (length arg)) := by
  open Primrec in
    exact Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (nat_le.decide.comp hs (nat_mul.comp (const 10) hi))
        (nat_le.decide.comp hi hs))
      (prim_blockFound hd (prim_rootCode.comp hd hs)
        (prim_roofCode.comp hs (nat_add.comp hi (const 200))) hl))
      (prim_allExcluded hd (prim_rootCode.comp hd hs) (prim_roofCode.comp hs hi) hl)

variable {dim order scale index length : ℕ}

theorem Huge.nat_pos (high : Huge scale) : 0 < scale := by exact_mod_cast high.pos

theorem rootCode_eq (high : Huge scale) (pos : 0 < dim) :
    (rootCode dim scale).value = trialRoot dim (1 / scale) := by
  rw [rootCode, value_add, value_whole, value_ratio _ _ (Nat.mul_pos high.nat_pos pos), trialRoot]
  push_cast
  rw [sub_zero, ← div_div, mul_one_div]

theorem roofCode_eq (high : Huge scale) (index : ℕ) :
    (roofCode scale index).value = 1 + 4 * (1 / (scale : ℝ)) * (index / (scale : ℝ)) := by
  rw [roofCode, value_add, value_whole, value_ratio _ _ (Nat.mul_pos high.nat_pos high.nat_pos)]
  push_cast
  rw [sub_zero, mul_one_div, div_mul_div_comm]

theorem rootCode_mem (high : Huge scale) (pos : 0 < dim) :
    (rootCode dim scale).value ∈ Ioc (1 : ℝ) 2 := by
  rw [rootCode_eq high pos]
  have step := high.stepSize
  refine ⟨trial_root_gt pos step.1, ?_⟩
  have positive := step.1
  have bound := div_le_self (show 0 ≤ 4 * (1 / (scale : ℝ)) by positivity)
    (show (1 : ℝ) ≤ dim by exact_mod_cast pos)
  unfold trialRoot
  linarith [step.2]

theorem roofCode_mem (high : Huge scale) (le : index ≤ scale + 200) :
    (roofCode scale index).value ∈ Icc (1 : ℝ) 2 := by
  rw [roofCode_eq high]
  have pos := high.pos
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have small : (index : ℝ) / scale ≤ 2 := by
    rw [div_le_iff₀ pos]
    have bound : (index : ℝ) ≤ scale + 200 := by exact_mod_cast le
    unfold Huge at high
    linarith
  have step := high.stepSize
  have positive := step.1
  linarith [mul_le_mul_of_nonneg_left small positive.le, step.2]

theorem sampled_bound (high : Huge scale)
    (ticket : Ticket order (rootCode (order + 1) scale).value (roofCode scale index).value) :
    unitPrice (order + 1) ≤ index / (scale : ℝ) := by
  have le := ticket.bound (rootCode_mem high (Nat.succ_pos order)).1
  have pos : (0 : ℝ) < ((order + 1 : ℕ) : ℝ) := by positivity
  rw [rootCode_eq high (Nat.succ_pos _), trialRoot, add_sub_cancel_left, mul_div_cancel₀ _ pos.ne',
    roofCode_eq high, add_sub_cancel_left] at le
  have := high.pos
  exact le_of_mul_le_mul_left le (by positivity)

theorem sampled_lower (high : Huge scale)
    (no : ¬ Ticket order (rootCode (order + 1) scale).value (roofCode scale index).value) :
    ((index : ℝ) - 100) / scale < unitPrice (order + 1) := by
  by_contra! le
  obtain ⟨gain, measure, good⟩ := trial_smooth high.stepSize order
  have ticket : Ticket order (trialRoot (order + 1) (1 / scale))
      (trialCeiling (unitPrice (order + 1)) (1 / scale)) := ⟨gain, measure, good.1⟩
  apply no
  rw [rootCode_eq high (Nat.succ_pos _), roofCode_eq high]
  apply ticket.mono
  unfold trialCeiling
  have pos := high.pos
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_div] at le
  rw [mul_one_div]
  linarith

def ValidPrice (dim scale index : ℕ) : Prop :=
  scale ≤ 10 * index ∧ index ≤ scale ∧
    ((index : ℝ) - 100) / scale < unitPrice dim ∧ unitPrice dim ≤ ((index : ℝ) + 200) / scale

theorem validate_sound (high : Huge scale) (pos : 0 < dim)
    (checked : validate dim scale index length = true) : ValidPrice dim scale index := by
  cases dim with
  | zero => omega
  | succ order =>
    simp only [validate, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨first, last⟩, block⟩, rejected⟩ := checked
    have below := allExcluded_sound (rootCode_mem high (Nat.succ_pos order))
      (roofCode_mem high (by omega : index ≤ scale + 200)) rejected
    have above := blockFound_sound (roofCode_mem high (show index + 200 ≤ scale + 200 by omega)).1 block
    refine ⟨first, last, sampled_lower high below, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using sampled_bound high above

end Excitation
