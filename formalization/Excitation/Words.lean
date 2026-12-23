module

public import Excitation.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling : ℝ} {gain : Readout order} {measure : Gauge (Chain order)}

def letter (root : ℝ) (gain : Readout order) (loss : Bool) : EndChain order :=
  if loss then free order root else fixed root gain

def word (root : ℝ) (gain : Readout order) : List Bool → EndChain order
  | [] => 1
  | loss :: rest => letter root gain loss * word root gain rest

def bill (ceiling : ℝ) (steps : List Bool) : ℝ := ceiling ^ steps.count true

@[simp] theorem word_nil (point : Chain order) : word root gain [] point = point := rfl

@[simp] theorem word_loss (steps : List Bool) (point : Chain order) :
    word root gain (true :: steps) point = free order root (word root gain steps point) := rfl

@[simp] theorem word_on (steps : List Bool) (point : Chain order) :
    word root gain (false :: steps) point = fixed root gain (word root gain steps point) := rfl

theorem word_append (root : ℝ) (gain : Readout order) (later earlier : List Bool) :
    word root gain (later ++ earlier) = word root gain later * word root gain earlier := by
  induction later with
  | nil => simp [word]
  | cons loss later ih => simp [word, ih, mul_assoc]

@[simp] theorem bill_nil (ceiling : ℝ) : bill ceiling [] = 1 := by simp [bill]

@[simp] theorem bill_loss (ceiling : ℝ) (steps : List Bool) :
    bill ceiling (true :: steps) = ceiling * bill ceiling steps := by
  simp [bill, pow_succ']

@[simp] theorem bill_on (ceiling : ℝ) (steps : List Bool) :
    bill ceiling (false :: steps) = bill ceiling steps := by simp [bill]

theorem bill_append (ceiling : ℝ) (later earlier : List Bool) :
    bill ceiling (later ++ earlier) = bill ceiling later * bill ceiling earlier := by
  simp [bill, List.count_append, pow_add]

theorem bill_pos (pos : 0 < ceiling) (steps : List Bool) : 0 < bill ceiling steps := pow_pos pos _

def WordBound (root ceiling : ℝ) (gain : Readout order) : Prop :=
  ∃ cap : ℝ, ∀ steps : List Bool, ‖word root gain steps‖ ≤ cap * bill ceiling steps

def ReadBound (root ceiling : ℝ) (gain : Readout order) (cap : ℝ) : Prop :=
  ∀ steps : List Bool, |gain (word root gain steps (actuator order))| ≤ cap * bill ceiling steps

theorem Accepts.products (good : Accepts root ceiling gain measure) (pos : 0 < ceiling)
    (point : Chain order) (steps : List Bool) :
    measure.size (word root gain steps point) ≤ bill ceiling steps * measure.size point := by
  induction steps with
  | nil => simp
  | cons loss steps ih =>
    cases loss with
    | false =>
      rw [word_on, bill_on]
      exact (good _).2.trans ih
    | true =>
      rw [word_loss, bill_loss, mul_assoc]
      exact (good _).1.trans (mul_le_mul_of_nonneg_left ih pos.le)

theorem Accepts.readBound (good : Accepts root ceiling gain measure) (pos : 0 < ceiling) :
    ReadBound root ceiling gain (ceiling + 1) := by
  intro steps
  apply le_of_mul_le_mul_right _ (measure.positive (actuator_ne order))
  rw [mul_assoc]
  exact (good.gain_bound _).trans (mul_le_mul_of_nonneg_left (good.products pos _ _)
    (by positivity))

theorem Accepts.axis_bound (good : Accepts root ceiling gain measure) (pos : 0 < ceiling)
    (large : 1 < root) (idx : Fin (order + 1)) :
    |gain (axis idx)| ≤ (ceiling + 1) * (ceiling + root) ^ (order + 1) := by
  have root_pos := zero_lt_one.trans large
  have orbit (power : ℕ) : measure.size ((shift order ^ power) (actuator order)) ≤
      (ceiling + root) ^ power * measure.size (actuator order) := by
    induction power with
    | zero => simp
    | succ power ih =>
      let point := (shift order ^ power) (actuator order)
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
      change measure.size (shift order point) ≤ (ceiling + root) * measure.size point
      rw [show shift order point = free order root point - root • point by
        rw [free_apply, add_sub_cancel_right]]
      apply (measure.sub_le _ _).trans
      rw [measure.scale _ root_pos.le, add_mul]
      exact add_le_add (good _).1 le_rfl
  apply le_of_mul_le_mul_right _ (measure.positive (actuator_ne order))
  rw [mul_assoc]
  refine (good.gain_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← shift_basis idx]
  exact (orbit _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (by omega)) (measure.nonneg _))

theorem WordBound.accepts (pos : 0 < ceiling) (bound : WordBound root ceiling gain) :
    ∃ measure : Gauge (Chain order), Accepts root ceiling gain measure := by
  obtain ⟨cap, uniform⟩ := bound
  let family := range fun steps => (bill ceiling steps)⁻¹ • word root gain steps
  have identity : (1 : EndChain order) ∈ family := ⟨[], by simp [word]⟩
  have enclosed : family ⊆ closedBall 0 cap := by
    rintro _ ⟨steps, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (bill_pos pos _)).le,
      inv_mul_le_iff₀ (bill_pos pos _), mul_comm]
    exact uniform steps
  have compact := (isCompact_closedBall _ _).closure_of_subset enclosed
  have achieved (point : Chain order) : ∃ op ∈ closure family,
      IsMaxOn (fun op : EndChain order => ‖op point‖) (closure family) op :=
    compact.exists_isMaxOn ⟨_, subset_closure identity⟩
      ((continuous_id.clm_apply continuous_const).norm.continuousOn)
  choose maximizing member maximum using achieved
  let size (point : Chain order) := ‖maximizing point point‖
  have dominates (point : Chain order) (op : EndChain order) (inside : op ∈ closure family) :
      ‖op point‖ ≤ size point := maximum point inside
  have inverse (point : Chain order) : ‖point‖ ≤ 1 * size point := by
    simpa using dominates point _ (subset_closure identity)
  have upper (point : Chain order) : size point ≤ cap * ‖point‖ := by
    have norm_bound := mem_closedBall_zero_iff.mp (closure_minimal enclosed isClosed_closedBall
      (member point))
    exact (maximizing point).le_of_opNorm_le norm_bound _
  have symmetric (point : Chain order) : size (-point) = size point := by
    apply le_antisymm
    · unfold size
      rw [map_neg, norm_neg]
      exact dominates _ _ (member _)
    · simpa [size] using dominates (-point) _ (member point)
  have supporting (point : Chain order) : ∃ row, Supports size point row := by
    obtain ⟨row, support, _⟩ := norm_support (maximizing point point)
    exact ⟨row.comp (maximizing point), support.1, fun other => support.2 _ |>.trans
      (dominates other _ (member point))⟩
  have cap_pos : 0 < cap := by
    have unit := mem_closedBall_zero_iff.mp (enclosed identity)
    exact lt_of_lt_of_le (norm_pos_iff.mpr one_ne_zero) unit
  let measure : Gauge (Chain order) :=
    ⟨size, fun _ => norm_nonneg _, symmetric, cap, 1, cap_pos, one_pos, upper, inverse, supporting⟩
  refine ⟨measure, fun point => ?_⟩
  have contract (loss : Bool) : size (letter root gain loss point) ≤ bill ceiling [loss] * size point := by
    let target := {op : EndChain order | ‖op (letter root gain loss point)‖ ≤
      bill ceiling [loss] * size point}
    have closed : IsClosed target := isClosed_le
      (continuous_id.clm_apply continuous_const).norm continuous_const
    have included : family ⊆ target := by
      rintro _ ⟨steps, rfl⟩
      have estimate := dominates point _ (subset_closure (s := family) (mem_range_self (steps ++ [loss])))
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (bill_pos pos _)).le,
        inv_mul_le_iff₀ (bill_pos pos _), bill_append, word_append, mul_apply_eq_comp,
        show word root gain [loss] = letter root gain loss by simp [word]] at estimate
      change ‖((bill ceiling steps)⁻¹ • word root gain steps) (letter root gain loss point)‖ ≤ _
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (bill_pos pos _)).le,
        inv_mul_le_iff₀ (bill_pos pos _), ← mul_assoc]
      exact estimate
    exact closure_minimal included closed (member _)
  exact ⟨by simpa [measure, letter] using contract true,
    by simpa [measure, letter] using contract false⟩

end Excitation
