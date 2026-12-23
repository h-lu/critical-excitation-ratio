module

public import Excitation.Ticket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ} {base price root : ℝ}

theorem Gauge.resolve (measure : Gauge (Chain order)) (generator : EndChain order)
    (rate : ℝ) (small : rate < 1)
    (bound : ∀ point row, Supports measure.size point row →
      row (generator point) ≤ rate * measure.size point) :
    ∃ op : EndChain order, (∀ point, op point - generator (op point) = point) ∧
      (∀ point, op (point - generator point) = point) ∧
      ∀ point, measure.size (op point) ≤ (1 - rate)⁻¹ * measure.size point := by
  let prior := (1 : EndChain order) - generator
  have control (point : Chain order) : (1 - rate) * measure.size point ≤ measure.size (prior point) := by
    obtain ⟨row, support⟩ := measure.support point
    apply le_trans _ (support.2 _)
    change _ ≤ row (point - generator point)
    rw [map_sub, support.1]
    linarith [bound point row support]
  have injective : Function.Injective prior.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro point eq
    change prior point = 0 at eq
    by_contra nonzero
    have compare := control point
    rw [eq] at compare
    have zero := measure.le_norm 0
    rw [norm_zero, mul_zero] at zero
    exact (mul_pos (sub_pos.mpr small) (measure.positive nonzero)).not_ge (compare.trans zero)
  let equiv := (LinearEquiv.ofBijective prior.toLinearMap
    ⟨injective, LinearMap.injective_iff_surjective.mp injective⟩).toContinuousLinearEquiv
  refine ⟨equiv.symm.toContinuousLinearMap, equiv.apply_symm_apply, equiv.symm_apply_apply, ?_⟩
  intro point
  rw [le_inv_mul_iff₀ (sub_pos.mpr small)]
  exact (control (equiv.symm point)).trans_eq (congrArg measure.size (equiv.apply_symm_apply _))

theorem resolvent_ladder {op : EndChain order} (pos : 0 < root) (adjust : root * (1 - base) = 1)
    (identity : ∀ point, op point - free order base (op point) = point) :
    Ladder (op - root • (1 : EndChain order)) ∧ op (actuator order) (Fin.last order) ≠ 0 := by
  have step (point : Chain order) (idx : Fin (order + 1)) :
      op point idx = root * (point idx + shift order (op point) idx) := by
    have value := congrFun (identity point) idx
    rw [free_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at value
    rw [← value]
    linarith [congrArg (fun scale => scale * op point idx) adjust]
  have trivial_at (point : Chain order) (idx : Fin (order + 1))
      (clear : ∀ later, idx ≤ later → point later = 0) : op point idx = 0 := by
    induction idx using Fin.reverseInduction with
    | last => rw [step, shift_last, clear _ le_rfl, zero_add, mul_zero]
    | cast idx ih =>
      rw [step, shift_early, clear _ le_rfl, ih (fun later lt => clear later
        ((Fin.castSucc_le_succ idx).trans lt)), zero_add, mul_zero]
  constructor
  · intro point idx far
    change op point idx - root * point idx = 0 ↔ _
    rw [step, mul_add, add_sub_cancel_left, mul_eq_zero, or_iff_right pos.ne']
    cases idx using Fin.lastCases with
    | last =>
      rw [shift_last]
      exact iff_of_true rfl (fun later lt => False.elim ((Fin.le_last later).not_gt lt))
    | cast idx =>
      rw [shift_early, step]
      have higher : shift order (op point) idx.succ = 0 := by
        generalize eq : idx.succ = current
        cases current using Fin.lastCases with
        | last => simp
        | cast next =>
          rw [shift_early]
          apply trivial_at
          intro later lt
          apply far
          simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at eq
          simp only [Fin.le_iff_val_le_val, Fin.val_succ] at lt
          simp only [Fin.val_castSucc]
          omega
      rw [higher, add_zero, mul_eq_zero, or_iff_right pos.ne']
      constructor
      · intro zero later lt
        by_cases same : later = idx.succ
        · rwa [same]
        apply far
        simp only [Fin.ext_iff, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *
        omega
      · exact fun clear => clear _ Fin.castSucc_lt_succ
  · rw [step, actuator_last, shift_last, add_zero, mul_one]
    exact pos.ne'

theorem Priced.ticket (paid : Priced order base price) (small : price < 1)
    (pos : 0 < root) (adjust : root * (1 - base) = 1) :
    Ticket order root (1 - price)⁻¹ := by
  obtain ⟨gain, measure, bound⟩ := paid
  obtain ⟨off, off_right, off_left, first⟩ := measure.resolve (free order base) price small
    (fun point row support => (bound point row support).1)
  obtain ⟨onOp, on_right, _, last⟩ := measure.resolve (fixed base gain) 0 zero_lt_one
    (fun point row support => by rw [zero_mul]; exact (bound point row support).2)
  obtain ⟨ladder, nz⟩ := resolvent_ladder pos adjust off_right
  obtain ⟨change, col, transform⟩ := ladder.coordinates nz
  let gain' := (gain.comp onOp).comp change.toContinuousLinearMap
  have action (point : Chain order) : change (free order root point) = off (change point) := by
    rw [free_apply, map_add, map_smul, transform]
    exact sub_add_cancel _ _
  have closed (point : Chain order) : change (fixed root gain' point) = onOp (change point) := by
    rw [fixed_apply, map_sub, action, map_smul, col]
    have inverse := on_right (change point)
    rw [fixed_apply, ← sub_add] at inverse
    have formula : onOp (change point) - free order base (onOp (change point)) =
        change point - gain (onOp (change point)) • actuator order := by
      rw [eq_sub_iff_add_eq]
      exact inverse
    rw [← map_smul, ← map_sub]
    change off (change point - gain (onOp (change point)) • actuator order) = _
    rw [← formula, off_left]
  refine ⟨gain', measure.pull change, fun point => ?_⟩
  simp only [Gauge.pull, action, closed]
  exact ⟨first _, by simpa using last (change point)⟩

theorem ticket_of_high (large : 1 < root) (high : unitPrice (order + 1) < price)
    (small : ((order + 1 : ℕ) : ℝ) * (root - 1) * price < 1) :
    Ticket order root (1 - ((order + 1 : ℕ) : ℝ) * (root - 1) * price)⁻¹ := by
  have pos := zero_lt_one.trans large
  have bigger : 0 < root - 1 := sub_pos.mpr large
  have bound : ((order + 1 : ℕ) : ℝ) * ((root - 1) / root) * unitPrice (order + 1) <
      ((order + 1 : ℕ) : ℝ) * (root - 1) * price := by
    have le := div_le_self bigger.le large.le
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (mul_le_mul_of_nonneg_left le (by positivity)) high
      (unitPrice_pos (Nat.succ_pos order)).le (by positivity)
  exact (priced_of_gt (div_pos bigger pos) bound).ticket small pos (by field_simp; ring)

end Excitation
