module

public import Excitation.Ladder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ} {root ceiling : ℝ} {gain : Readout order}

def free (order : ℕ) (root : ℝ) : EndChain order := shift order + root • (1 : EndChain order)

def fixed (root : ℝ) (gain : Readout order) : EndChain order :=
  free order root - gain.smulRight (actuator order)

theorem free_apply (root : ℝ) (point : Chain order) :
    free order root point = shift order point + root • point := rfl

theorem fixed_apply (root : ℝ) (gain : Readout order) (point : Chain order) :
    fixed root gain point = free order root point - gain point • actuator order := rfl

theorem fixed_early (root : ℝ) (gain : Readout order) (point : Chain order) (idx : Fin order) :
    fixed root gain point idx.castSucc = point idx.succ + root * point idx.castSucc := by
  simp [fixed_apply, free_apply]

theorem fixed_last (root : ℝ) (gain : Readout order) (point : Chain order) :
    fixed root gain point (Fin.last order) = root * point (Fin.last order) - gain point := by
  simp [fixed_apply, free_apply]

def Accepts (root ceiling : ℝ) (gain : Readout order) (measure : Gauge (Chain order)) : Prop :=
  ∀ point, measure.size (free order root point) ≤ ceiling * measure.size point ∧
    measure.size (fixed root gain point) ≤ measure.size point

def Ticket (order : ℕ) (root ceiling : ℝ) : Prop :=
  ∃ (gain : Readout order) (measure : Gauge (Chain order)), Accepts root ceiling gain measure

def Smoothed (root ceiling : ℝ) (gain : Readout order) (measure : Gauge (Chain order)) : Prop :=
  Accepts root ceiling gain measure ∧
    ∀ point, measure.size ((2 : ℝ) • fixed root gain point - point) ≤ measure.size point

theorem Ticket.mono (ticket : Ticket order root ceiling) {larger : ℝ} (le : ceiling ≤ larger) :
    Ticket order root larger := by
  obtain ⟨gain, measure, paid⟩ := ticket
  exact ⟨gain, measure, fun point => ⟨(paid point).1.trans
    (mul_le_mul_of_nonneg_right le (measure.nonneg _)), (paid point).2⟩⟩

theorem Ticket.priced (ticket : Ticket order root ceiling) :
    Priced order (root - 1) (ceiling - 1) := by
  obtain ⟨gain, measure, paid⟩ := ticket
  refine ⟨gain, measure, fun point row support => ?_⟩
  obtain ⟨first, second⟩ := paid point
  have left := (support.2 _).trans first
  have right := (support.2 _).trans second
  rw [free_apply, map_add, map_smul, smul_eq_mul, support.1] at left
  rw [fixed_apply, free_apply, map_sub, map_add, map_smul, smul_eq_mul, support.1] at right
  rw [map_sub, map_add, map_smul, smul_eq_mul, support.1]
  constructor <;> linarith

theorem Ticket.bound (ticket : Ticket order root ceiling) (large : 1 < root) :
    ((order + 1 : ℕ) : ℝ) * (root - 1) * unitPrice (order + 1) ≤ ceiling - 1 :=
  ticket.priced.bound (sub_pos.mpr large)

theorem Gauge.sub_le {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (measure : Gauge Space) (point other : Space) :
    measure.size (point - other) ≤ measure.size point + measure.size other := by
  rw [sub_eq_add_neg, ← measure.symmetric other]
  exact measure.subadditive _ _

theorem Gauge.scale_abs {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (measure : Gauge Space) (scalar : ℝ) (point : Space) :
    measure.size (scalar • point) = |scalar| * measure.size point := by
  rcases le_total 0 scalar with le | le
  · rw [abs_of_nonneg le, measure.scale _ le]
  · rw [abs_of_nonpos le, ← measure.scale _ (neg_nonneg.mpr le), neg_smul, measure.symmetric]

theorem Accepts.gain_bound {measure : Gauge (Chain order)} (good : Accepts root ceiling gain measure)
    (point : Chain order) :
    |gain point| * measure.size (actuator order) ≤ (ceiling + 1) * measure.size point := by
  rw [← measure.scale_abs, show gain point • actuator order =
    free order root point - fixed root gain point by rw [fixed_apply, sub_sub_cancel]]
  rw [add_mul, one_mul]
  exact (measure.sub_le _ _).trans (add_le_add (good point).1 (good point).2)

theorem Ticket.smooth (ticket : Ticket order (2 * root - 1) (2 * ceiling - 1)) :
    ∃ (gain : Readout order) (measure : Gauge (Chain order)), Smoothed root ceiling gain measure := by
  obtain ⟨prior, measure, paid⟩ := ticket
  let change := dilate order (1 / 2) (by norm_num)
  let gain := ((2 : ℝ) ^ (order + 1))⁻¹ • prior.comp change.toContinuousLinearMap
  have first (point : Chain order) : (2 : ℝ) • change (free order root point) =
      free order (2 * root - 1) (change point) + change point := by
    rw [free_apply, free_apply, map_add, map_smul]
    have commuted : change (shift order point) = (1 / 2 : ℝ) • shift order (change point) :=
      dilate_shift (by norm_num : (0 : ℝ) < 1 / 2) point
    rw [commuted]
    module
  have second (point : Chain order) : (2 : ℝ) • change (fixed root gain point) =
      fixed (2 * root - 1) prior (change point) + change point := by
    rw [fixed_apply, map_sub, smul_sub, first, fixed_apply]
    have col : change (actuator order) = (2 : ℝ) ^ order • actuator order := by
      simpa [change, one_div] using dilate_actuator (order := order) (by norm_num : (0 : ℝ) < 1 / 2)
    have transformed : (2 : ℝ) • change (gain point • actuator order) =
        prior (change point) • actuator order := by
      rw [map_smul, col, ← mul_smul, ← mul_smul]
      congr 1
      change 2 * (((2 : ℝ) ^ (order + 1))⁻¹ * prior (change point)) * 2 ^ order = _
      rw [pow_succ]
      field_simp
    rw [transformed]
    abel
  refine ⟨gain, measure.pull change, fun point => ?_, fun point => ?_⟩
  · obtain ⟨left, right⟩ := paid (change point)
    have off := measure.subadditive (free order (2 * root - 1) (change point)) (change point)
    have full := measure.subadditive (fixed (2 * root - 1) prior (change point)) (change point)
    rw [← first, measure.scale _ (by norm_num : (0 : ℝ) ≤ 2)] at off
    rw [← second, measure.scale _ (by norm_num : (0 : ℝ) ≤ 2)] at full
    simp only [Gauge.pull]
    constructor <;> linarith
  · simp only [Gauge.pull, map_sub, map_smul, second, add_sub_cancel_right]
    exact (paid _).2

end Excitation
