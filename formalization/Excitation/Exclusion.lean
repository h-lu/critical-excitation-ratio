module

public import Excitation.PerturbWords
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace Excitation

variable {order length : ℕ} {root ceiling : ℝ} {gain other : Readout order}
  {measure : Gauge (Chain order)}

def Reject (root ceiling : ℝ) (gain : Readout order) (length : ℕ) : Prop :=
  |gain (axis 0)| + tolerance length < (root - 1) ^ (order + 1) ∨
    ∃ steps : List Bool, steps.length ≤ length ∧
      3 * bill ceiling steps + tolerance length <
        |gain (word root gain steps (actuator order))|

theorem Accepts.not_rejected (good : Accepts root ceiling gain measure) (hr : root ∈ Ioc (1 : ℝ) 2)
    (hc : ceiling ∈ Icc (1 : ℝ) 2) (inside : InBox other)
    (close : Neighbor gain other (mesh (order + 1) length)) :
    ¬ Reject root ceiling other length := by
  rintro (low | ⟨steps, short, bad⟩)
  · have le := (abs_sub_abs_le_abs_sub _ _).trans ((close 0).trans (mesh_le _ _))
    linarith [good.visible hr.1]
  · have diff := close.read_le (good.inBox hr hc) inside hr short
    rw [abs_sub_comm] at diff
    have le := (abs_sub_abs_le_abs_sub _ _).trans diff
    have cost := (good.readBound (zero_lt_one.trans_le hc.1) steps).trans
      (mul_le_mul_of_nonneg_right (show ceiling + 1 ≤ 3 by linarith [hc.2])
        (bill_pos (zero_lt_one.trans_le hc.1) steps).le)
    linarith

theorem Reject.mono {later : ℕ} (bad : Reject root ceiling gain length)
    (le : length ≤ later) : Reject root ceiling gain later := by
  rcases bad with low | ⟨steps, small, high⟩
  · exact Or.inl (by linarith [tolerance_mono le])
  · exact Or.inr ⟨steps, small.trans le, by linarith [tolerance_mono le]⟩

theorem word_state_continuous (root : ℝ) (point : Chain order) (steps : List Bool) :
    Continuous (fun gain : Readout order => word root gain steps point) := by
  induction steps with
  | nil => exact continuous_const
  | cons loss steps ih =>
    cases loss
    · simp only [word_on, fixed_apply]
      exact ((free order root).continuous.comp ih).sub
        ((continuous_id.clm_apply ih).smul continuous_const)
    · exact (free order root).continuous.comp ih

theorem reject_open (order : ℕ) (root ceiling : ℝ) (length : ℕ) :
    IsOpen {gain : Readout order | Reject root ceiling gain length} := by
  let region := fun steps : List Bool =>
    {gain : Readout order | 3 * bill ceiling steps + tolerance length <
      |gain (word root gain steps (actuator order))|}
  have words : IsOpen (⋃ steps : List Bool, ⋃ _ : steps.length ≤ length, region steps) := by
    apply isOpen_iUnion
    intro steps
    apply isOpen_iUnion
    intro _
    exact isOpen_lt continuous_const
      (continuous_id.clm_apply (word_state_continuous _ _ _)).abs
  have low : IsOpen {gain : Readout order | |gain (axis 0)| + tolerance length <
      (root - 1) ^ (order + 1)} := isOpen_lt (by fun_prop) continuous_const
  convert low.union words using 1
  ext gain
  simp [Reject, region]

theorem tolerance_eventually {bound : ℝ} (positive : 0 < bound) :
    ∃ length : ℕ, tolerance length < bound := by
  obtain ⟨length, gt⟩ := exists_nat_gt (1 / bound)
  refine ⟨length, ?_⟩
  rw [tolerance, div_lt_iff₀ (by positivity), mul_comm bound, ← div_lt_iff₀ positive]
  exact gt.trans_le (by push_cast; linarith)

theorem reject_of_no_ticket (hr : 1 < root) (hc : 1 ≤ ceiling)
    (no : ¬ Ticket order root ceiling) (gain : Readout order) :
    ∃ length : ℕ, Reject root ceiling gain length := by
  by_cases zero : gain (axis 0) = 0
  · obtain ⟨length, low⟩ := tolerance_eventually (pow_pos (sub_pos.mpr hr) (order + 1))
    exact ⟨length, Or.inl (by rwa [zero, abs_zero, zero_add])⟩
  have cannot : ¬ ReadBound root ceiling gain 3 :=
    fun bound => no (bound.ticket (zero_lt_one.trans_le hc) zero)
  unfold ReadBound at cannot
  push Not at cannot
  obtain ⟨steps, gt⟩ := cannot
  obtain ⟨length, low⟩ := tolerance_eventually (sub_pos.mpr gt)
  exact ⟨max length steps.length, Or.inr ⟨steps, le_max_right _ _,
    by linarith [tolerance_mono (le_max_left length steps.length)]⟩⟩

theorem exclusion_eventually (hr : 1 < root) (hc : 1 ≤ ceiling)
    (no : ¬ Ticket order root ceiling) :
    ∀ᶠ length in atTop, ∀ gain : Readout order, InBox gain → Reject root ceiling gain length := by
  let region (length : ℕ) := {gain : Readout order | Reject root ceiling gain length}
  have all : closedBall (0 : Readout order) (ampSize (order + 1) : ℝ) ⊆ ⋃ length, region length := by
    intro gain _
    exact mem_iUnion.mpr (reject_of_no_ticket hr hc no gain)
  have increasing : Monotone region := fun _ _ le _ bad => Reject.mono bad le
  obtain ⟨length, covered⟩ := (isCompact_closedBall _ _).elim_directed_cover region
    (reject_open order root ceiling) all increasing.directed_le
  filter_upwards [eventually_ge_atTop length] with later le
  intro gain bounded
  exact increasing le (covered (mem_closedBall_zero_iff.mpr (by linarith [bounded.norm_le])))

end Excitation
