module

public import Excitation.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling cap : ℝ} {gain : Readout order}

theorem annihilate_orbit (row : Readout order) (point : Chain order)
    (zero : ∀ steps, row (word root gain steps point) = 0) (power : ℕ) :
    row ((shift order ^ power) point) = 0 := by
  induction power generalizing point with
  | zero => simpa using zero []
  | succ power ih =>
    rw [pow_succ, mul_apply_eq_comp]
    apply ih
    intro steps
    have first := zero (steps ++ [true])
    rw [word_append, mul_apply_eq_comp, word_loss, word_nil, free_apply, map_add, map_smul,
      map_add, map_smul, zero steps, smul_zero, add_zero] at first
    exact first

theorem separates_words (root : ℝ) (visible : gain (axis 0) ≠ 0)
    (mat : EndChain order) (nonzero : mat ≠ 0) :
    ∃ left right, gain (word root gain left (mat (word root gain right (actuator order)))) ≠ 0 := by
  by_contra! zero
  have annihilated (steps : List Bool) : mat (word root gain steps (actuator order)) = 0 := by
    by_contra occurs
    obtain ⟨degree, hit⟩ := shift_detects visible occurs
    exact hit (annihilate_orbit gain _ (fun left => zero left steps) degree)
  have on_axis (idx : Fin (order + 1)) : mat (axis idx) = 0 := by
    funext other
    rw [← shift_basis idx]
    exact annihilate_orbit ((coordinate other).comp mat) _
      (root := root) (gain := gain) (fun steps => by simp [annihilated]) _
  apply nonzero
  ext point : 1
  change mat point = 0
  rw [expand_chain point, map_sum]
  exact Finset.sum_eq_zero fun idx _ => by rw [map_smul, on_axis, smul_zero]

theorem ReadBound.products (bound : ReadBound root ceiling gain cap) (pos : 0 < ceiling)
    (visible : gain (axis 0) ≠ 0) : WordBound root ceiling gain := by
  let region (amount : ℕ) : Set (EndChain order) :=
    ⋃ left : List Bool, ⋃ right : List Bool,
      {mat | cap * (bill ceiling left * bill ceiling right) <
        (amount : ℝ) * |gain (word root gain left (mat (word root gain right (actuator order))))|}
  have opened (amount) : IsOpen (region amount) := by
    apply isOpen_iUnion
    intro left
    apply isOpen_iUnion
    intro right
    apply isOpen_lt continuous_const
    fun_prop
  have covers : sphere (0 : EndChain order) 1 ⊆ ⋃ amount, region amount := by
    intro mat unit
    have nz : mat ≠ 0 := by intro eq; simp [eq] at unit
    obtain ⟨left, right, occurs⟩ := separates_words root visible mat nz
    obtain ⟨amount, large⟩ := exists_nat_gt (cap * (bill ceiling left * bill ceiling right) /
      |gain (word root gain left (mat (word root gain right (actuator order))))|)
    exact mem_iUnion.mpr ⟨amount, mem_iUnion.mpr ⟨left, mem_iUnion.mpr
      ⟨right, (div_lt_iff₀ (abs_pos.mpr occurs)).mp large⟩⟩⟩
  have increase : Monotone region := by
    intro small large le mat member
    obtain ⟨left, member⟩ := mem_iUnion.mp member
    obtain ⟨right, member⟩ := mem_iUnion.mp member
    refine mem_iUnion.mpr ⟨left, mem_iUnion.mpr ⟨right, ?_⟩⟩
    simp only [mem_ofPred_eq] at member ⊢
    exact member.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (abs_nonneg _))
  obtain ⟨amount, enough⟩ := (isCompact_sphere (0 : EndChain order) 1).elim_directed_cover
    region opened covers increase.directed_le
  refine ⟨amount, fun steps => ?_⟩
  let mat := word root gain steps
  by_cases nz : mat = 0
  · change ‖mat‖ ≤ _
    rw [nz, norm_zero]
    exact mul_nonneg (by positivity) (bill_pos pos _).le
  have positive := norm_pos_iff.mpr nz
  have member := enough (show ‖mat‖⁻¹ • mat ∈ sphere (0 : EndChain order) 1 by
    simp [norm_smul, positive.ne'])
  obtain ⟨left, member⟩ := mem_iUnion.mp member
  obtain ⟨right, member⟩ := mem_iUnion.mp member
  have detect : cap * (bill ceiling left * bill ceiling right) <
      (amount : ℝ) * |gain (word root gain left ((‖mat‖⁻¹ • mat)
        (word root gain right (actuator order))))| := member
  have estimate := bound (left ++ (steps ++ right))
  rw [word_append, word_append, mul_apply_eq_comp, mul_apply_eq_comp, bill_append, bill_append] at estimate
  rw [smul_apply, map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr positive),
    mul_left_comm (amount : ℝ), lt_inv_mul_iff₀ positive] at detect
  have charge := detect.trans_le (mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg _))
  have cap_pos : 0 < cap := by
    by_contra! bad
    have zero (steps : List Bool) : gain (word root gain steps (actuator order)) = 0 :=
      abs_nonpos_iff.mp ((bound steps).trans (mul_nonpos_of_nonpos_of_nonneg bad (bill_pos pos _).le))
    exact visible ((congrArg gain (shift_basis (0 : Fin (order + 1)))).symm.trans
      (annihilate_orbit gain _ zero _))
  apply le_of_mul_le_mul_right _ (mul_pos cap_pos (mul_pos (bill_pos pos left) (bill_pos pos right)))
  exact charge.le.trans_eq (by ring)

theorem ReadBound.ticket (bound : ReadBound root ceiling gain cap) (pos : 0 < ceiling)
    (visible : gain (axis 0) ≠ 0) : Ticket order root ceiling :=
  ⟨gain, (bound.products pos visible).accepts pos⟩

end Excitation
