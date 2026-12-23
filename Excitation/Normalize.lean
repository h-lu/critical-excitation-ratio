module

public import Excitation.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Metric Real
namespace Excitation

variable {order : ℕ} {row : Readout order}

def directions (order : ℕ) : Set (Readout order) :=
  closedBall 0 (order + 1 : ℝ) ∩ {row | ‖row (axis 0)‖ = (2 ^ (order + 1) : ℝ)⁻¹}

theorem compact_directions (order : ℕ) : IsCompact (directions order) := by
  apply (isCompact_closedBall _ _).inter_right
  exact isClosed_eq ((continuous_id.clm_apply continuous_const).norm) continuous_const

theorem direction_visible (member : row ∈ directions order) : row (axis 0) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [show ‖row (axis 0)‖ = _ from member.2]
  positivity

theorem normalize_poles (outside : ∀ root, (characteristic row).IsRoot root → 1 ≤ ‖root‖) :
    ∃ level ∈ Icc (0 : ℝ) 1, level • row ∈ directions order := by
  obtain ⟨lower, upper⟩ := pole_bound outside
  let divisor := (2 ^ (order + 1) : ℝ) * ‖row (axis 0)‖
  have large : 1 ≤ divisor := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at lower
    exact lower.trans_eq (mul_comm _ _)
  have positive := zero_lt_one.trans_le large
  have nonzero : 0 < ‖row (axis 0)‖ := lt_of_lt_of_le (by positivity) lower
  refine ⟨divisor⁻¹, ⟨(inv_pos.mpr positive).le, inv_le_one_of_one_le₀ large⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro point
    have component (idx : Fin (order + 1)) : ‖(divisor⁻¹ • row) (axis idx)‖ ≤ 1 := by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr positive).le,
        inv_mul_le_iff₀ positive, mul_one]
      exact upper idx
    rw [readout_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _idx : Fin (order + 1), ‖point‖ := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (component idx)).trans (norm_le_pi_norm _ _)
      _ = _ := by simp
  · change ‖(divisor⁻¹ • row) (axis 0)‖ = _
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr positive).le]
    unfold divisor
    field_simp

theorem mix_drift (perturb row : Readout order) (level : ℝ) :
    mix (drift perturb) (drift row) level = drift ((1 - level) • perturb + level • row) := by
  ext point : 1
  simp only [mix, sub_apply, drift_apply, smul_apply, add_apply, smul_eq_mul, add_smul,
    mul_smul, sub_smul, one_smul, smul_sub, smul_add]
  abel

theorem continuous_drift (order : ℕ) : Continuous (drift (order := order)) := by
  have cont : Continuous (fun row : Readout order => row.smulRight (actuator order)) :=
    (ContinuousLinearMap.smulRightL ℝ (Chain order) (Chain order)).continuous.clm_apply
      continuous_const
  exact continuous_const.add cont

theorem continuous_evolve (order : ℕ) (time : ℝ) :
    Continuous (fun generator : EndChain order => evolve generator time) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (EndChain order)
  exact NormedSpace.exp_continuous.comp
    (show Continuous (fun generator : EndChain order => time • generator) by fun_prop)

end Excitation
