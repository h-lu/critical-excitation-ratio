module

public import Excitation.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ} {plant : Plant (order + 1)} {input : State (order + 1)}
  {window ratio speed : ℝ}

theorem scaled_tail (measure : Gauge (Chain order)) (tail : Readout order)
    (positive : 0 < speed) (large : 1 ≤ speed) (point : Chain order) :
    measure.size (tail ((speed ^ order)⁻¹ • point) • actuator order) ≤
      measure.upper * ‖tail‖ * measure.inverse * measure.size (dilate order speed positive point) := by
  refine (measure.le_norm _).trans ?_
  have unit : ‖actuator order‖ = 1 := by simp [actuator, Pi.norm_single]
  rw [norm_smul, unit, mul_one, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((tail.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((dilate_error positive large point).trans (measure.norm_le _))
      (norm_nonneg _))) measure.upper_pos.le

def scaledGain (change : State (order + 1) ≃L[ℝ] Chain order) (gain : Readout order)
    (positive : 0 < speed) : Row (order + 1) :=
  speed ^ (order + 1) • gain.comp (change.trans (dilate order speed positive)).toContinuousLinearMap

theorem Weighted.fast (paid : Weighted order ratio) (controlled : Controllable plant input)
    (hw : 0 < window) (hr : 0 ≤ ratio) : ArbitrarilyFast plant input window ratio := by
  obtain ⟨gain, measure, price, margin, hp, hm, growth⟩ := paid
  obtain ⟨change, tail, col, transform⟩ := controlled.companion
  intro rate
  let error := measure.upper * ‖tail‖ * measure.inverse
  let speed := max 1 ((rate + error) / margin)
  have large : 1 ≤ speed := le_max_left _ _
  have positive := zero_lt_one.trans_le large
  have pays : rate + error ≤ speed * margin := (div_le_iff₀ hm).mp (le_max_right _ _)
  let scaled := change.trans (dilate order speed positive)
  let feedback := scaledGain change gain positive
  apply Certificate.attainable (gain := feedback) (measure := measure.pull scaled)
    (price := speed * price) _ hw hr (mul_pos positive hp).le
  intro point
  let perturb := tail ((speed ^ order)⁻¹ • change point) • actuator order
  have open_loop : scaled (plant point) = speed • shift order (scaled point) + perturb := by
    change dilate order speed positive (change (plant point)) = _
    rw [transform, map_add, dilate_shift, map_smul, dilate_actuator]
    unfold perturb
    rw [map_smul, smul_eq_mul, mul_comm ((speed ^ order)⁻¹), mul_smul]
    rfl
  have cancel : scaled (feedback point • input) = speed • (gain (scaled point) • actuator order) := by
    rw [map_smul]
    have action : scaled input = (speed ^ order)⁻¹ • actuator order := by
      change dilate order speed positive (change input) = _
      rw [col, dilate_actuator]
    rw [action]
    change (speed ^ (order + 1) * gain (scaled point)) • _ = _
    rw [← mul_smul, ← mul_smul, pow_succ]
    congr 1
    field_simp
  have closed_loop : scaled (system plant input feedback 1 point) =
      speed • (shift order (scaled point) - gain (scaled point) • actuator order) + perturb := by
    rw [system_apply, one_mul, map_sub, open_loop, cancel, smul_sub]
    abel
  obtain ⟨row, support⟩ := measure.support (scaled point)
  obtain ⟨first, last⟩ := growth _ _ support
  have disturbance : row perturb ≤ error * measure.size (scaled point) :=
    (support.2 perturb).trans (scaled_tail measure tail positive large (change point))
  have budget := mul_le_mul_of_nonneg_right pays (measure.nonneg (scaled point))
  refine ⟨row.comp scaled.toContinuousLinearMap, support.pull, ?_, ?_⟩
  · change row (scaled (plant point)) ≤ _ * measure.size (scaled point)
    rw [open_loop, map_add, map_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left first positive.le]
  · change row (scaled (system plant input feedback 1 point)) ≤ _ * measure.size (scaled point)
    rw [closed_loop, map_add, map_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left last positive.le]

end Excitation
