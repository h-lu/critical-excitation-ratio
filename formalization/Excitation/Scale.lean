module

public import Excitation.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {plant : Plant (order + 1)} {input : State (order + 1)}
  {gain : Row (order + 1)} {change : State (order + 1) ≃L[ℝ] Chain order}
  {tail row : Readout order} {speed window ratio rate : ℝ} {root : ℂ}

def rescale (positive : 0 < speed) (row : Readout order) : Readout order :=
  (speed ^ (order + 1))⁻¹ • row.comp (dilate order speed positive).symm.toContinuousLinearMap

theorem rescale_apply (positive : 0 < speed) (row : Readout order) (point : Chain order) :
    speed * rescale positive row (dilate order speed positive point) =
      (speed ^ order)⁻¹ * row point := by
  change speed * ((speed ^ (order + 1))⁻¹ * row ((dilate order speed positive).symm
    (dilate order speed positive point))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, pow_succ]
  field_simp

theorem rescale_bound (positive : 0 < speed) (large : 1 ≤ speed) (row : Readout order) :
    ‖rescale positive row‖ * speed ≤ ‖row‖ := by
  rw [mul_comm]
  conv_lhs => lhs; rw [← Real.norm_of_nonneg positive.le]
  rw [← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro point
  obtain ⟨state, rfl⟩ := (dilate order speed positive).surjective point
  rw [smul_apply, smul_eq_mul, rescale_apply, ← smul_eq_mul, ← map_smul]
  exact (row.le_opNorm _).trans (mul_le_mul_of_nonneg_left (dilate_error positive large _)
    (norm_nonneg _))

theorem rescale_axis (positive : 0 < speed) (row : Readout order) (idx : Fin (order + 1)) :
    rescale positive row (axis idx) = (speed ^ (order + 1))⁻¹ * (speed ^ idx.val * row (axis idx)) := by
  have identity : (dilate order speed positive).symm (axis idx) = speed ^ idx.val • axis idx := by
    funext other
    change speed ^ other.val * axis idx other = _
    by_cases same : other = idx
    · subst other; rfl
    · simp [axis, same]
  change (speed ^ (order + 1))⁻¹ * row ((dilate order speed positive).symm _) = _
  rw [identity, map_smul, smul_eq_mul]

theorem rescale_pole (positive : 0 < speed) :
    (characteristic (rescale positive row)).IsRoot root ↔
      (characteristic row).IsRoot ((speed : ℂ) * root) := by
  rw [pole_iff, pole_iff, mul_pow]
  have nonzero : (speed : ℂ) ^ (order + 1) ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast positive.ne')
  rw [← mul_right_inj' nonzero, Finset.mul_sum]
  apply iff_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro idx _
  rw [rescale_axis, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, mul_inv_cancel_left₀ nonzero, mul_pow]
  ring

theorem unscaled_simulation (col : change input = actuator order)
    (transform : ∀ point, change (plant point) = shift order (change point) +
      tail (change point) • actuator order) (gain : Row (order + 1)) :
    Simulates plant input gain change 1 (drift tail)
      (drift (tail - gain.comp change.symm.toContinuousLinearMap)) := by
  intro level point
  simp only [system_apply, map_sub, transform, map_smul, col, one_smul, mix, sub_apply,
    smul_apply, drift_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, sub_smul, mul_smul]
  abel_nf

theorem Simulates.rescale (coordinates : Simulates plant input gain change 1 (drift tail) (drift row))
    (positive : 0 < speed) :
    Simulates plant input gain (change.trans (dilate order speed positive)) speed
      (drift (Excitation.rescale positive tail)) (drift (Excitation.rescale positive row)) := by
  have transform (readout : Readout order) (point : Chain order) :
      dilate order speed positive (drift readout point) =
        speed • drift (Excitation.rescale positive readout) (dilate order speed positive point) := by
    rw [drift_apply, drift_apply, map_add, dilate_shift, map_smul, dilate_actuator,
      smul_add, ← mul_smul, ← mul_smul, rescale_apply, mul_comm (readout point)]
  intro level point
  simp only [ContinuousLinearEquiv.trans_apply, coordinates level point, one_smul, mix, sub_apply, smul_apply,
    map_sub, map_smul, transform, smul_sub, smul_comm level speed]

theorem choose_scale (coordinates : Simulates plant input gain change 1 (drift tail) (drift row))
    (hw : 0 < window) (hr : ratio ≤ 1) (high : 1 ≤ rate)
    (decay : Decay plant input gain window ratio rate) :
    ∃ speed, rate ≤ speed ∧ ∃ perturb closed : Readout order,
      ‖perturb‖ * speed ≤ ‖tail‖ ∧ Slow (drift closed) ∧
      (∀ root, (characteristic closed).IsRoot root → 1 ≤ ‖root‖) ∧
      TestDecay (drift perturb) (drift closed) (speed * window) ratio (rate * window) := by
  obtain ⟨root, pole, least⟩ := minimum_pole row
  have testing := decay.tests coordinates zero_lt_one hw
  rw [one_mul] at testing
  have lower := testing.pole hw hr pole
  have large := high.trans lower
  have positive := zero_lt_one.trans_le large
  refine ⟨‖root‖, lower, rescale positive tail, rescale positive row,
    rescale_bound positive large _, ?_, ?_, decay.tests (coordinates.rescale positive) positive hw⟩
  · apply pole_slow (root := root / (‖root‖ : ℂ))
    · rw [rescale_pole, mul_div_cancel₀ _ (by exact_mod_cast positive.ne')]
      exact pole
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg positive.le, div_self positive.ne']
  · intro other vanishes
    have minimal := least _ ((rescale_pole positive).mp vanishes)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg positive.le] at minimal
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using minimal) positive

end Excitation
