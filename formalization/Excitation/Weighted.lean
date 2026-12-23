module

public import Excitation.Companion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

section Transfer

variable {Source Target : Type} [NormedAddCommGroup Source] [NormedSpace ℝ Source]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def Gauge.pull (measure : Gauge Target) (change : Source ≃L[ℝ] Target) : Gauge Source where
  size point := measure.size (change point)
  nonneg point := measure.nonneg _
  symmetric point := by rw [map_neg, measure.symmetric]
  upper := measure.upper * (‖change.toContinuousLinearMap‖ + 1)
  inverse := (‖change.symm.toContinuousLinearMap‖ + 1) * measure.inverse
  upper_pos := mul_pos measure.upper_pos (by positivity)
  inverse_pos := mul_pos (by positivity) measure.inverse_pos
  le_norm point := by
    rw [mul_assoc]
    exact (measure.le_norm _).trans (mul_le_mul_of_nonneg_left
      (change.toContinuousLinearMap.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) _)
      measure.upper_pos.le)
  norm_le point := by
    rw [mul_assoc]
    calc
      ‖point‖ = ‖change.symm (change point)‖ := by simp
      _ ≤ (‖change.symm.toContinuousLinearMap‖ + 1) * ‖change point‖ :=
        change.symm.toContinuousLinearMap.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) _
      _ ≤ _ := mul_le_mul_of_nonneg_left (measure.norm_le _) (by positivity)
  support point := by
    obtain ⟨row, support⟩ := measure.support (change point)
    exact ⟨row.comp change.toContinuousLinearMap, support.1, fun other => support.2 (change other)⟩

theorem Gauge.subadditive (measure : Gauge Source) (first second : Source) :
    measure.size (first + second) ≤ measure.size first + measure.size second := by
  obtain ⟨row, value, bounded⟩ := measure.support (first + second)
  rw [← value, map_add]
  exact add_le_add (bounded _) (bounded _)

theorem Gauge.scale (measure : Gauge Source) (point : Source) {scalar : ℝ} (pos : 0 ≤ scalar) :
    measure.size (scalar • point) = scalar * measure.size point := by
  obtain ⟨row, value, bounded⟩ := measure.support point
  obtain ⟨other, exact_value, below⟩ := measure.support (scalar • point)
  apply le_antisymm
  · rw [← exact_value, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (below _) pos
  · rw [← value, ← smul_eq_mul, ← map_smul]
    exact bounded _

theorem Gauge.positive (measure : Gauge Source) {point : Source} (nonzero : point ≠ 0) :
    0 < measure.size point := by
  have pos := (norm_pos_iff.mpr nonzero).trans_le (measure.norm_le point)
  exact pos_of_mul_pos_right pos measure.inverse_pos.le

theorem Supports.pull {measure : Gauge Target} {change : Source ≃L[ℝ] Target}
    {point : Source} {row : Target →L[ℝ] ℝ} (support : Supports measure.size (change point) row) :
    Supports (measure.pull change).size point (row.comp change.toContinuousLinearMap) :=
  ⟨support.1, fun other => support.2 (change other)⟩

end Transfer

variable {order : ℕ} {ratio larger : ℝ}

def Weighted (order : ℕ) (ratio : ℝ) : Prop :=
  ∃ (gain : Readout order) (measure : Gauge (Chain order)) (price margin : ℝ),
    0 < price ∧ 0 < margin ∧
    ∀ point row, Supports measure.size point row →
      row (shift order point) ≤ (price * ratio - margin) * measure.size point ∧
      row (shift order point - gain point • actuator order) ≤
        (price * ratio - margin - price) * measure.size point

theorem Weighted.mono (paid : Weighted order ratio) (le : ratio ≤ larger) : Weighted order larger := by
  obtain ⟨gain, measure, price, margin, hp, hm, growth⟩ := paid
  refine ⟨gain, measure, price, margin, hp, hm, fun point row support => ?_⟩
  obtain ⟨first, last⟩ := growth point row support
  have inc := mul_le_mul_of_nonneg_left le hp.le
  exact ⟨first.trans (mul_le_mul_of_nonneg_right (by linarith) (measure.nonneg _)),
    last.trans (mul_le_mul_of_nonneg_right (by linarith) (measure.nonneg _))⟩

theorem Weighted.below (paid : Weighted order ratio) : ∃ lower < ratio, Weighted order lower := by
  obtain ⟨gain, measure, price, margin, hp, hm, growth⟩ := paid
  refine ⟨ratio - margin / 2 / price, sub_lt_self _ (by positivity), gain, measure, price,
    margin / 2, hp, by positivity, ?_⟩
  rw [show price * (ratio - margin / 2 / price) - margin / 2 = price * ratio - margin by
    field_simp; ring]
  exact growth

def dilate (order : ℕ) (speed : ℝ) (positive : 0 < speed) : Chain order ≃L[ℝ] Chain order :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun point idx => (speed ^ idx.val)⁻¹ * point idx
    invFun := fun point idx => speed ^ idx.val * point idx
    left_inv := fun point => by funext idx; exact mul_inv_cancel_left₀ (pow_ne_zero idx.val positive.ne') _
    right_inv := fun point => by funext idx; exact inv_mul_cancel_left₀ (pow_ne_zero idx.val positive.ne') _
    map_add' := fun first second => by funext idx; exact mul_add _ _ _
    map_smul' := fun scalar point => by funext idx; exact mul_left_comm _ _ _ }

theorem dilate_apply {speed : ℝ} (positive : 0 < speed) (point : Chain order)
    (idx : Fin (order + 1)) :
    dilate order speed positive point idx = (speed ^ idx.val)⁻¹ * point idx := rfl

theorem dilate_actuator {speed : ℝ} (positive : 0 < speed) :
    dilate order speed positive (actuator order) = (speed ^ order)⁻¹ • actuator order := by
  funext idx
  cases idx using Fin.lastCases <;> simp [dilate_apply]

theorem dilate_shift {speed : ℝ} (positive : 0 < speed) (point : Chain order) :
    dilate order speed positive (shift order point) = speed • shift order (dilate order speed positive point) := by
  funext idx
  cases idx using Fin.lastCases with
  | last => simp [dilate_apply]
  | cast idx =>
    simp only [dilate_apply, Fin.val_castSucc, shift_early, Pi.smul_apply, smul_eq_mul, Fin.val_succ,
      pow_succ]
    field_simp

theorem dilate_error {speed : ℝ} (positive : 0 < speed) (large : 1 ≤ speed)
    (point : Chain order) : ‖(speed ^ order)⁻¹ • point‖ ≤ ‖dilate order speed positive point‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro idx
  refine le_trans ?_ (norm_le_pi_norm (dilate order speed positive point) idx)
  rw [Pi.smul_apply, dilate_apply, smul_eq_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (speed ^ order)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ (speed ^ idx.val)⁻¹)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity : 0 < speed ^ idx.val)
    (pow_le_pow_right₀ large (show idx.val ≤ order by omega))) (norm_nonneg _)

end Excitation
