module

public import Excitation.Extremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {off full mat : EndChain order} {measure : Gauge (Chain order)}
  {ratio price rate cap duration mass horizon competitor epsilon : ℝ}

theorem Walk.deviation (path : Walk off full duration mass mat) (allowed : ratio ∈ Icc (0 : ℝ) 1) :
    |mass - ratio * duration| ≤ duration := by
  obtain ⟨lower, upper⟩ := path.range
  rw [abs_le]
  constructor <;> linarith [mul_nonneg allowed.1 path.nonneg,
    mul_le_of_le_one_left path.nonneg allowed.2]

theorem bounded_of_block (invariant : Invariant off full ratio price rate measure)
    (unit : measure.inverse = 1) (upper : measure.upper = exp cap)
    (allowed : ratio ∈ Icc (0 : ℝ) 1) (positive : 0 < horizon) (tolerance : 0 < epsilon)
    (block : ∀ mass mat, Walk off full horizon mass mat → ∀ point,
      measure.size (mat point) ≤ exp (charge ratio competitor rate horizon mass - epsilon) *
        measure.size point) :
    BoundedGrowth off full ratio competitor (rate - epsilon / horizon) := by
  let slope := rate - epsilon / horizon
  let overhead := |competitor - price| * horizon + epsilon
  have estimate (count : ℕ) {duration mass : ℝ} {mat : EndChain order}
      (path : Walk off full duration mass mat) (fits : duration ≤ count * horizon)
      (point : Chain order) : measure.size (mat point) ≤
        exp (overhead + charge ratio competitor slope duration mass) * measure.size point := by
    induction count generalizing duration mass mat point with
    | zero =>
      have ht : duration = 0 := le_antisymm (by simpa using fits) path.nonneg
      have hm := le_antisymm (path.range.2.trans_eq ht) path.range.1
      refine (invariant _ _ _ path point).trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr ?_) (measure.nonneg _))
      simp only [charge, ht, hm, mul_zero, sub_zero, add_zero]
      unfold overhead
      positivity
    | succ count ih =>
      rcases le_total duration horizon with short | long
      · refine (invariant _ _ _ path point).trans (mul_le_mul_of_nonneg_right
          (exp_le_exp.mpr ?_) (measure.nonneg _))
        have adjusted := (le_abs_self ((competitor - price) * (mass - ratio * duration))).trans
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
            ((path.deviation allowed).trans short) (abs_nonneg _)))
        have scaled := mul_le_mul_of_nonneg_left short (div_nonneg tolerance.le positive.le)
        rw [div_mul_cancel₀ _ positive.ne'] at scaled
        unfold overhead charge slope
        linarith
      obtain ⟨firstMass, lastMass, first, last, left, right, rfl, rfl⟩ :=
        path.split horizon positive.le long
      rw [Nat.cast_succ] at fits
      have rest := ih right (by linarith) (first point)
      rw [mul_apply_eq_comp]
      refine rest.trans ((mul_le_mul_of_nonneg_left (block _ _ left point) (exp_pos _).le).trans ?_)
      rw [← mul_assoc, ← exp_add]
      have charge_eq : overhead + charge ratio competitor slope (duration - horizon) lastMass +
          (charge ratio competitor rate horizon firstMass - epsilon) =
          overhead + charge ratio competitor slope duration (firstMass + lastMass) := by
        unfold charge slope
        field_simp
        ring
      rw [charge_eq]
  refine ⟨overhead + cap, fun duration mass mat path => ?_⟩
  obtain ⟨count, fits⟩ := exists_nat_gt (duration / horizon)
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro point
  have lower := measure.norm_le (mat point)
  rw [unit, one_mul] at lower
  have high := measure.le_norm point
  rw [upper] at high
  refine (lower.trans (estimate count path ((div_lt_iff₀ positive).mp fits).le point)).trans
    ((mul_le_mul_of_nonneg_left high (exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← exp_add, add_right_comm overhead _ cap]

theorem Optimal.near (optimal : Optimal off full ratio price rate)
    (invariant : Invariant off full ratio price rate measure)
    (unit : measure.inverse = 1) (upper : measure.upper = exp cap)
    (allowed : ratio ∈ Icc (0 : ℝ) 1) (positive : 0 < horizon)
    (nonneg : 0 ≤ competitor) (tolerance : 0 < epsilon) :
    ∃ mass mat, Walk off full horizon mass mat ∧
      charge ratio competitor rate horizon mass - epsilon < charge ratio price rate horizon mass ∧
      exp (charge ratio competitor rate horizon mass - epsilon - cap) ≤ ‖mat‖ := by
  have improve : ¬ ∀ mass mat, Walk off full horizon mass mat → ∀ point,
      measure.size (mat point) ≤ exp (charge ratio competitor rate horizon mass - epsilon) *
        measure.size point := by
    intro block
    have wrong := optimal.2.2 competitor nonneg _
      (bounded_of_block invariant unit upper allowed positive tolerance block)
    exact (sub_lt_self _ (div_pos tolerance positive)).not_ge wrong
  push Not at improve
  obtain ⟨mass, mat, path, point, strict⟩ := improve
  refine ⟨mass, mat, path, ?_, ?_⟩
  · by_contra! wrong
    exact strict.not_ge ((invariant _ _ _ path point).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr wrong) (measure.nonneg _)))
  · have upper_point := measure.le_norm (mat point)
    rw [upper] at upper_point
    have lower_point := measure.norm_le point
    rw [unit, one_mul] at lower_point
    have comparison := (mul_le_mul_of_nonneg_left lower_point (exp_pos _).le).trans_lt
      (strict.trans_le (upper_point.trans (mul_le_mul_of_nonneg_left (mat.le_opNorm _) (exp_pos _).le)))
    rw [← mul_assoc] at comparison
    rw [exp_sub, div_le_iff₀ (exp_pos _), mul_comm ‖mat‖]
    exact le_of_mul_le_mul_right comparison.le (lt_of_le_of_ne (norm_nonneg _) (by
      intro zero; rw [← zero, mul_zero, mul_zero] at comparison; exact lt_irrefl _ comparison))

def Large (off full : EndChain order) (ratio price rate penalty duration mass : ℝ)
    (mat : EndChain order) : Prop :=
  Walk off full duration mass mat ∧ exp (charge ratio price rate duration mass - penalty) ≤ ‖mat‖

private theorem adjust_price (path : Walk off full duration mass mat)
    (allowed : ratio ∈ Icc (0 : ℝ) 1) (close : |competitor - price| * (duration + 1) ≤ 1)
    (tolerance : epsilon = |competitor - price|)
    (large : exp (charge ratio competitor rate duration mass - epsilon - cap) ≤ ‖mat‖) :
    Large off full ratio price rate (cap + 1) duration mass mat := by
  refine ⟨path, (exp_le_exp.mpr ?_).trans large⟩
  have adjusted := (le_abs_self ((competitor - price) * (mass - ratio * duration))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (path.deviation allowed) (abs_nonneg _)))
  unfold charge
  linarith

theorem Optimal.opposed (optimal : Optimal off full ratio price rate)
    (invariant : Invariant off full ratio price rate measure)
    (unit : measure.inverse = 1) (upper : measure.upper = exp cap)
    (allowed : ratio ∈ Icc (0 : ℝ) 1) (positive : 0 < horizon) :
    ∃ firstMass first, Large off full ratio price rate (cap + 1) horizon firstMass first ∧
      -1 ≤ firstMass - ratio * horizon ∧
      (price * (firstMass - ratio * horizon) ≤ 1 ∨
        ∃ lastMass last, Large off full ratio price rate (cap + 1) horizon lastMass last ∧
          lastMass - ratio * horizon ≤ 1) := by
  let step := (horizon + 1)⁻¹
  have hs : 0 < step := by unfold step; positivity
  have identity : step * (horizon + 1) = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨firstMass, first, valid, comparison, large⟩ := optimal.near invariant unit upper allowed
    positive (add_nonneg optimal.1 hs.le) hs
  have change : |price + step - price| = step := by rw [add_sub_cancel_left, abs_of_pos hs]
  refine ⟨firstMass, first, adjust_price valid allowed (by rw [change, identity]) change.symm large,
    ?_, ?_⟩
  · unfold charge at comparison
    apply le_of_mul_le_mul_left _ hs
    linarith
  rcases le_total price step with small | big
  · left
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg allowed.1 positive.le)).trans
      valid.range.2) optimal.1).trans ((mul_le_mul_of_nonneg_right small positive.le).trans
        (by linarith))
  right
  obtain ⟨lastMass, last, valid', comparison', large'⟩ := optimal.near invariant unit upper allowed
    positive (sub_nonneg.mpr big) hs
  have change' : |price - step - price| = step := by
    rw [show price - step - price = -step by ring, abs_neg, abs_of_pos hs]
  refine ⟨lastMass, last, adjust_price valid' allowed (by rw [change', identity]) change'.symm large', ?_⟩
  unfold charge at comparison'
  apply le_of_mul_le_mul_left _ hs
  linarith

end Excitation
