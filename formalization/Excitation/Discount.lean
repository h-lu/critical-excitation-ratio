module

public import Excitation.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {perturb row : Readout order} {off full : EndChain order}
  {ratio price rate tax speed cap window decay budget : ℝ}

def drift (row : Readout order) : EndChain order :=
  shift order + row.smulRight (actuator order)

theorem drift_apply (row : Readout order) (point : Chain order) :
    drift row point = shift order point + row point • actuator order := rfl

theorem Envelope.weighted (bound : Envelope (drift perturb) (drift row) ratio price rate cap)
    (hr : 0 ≤ ratio) (hp : 0 ≤ price) (discount : rate + exp cap * ‖perturb‖ < 0) :
    Weighted order ratio := by
  obtain ⟨measure, unit, value, invariant⟩ := bound.invariant
  let margin := -(rate + exp cap * ‖perturb‖) / 2
  have hm : 0 < margin := by unfold margin; linarith
  refine ⟨perturb - row, measure, price + margin, margin, by linarith, hm,
    fun point support norming => ?_⟩
  obtain ⟨first, last⟩ := invariant.support norming
  have small := measure.norm_le point
  rw [unit, one_mul] at small
  have error : support (-(perturb point • actuator order)) ≤
      exp cap * ‖perturb‖ * measure.size point := by
    refine (norming.2 _).trans ((measure.le_norm _).trans ?_)
    rw [value, norm_neg, norm_smul, show ‖actuator order‖ = 1 by simp [actuator, Pi.norm_single],
      mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((perturb.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left small (norm_nonneg _))) (exp_pos _).le
  have allowance := mul_nonneg (mul_nonneg hm.le hr) (measure.nonneg point)
  have credit := mul_nonneg hm.le (measure.nonneg point)
  rw [drift_apply, map_add] at first last
  rw [map_neg] at error
  rw [sub_apply, sub_smul, map_sub, map_sub]
  unfold margin at *
  constructor <;> linarith

def reserve (ratio : ℝ) := 4 / (1 - ratio)
def overhead (ratio : ℝ) := 7 + reserve ratio + 5 / (1 - ratio)
def loss (ratio tax : ℝ) := 7 * tax + 3 + reserve ratio + 5 / (1 - ratio)

theorem Optimal.cost (optimal : Optimal off full ratio price rate)
    (allowed : ratio ∈ Ico (0 : ℝ) 1) (slow : Slow full) (connections : Connects off full tax)
    (enough : overhead ratio < speed * window)
    (tests : TestDecay off full (speed * window) ratio (decay * window)) :
    rate * (speed * window - overhead ratio) ≤ loss ratio tax - decay * window := by
  have remain := sub_pos.mpr allowed.2
  have reserved : 0 ≤ reserve ratio := by unfold reserve; positivity
  have budgeted : 3 * ratio + 1 ≤ (1 - ratio) * reserve ratio := by
    rw [reserve, mul_div_cancel₀ _ remain.ne']
    linarith [allowed.2]
  let length := speed * window - 3 - reserve ratio
  have positive : 0 < length := by
    unfold length
    unfold overhead at enough
    linarith [show 0 < 5 / (1 - ratio) by positivity]
  have bound := optimal.2.1.sharp connections allowed.2.le optimal.1
  have balanced := optimal.balance bound ⟨allowed.1, allowed.2.le⟩ positive
  have closed := balanced.close slow connections reserved budgeted (decay := decay * window)
    (by rw [show length + 3 + reserve ratio = speed * window by unfold length; ring]; exact tests)
  have priceBound : price ≤ (rate + 1) / (1 - ratio) :=
    (le_div_iff₀ remain).mpr (optimal.2.1.coercive slow)
  rw [div_eq_mul_inv] at priceBound
  unfold length at closed
  unfold overhead loss
  rw [div_eq_mul_inv]
  linarith

theorem test_weighted (allowed : ratio ∈ Ico (0 : ℝ) 1) (slow : Slow (drift row))
    (connections : Connects (drift perturb) (drift row) tax)
    (hw : 0 < window) (positive : 0 < speed) (small : ‖perturb‖ * speed ≤ budget)
    (enough : overhead ratio < speed * window)
    (fast : loss ratio tax + exp (tax + 1 / (1 - ratio)) * budget * window < decay * window)
    (tests : TestDecay (drift perturb) (drift row) (speed * window) ratio (decay * window)) :
    Weighted order ratio := by
  obtain ⟨price, rate, optimal⟩ := optimal_exists allowed.2 slow connections
  have estimate := optimal.cost allowed slow connections enough tests
  have nonneg := (mul_nonneg (norm_nonneg _) positive.le).trans small
  have negative : rate < 0 := by
    by_contra! pos
    linarith [mul_nonneg pos (sub_pos.mpr enough).le,
      show 0 ≤ exp (tax + 1 / (1 - ratio)) * budget * window by positivity]
  have remain := sub_pos.mpr allowed.2
  have ratioBound : price ≤ 1 / (1 - ratio) := (le_div_iff₀ remain).mpr
    (by linarith [optimal.2.1.coercive slow])
  have capBound := exp_le_exp.mpr (show tax + rate + price ≤ tax + 1 / (1 - ratio) by linarith)
  have paid := mul_le_mul_of_nonneg_right (mul_le_mul capBound small
    (mul_nonneg (norm_nonneg _) positive.le) (exp_pos _).le) hw.le
  have reserveBound : 0 ≤ overhead ratio := by unfold overhead reserve; positivity
  apply (optimal.2.1.sharp connections allowed.2.le optimal.1).weighted allowed.1 optimal.1
  apply lt_of_mul_lt_mul_right _ (mul_nonneg positive.le hw.le)
  linarith [mul_nonpos_of_nonpos_of_nonneg negative.le reserveBound]

end Excitation
