module

public import Excitation.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {order target : ℕ} {root newRoot ceiling damp slack : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)} {newGain : Readout target}

def impulse (root : ℝ) (gain : Readout order) (delay : ℕ) : ℝ :=
  gain ((fixed root gain ^ delay) (actuator order))

def observation (root : ℝ) (gain : Readout order) (delay : ℕ) (point : Chain order) : ℝ :=
  gain ((fixed root gain ^ delay) point)

theorem Accepts.impulse (good : Accepts root ceiling gain measure) (delay : ℕ) :
    |Excitation.impulse root gain delay| ≤ ceiling + 1 := by
  have le : 0 ≤ ceiling + 1 := by
    have bound := good.gain_bound (actuator order)
    exact nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg _) (measure.nonneg _)).trans bound)
      (measure.positive (actuator_ne _))
  have control : measure.size ((fixed root gain ^ delay) (actuator order)) ≤
      measure.size (actuator order) := by
    induction delay with
    | zero => simp
    | succ delay ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (good _).2.trans ih
  exact le_of_mul_le_mul_right ((good.gain_bound _).trans
    (mul_le_mul_of_nonneg_left control le)) (measure.positive (actuator_ne order))

theorem observation_step (root : ℝ) (gain : Readout order) (delay : ℕ) (point : Chain order)
    (damp value : ℝ) :
    observation root gain delay (damp • fixed root gain point + value • actuator order) =
      damp * observation root gain (delay + 1) point + value * impulse root gain delay := by
  simp [observation, impulse, map_add, map_smul, pow_succ, mul_apply_eq_comp]

def Matched (root : ℝ) (gain : Readout order) (measure : Gauge (Chain order))
    (newRoot : ℝ) (newGain : Readout target) (damp slack cost : ℝ)
    (point : Chain order) (other : Chain target) : Prop :=
  measure.size point ≤ cost * measure.size (actuator order) ∧
    ∀ delay, |observation newRoot newGain delay other -
      damp ^ (delay + 1) * observation root gain delay point| ≤ slack * cost

theorem Matched.output {cost : ℝ} {point : Chain order} {other : Chain target}
    (aligned : Matched root gain measure newRoot newGain damp slack cost point other)
    (good : Accepts root ceiling gain measure) (hc : ceiling ∈ Icc (1 : ℝ) 2)
    (hd : damp ∈ Icc (0 : ℝ) 1) (hs : slack ∈ Ioc (0 : ℝ) 1) (positive : 0 ≤ cost) :
    |newGain other| ≤ 4 * cost := by
  have bound : |gain point| ≤ 3 * cost := by
    apply le_of_mul_le_mul_right _ (measure.positive (actuator_ne order))
    rw [mul_assoc]
    exact (good.gain_bound _).trans (mul_le_mul (by linarith [hc.2]) aligned.1
      (measure.nonneg _) (by norm_num))
  have diff := aligned.2 0
  simp only [observation, zero_add, pow_one, pow_zero, one_apply_eq_self] at diff
  have prior : |damp * gain point| ≤ 3 * cost := by
    rw [abs_mul, abs_of_nonneg hd.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd.2).trans bound
  linarith [(abs_sub_abs_le_abs_sub _ _).trans diff, mul_le_of_le_one_left positive hs.2]

theorem matched_all (good : Accepts root ceiling gain measure) (hc : ceiling ∈ Icc (1 : ℝ) 2)
    (hd : damp ∈ Icc (0 : ℝ) 1) (hs : slack ∈ Ioc (0 : ℝ) 1)
    (close : ∀ delay, |impulse newRoot newGain delay - damp ^ (delay + 1) *
      impulse root gain delay| ≤ slack ^ 2 / 4) (steps : List Bool) :
    ∃ point, Matched root gain measure newRoot newGain damp slack
      (bill (ceiling + slack) steps) point (word newRoot newGain steps (actuator target)) := by
  have pos : 0 < ceiling + slack := by linarith [hc.1, hs.1]
  induction steps with
  | nil =>
    rw [bill_nil, word_nil]
    refine ⟨actuator order, (one_mul _).symm.le, fun delay => (close delay).trans ?_⟩
    nlinarith [hs.1, hs.2]
  | cons lost steps ih =>
    obtain ⟨point, aligned⟩ := ih
    let other := word newRoot newGain steps (actuator target)
    let cost := bill (ceiling + slack) steps
    have paid : 0 < cost := bill_pos pos steps
    have move (value : ℝ) (delay : ℕ) :
        |observation newRoot newGain delay (fixed newRoot newGain other + value • actuator target)
          - damp ^ (delay + 1) * observation root gain delay
            (damp • fixed root gain point + value • actuator order)| ≤
          slack * cost + |value| * (slack ^ 2 / 4) := by
      have first := observation_step newRoot newGain delay other 1 value
      rw [one_smul, one_mul] at first
      rw [first, observation_step]
      let residue := observation newRoot newGain (delay + 1) other -
        damp ^ (delay + 1 + 1) * observation root gain (delay + 1) point
      let error := impulse newRoot newGain delay - damp ^ (delay + 1) * impulse root gain delay
      have step : |residue + value * error| ≤ slack * cost + |value| * (slack ^ 2 / 4) := by
        refine (abs_add_le _ _).trans (add_le_add (aligned.2 _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (close delay) (abs_nonneg _)
      refine le_trans (le_of_eq ?_) step
      congr 1
      unfold residue error
      rw [pow_succ damp (delay + 1)]
      ring
    cases lost with
    | false =>
      rw [bill_on, word_on]
      refine ⟨damp • fixed root gain point, ?_, fun delay => ?_⟩
      · rw [measure.scale _ hd.1]
        exact (mul_le_of_le_one_left (measure.nonneg _) hd.2).trans ((good _).2.trans aligned.1)
      · simpa [cost, other] using move 0 delay
    | true =>
      rw [bill_loss, word_loss]
      let value := newGain other
      have small : |value| ≤ 4 * cost := aligned.output good hc hd hs paid.le
      refine ⟨damp • fixed root gain point + value • actuator order, ?_, fun delay => ?_⟩
      · have difference : |value - damp * gain point| ≤ slack * cost := by
          simpa [observation] using aligned.2 0
        rw [show damp • fixed root gain point + value • actuator order =
          damp • free order root point + (value - damp * gain point) • actuator order by
            rw [fixed_apply, smul_sub, sub_smul, mul_smul]; abel]
        refine (measure.subadditive _ _).trans ?_
        rw [measure.scale _ hd.1, measure.scale_abs, add_mul, add_mul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right difference (measure.nonneg _))
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (measure.nonneg _) hd.2).trans
          ((good _).1.trans (mul_le_mul_of_nonneg_left aligned.1 (zero_le_one.trans hc.1)))
      · have step := move value delay
        have restore : fixed newRoot newGain other + value • actuator target =
            free target newRoot other := by rw [fixed_apply, show value = newGain other from rfl,
              sub_add_cancel]
        rw [restore] at step
        apply step.trans
        change slack * cost + |value| * (slack ^ 2 / 4) ≤ slack * ((ceiling + slack) * cost)
        linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ slack ^ 2 / 4 by positivity),
          mul_le_mul_of_nonneg_right hc.1 (mul_pos hs.1 paid).le]

theorem robust_ticket (good : Accepts root ceiling gain measure) (hc : ceiling ∈ Icc (1 : ℝ) 2)
    (hd : damp ∈ Icc (0 : ℝ) 1) (hs : slack ∈ Ioc (0 : ℝ) 1)
    (visible : newGain (axis 0) ≠ 0)
    (close : ∀ delay, |impulse newRoot newGain delay - damp ^ (delay + 1) *
      impulse root gain delay| ≤ slack ^ 2 / 4) : Ticket target newRoot (ceiling + slack) := by
  have pos : 0 < ceiling + slack := by linarith [hc.1, hs.1]
  apply ReadBound.ticket (gain := newGain) (cap := 4) _ pos visible
  intro steps
  obtain ⟨point, aligned⟩ := matched_all good hc hd hs close steps
  exact aligned.output good hc hd hs (bill_pos pos steps).le

end Excitation
