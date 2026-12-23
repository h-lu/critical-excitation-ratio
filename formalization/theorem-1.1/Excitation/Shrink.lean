module

public import Excitation.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling factor : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)}

def StrictStep (root ceiling factor : ℝ) (gain : Readout order) (measure : Gauge (Chain order)) :
    Prop :=
  ∀ point, measure.size (free order root point) ≤ ceiling * measure.size point ∧
    measure.size (fixed root gain point) ≤ factor * measure.size point

def Shrunk (root ceiling factor : ℝ) (gain : Readout order) (measure : Gauge (Chain order)) : Prop :=
  Smoothed root ceiling gain measure ∧ StrictStep root ceiling factor gain measure

theorem Accepts.shrink (good : Accepts root ceiling gain measure)
    (pos : 0 < factor) :
    ∃ (other : Readout order) (adjusted : Gauge (Chain order)),
      StrictStep (factor * root) (factor * ceiling) factor other adjusted ∧
      (factor ≤ 1 → Smoothed root ceiling gain measure →
        Smoothed (factor * root) (factor * ceiling) other adjusted) := by
  let change := dilate order factor pos
  let other := factor ^ (order + 1) • gain.comp change.toContinuousLinearMap
  have first (point : Chain order) :
      change (free order (factor * root) point) = factor • free order root (change point) := by
    rw [free_apply, free_apply, map_add, map_smul, smul_add, mul_smul]
    rw [show change (shift order point) = factor • shift order (change point)
      from dilate_shift pos _]
  have second (point : Chain order) :
      change (fixed (factor * root) other point) = factor • fixed root gain (change point) := by
    rw [fixed_apply, map_sub, first, map_smul, fixed_apply, smul_sub,
      show change (actuator order) = _ from dilate_actuator pos, ← mul_smul, ← mul_smul]
    congr 2
    change factor ^ (order + 1) * gain (change point) * (factor ^ order)⁻¹ =
      factor * gain (change point)
    rw [pow_succ]
    field_simp
  have strict : StrictStep (factor * root) (factor * ceiling) factor other (measure.pull change) := by
    intro point
    simp only [Gauge.pull, first, second, measure.scale _ pos.le, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (good _).1 pos.le, mul_le_mul_of_nonneg_left (good _).2 pos.le⟩
  refine ⟨other, measure.pull change, strict, fun le smooth => ⟨fun point => ?_, fun point => ?_⟩⟩
  · exact ⟨(strict _).1, (strict _).2.trans
      (mul_le_of_le_one_left ((measure.pull change).nonneg _) le)⟩
  · simp only [Gauge.pull, map_sub, map_smul, second]
    rw [show (2 : ℝ) • factor • fixed root gain (change point) - change point =
      factor • ((2 : ℝ) • fixed root gain (change point) - change point) -
      (1 - factor) • change point by module]
    refine (measure.sub_le _ _).trans ?_
    rw [measure.scale _ pos.le, measure.scale _ (sub_nonneg.mpr le)]
    linarith [mul_le_mul_of_nonneg_left (smooth.2 (change point)) pos.le]

theorem Smoothed.shrink (good : Smoothed root ceiling gain measure)
    (inside : factor ∈ Ioc (0 : ℝ) 1) :
    ∃ (other : Readout order) (adjusted : Gauge (Chain order)),
      Shrunk (factor * root) (factor * ceiling) factor other adjusted := by
  obtain ⟨other, adjusted, strict, smooth⟩ := good.1.shrink inside.1
  exact ⟨other, adjusted, smooth inside.2 good, strict⟩

theorem StrictStep.pole (good : StrictStep root ceiling factor gain measure) (pos : 0 < factor)
    {pole : ℂ} (hit : (characteristic (-gain)).IsRoot pole) :
    ‖(root : ℂ) + pole‖ ≤ factor := by
  have scaled : ‖((factor⁻¹ : ℝ) : ℂ) * ((root : ℂ) + pole)‖ ≤ 1 := by
    apply phase_contracts (pole := pole) measure
    intro scalar
    rw [mul_assoc, phase_scale, ← phase_action hit, measure.scale _ (inv_nonneg.mpr pos.le)]
    exact (inv_mul_le_iff₀ pos).mpr (good _).2
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
    inv_mul_le_iff₀ pos, mul_one] at scaled

theorem StrictStep.den_ne (good : StrictStep root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) {freq : ℂ} (member : freq ∈ disk) :
    denom root gain freq ≠ 0 := by
  obtain ⟨poles, hit, product, _⟩ := gain_spectrum gain
  rw [denom_product root gain poles product, Finset.prod_ne_zero_iff]
  intro idx _
  apply sub_ne_zero.mpr
  intro eq
  have small := (mul_le_of_le_one_right (norm_nonneg ((root : ℂ) + poles idx))
    (mem_closedBall_zero_iff.mp member)).trans_lt ((good.pole inside.1 (hit idx)).trans_lt inside.2)
  rw [← norm_mul, ← eq, norm_one] at small
  exact lt_irrefl _ small

theorem Shrunk.output_le (good : Shrunk root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) (hc : ceiling ≤ 2) {freq : ℂ} (member : freq ∈ disk) :
    ‖outputAt root gain gain freq‖ ≤ 3 / (1 - factor) := by
  let step := factor⁻¹ • fixed root gain
  have contract (point : Chain order) : measure.size (step point) ≤ measure.size point := by
    rw [show step point = factor⁻¹ • fixed root gain point from rfl,
      measure.scale _ (inv_nonneg.mpr inside.1.le)]
    exact (inv_mul_le_iff₀ inside.1).mpr (good.2 _).2
  have recu (delay : ℕ) :
      1 * ‖outputAt root gain (runners gain step delay) freq‖ ≤
      3 + factor * ‖outputAt root gain (runners gain step (delay + 1)) freq‖ := by
    let row := runners gain step delay
    have scale : outputAt root gain (row.comp (fixed root gain)) freq =
        (factor : ℂ) * outputAt root gain (runners gain step (delay + 1)) freq := by
      rw [runners_succ]
      change _ = (factor : ℂ) * outputAt root gain (row.comp step) freq
      simp only [outputAt, liftRow, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro idx _
      simp only [step, ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_inv]
      have nz : (factor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr inside.1.ne'
      field_simp
    rw [one_mul, outputAt_rec row (good.2.den_ne inside member), scale]
    refine (norm_add_le _ _).trans (add_le_add (good.1.1.runners_last hc contract _) ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg inside.1.le]
    exact mul_le_of_le_one_left (mul_nonneg inside.1.le (norm_nonneg _))
      (mem_closedBall_zero_iff.mp member)
  simpa using tail_bound (good.1.1.orbit_bdd hc contract freq) inside.1.le inside.2 recu 0

end Excitation
