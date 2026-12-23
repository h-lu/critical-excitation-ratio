module

public import Excitation.Windows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped NNReal
namespace Excitation

variable {dim : ℕ} {plant : Plant dim} {input initial : State dim} {gain : Row dim}
  {signal : ℝ → ℝ} {start stop : ℝ} {path : ℝ → State dim}

def system (plant : Plant dim) (input : State dim) (gain : Row dim) (level : ℝ) : Plant dim :=
  plant - level • gain.smulRight input

theorem system_apply (plant : Plant dim) (input : State dim) (gain : Row dim)
    (level : ℝ) (state : State dim) :
    system plant input gain level state = plant state - (level * gain state) • input := by
  simp [system, mul_smul]

theorem system_norm (plant : Plant dim) (input : State dim) (gain : Row dim)
    {level : ℝ} (allowed : level ∈ Icc (0 : ℝ) 1) :
    ‖system plant input gain level‖ ≤ ‖plant‖ + ‖gain.smulRight input‖ := by
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg allowed.1]
  exact mul_le_of_le_one_left (norm_nonneg _) allowed.2

theorem Signal.integrable_velocity (valid : Signal signal) (hs : 0 ≤ start)
    (ordered : start ≤ stop) (hp : ContinuousOn path (Icc start stop))
    (plant : Plant dim) (input : State dim) (gain : Row dim) :
    IntervalIntegrable (fun time => system plant input gain (signal time) (path time))
      volume start stop := by
  simp only [system_apply]
  rw [← uIcc_of_le ordered] at hp
  exact (plant.continuous.comp_continuousOn hp).intervalIntegrable.sub
    (((valid.integrable hs ordered).mul_continuousOn
      (gain.continuous.comp_continuousOn hp)).smul_continuousOn continuousOn_const)

theorem Trajectory.increment (sol : Trajectory plant input gain signal start stop initial path)
    {left right : ℝ} (hl : start ≤ left) (hlr : left ≤ right) (hr : right ≤ stop) :
    path right - path left = ∫ time in left..right,
      system plant input gain (signal time) (path time) := by
  simpa only [system_apply] using sol.2.2 left right hl hlr hr

theorem Trajectory.restrict (sol : Trajectory plant input gain signal start stop initial path)
    {left right : ℝ} (hl : start ≤ left) (hr : right ≤ stop) :
    Trajectory plant input gain signal left right (path left) path :=
  ⟨sol.1.mono (Icc_subset_Icc hl hr), rfl, fun _ _ hleft hmid hright =>
    sol.2.2 _ _ (hl.trans hleft) hmid (hright.trans hr)⟩

theorem linear_motion {Space : Type} [NormedAddCommGroup Space]
    [NormedSpace ℝ Space] [CompleteSpace Space] {path : ℝ → Space}
    (generator : ℝ → Space →L[ℝ] Space) (ordered : start ≤ stop)
    {cap : ℝ} (nonneg : 0 ≤ cap)
    (bounded : ∀ time ∈ Icc start stop, ‖generator time‖ ≤ cap)
    (cont : ContinuousOn path (Icc start stop))
    (integrable : IntervalIntegrable (fun time => generator time (path time)) volume start stop)
    (increment : ∀ {left right}, start ≤ left → left ≤ right → right ≤ stop →
      path right - path left = ∫ time in left..right, generator time (path time)) :
    AbsolutelyContinuousOnInterval path start stop ∧
      ∀ᵐ time : ℝ, time ∈ Icc start stop → HasDerivAt path (generator time (path time)) time := by
  constructor
  · obtain ⟨radius, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
    have radius_nonneg := (norm_nonneg _).trans (bound start (left_mem_Icc.mpr ordered))
    let size := (cap) * radius
    have sn : 0 ≤ size := by unfold size; positivity
    have segment (left right : ℝ) (hl : left ∈ Icc start stop) (hr : right ∈ Icc start stop)
        (hlr : left ≤ right) : dist (path right) (path left) ≤ size * dist right left := by
      rw [dist_eq_norm, Real.dist_eq, increment hl.1 hlr hr.2]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro time member
      have inside : time ∈ Icc start stop := by
        rw [uIoc_of_le hlr] at member
        exact ⟨hl.1.trans member.1.le, member.2.trans hr.2⟩
      exact ((generator time).le_opNorm _).trans
        (mul_le_mul (bounded time inside) (bound time inside)
          (norm_nonneg _) (by positivity))
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨size, sn⟩)
    rw [uIcc_of_le ordered]
    apply LipschitzOnWith.of_dist_le_mul
    intro left hl right hr
    rcases le_total right left with hle | hle
    · exact segment _ _ hr hl hle
    · rw [dist_comm, dist_comm left right]
      exact segment _ _ hl hr hle
  have derivs := integrable.ae_hasDerivAt_integral
  rw [uIcc_of_le ordered] at derivs
  have not_start : ∀ᵐ time : ℝ, time ≠ start := by simp [ae_iff]
  have not_stop : ∀ᵐ time : ℝ, time ≠ stop := by simp [ae_iff]
  filter_upwards [derivs, not_start, not_stop] with time hd hleft hright
  intro member
  apply ((hd member start (left_mem_Icc.mpr ordered)).const_add (path start)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne member.1 (Ne.symm hleft))
    (lt_of_le_of_ne member.2 hright)] with point inside
  exact (eq_add_of_sub_eq' (increment le_rfl inside.1 inside.2))

theorem Trajectory.ac (sol : Trajectory plant input gain signal start stop initial path)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    AbsolutelyContinuousOnInterval path start stop :=
  (linear_motion (fun time => system plant input gain (signal time))
    ordered (add_nonneg (norm_nonneg plant) (norm_nonneg (gain.smulRight input)))
    (fun time member => system_norm _ _ _ (valid.2 time (hs.trans member.1)))
    sol.1 (valid.integrable_velocity hs ordered sol.1 _ _ _) sol.increment).1

theorem Trajectory.ae_deriv (sol : Trajectory plant input gain signal start stop initial path)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    ∀ᵐ time : ℝ, time ∈ Icc start stop →
      HasDerivAt path (system plant input gain (signal time) (path time)) time :=
  (linear_motion (fun time => system plant input gain (signal time))
    ordered (add_nonneg (norm_nonneg plant) (norm_nonneg (gain.smulRight input)))
    (fun time member => system_norm _ _ _ (valid.2 time (hs.trans member.1)))
    sol.1 (valid.integrable_velocity hs ordered sol.1 _ _ _) sol.increment).2

private theorem weighted_bound {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {size bound : ℝ} (ordered : start ≤ stop) (hb : 0 ≤ bound) (velocity : ℝ → Space)
    (majorizes : ∀ time ∈ Ioc start stop,
      ‖velocity time‖ ≤ size * (exp (2 * size * (time - start)) * bound)) :
    ‖∫ time in start..stop, velocity time‖ ≤ exp (2 * size * (stop - start)) * (bound / 2) := by
  let weight (time : ℝ) := exp (2 * size * (time - start))
  let majorant (time : ℝ) := size * (weight time * bound)
  have hint : IntervalIntegrable majorant volume start stop := by
    unfold majorant weight
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have diff (time : ℝ) : HasDerivAt (fun point => weight point * (bound / 2)) (majorant time) time := by
    convert ((((hasDerivAt_id' time).sub_const start).const_mul (2 * size)).exp.mul_const
      (bound / 2)) using 1
    unfold majorant weight
    ring
  refine (intervalIntegral.norm_integral_le_of_norm_le ordered (.of_forall majorizes) hint).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun time _ => diff time) hint]
  exact sub_le_self _ (mul_nonneg (exp_pos _).le (by positivity))

/-- Picard iteration in an exponentially weighted norm. The coefficient may
depend measurably on time. Only its bound and integrability on curves enter. -/
theorem linear_integral_exists {Space : Type} [NormedAddCommGroup Space]
    [NormedSpace ℝ Space] [CompleteSpace Space] (generator : ℝ → Space →L[ℝ] Space)
    (ordered : start ≤ stop) (initial : Space) {size : ℝ} (nonneg : 0 ≤ size)
    (bounded : ∀ time ∈ Icc start stop, ‖generator time‖ ≤ size)
    (integrates : ∀ path : ℝ → Space, ContinuousOn path (Icc start stop) →
      IntervalIntegrable (fun time => generator time (path time)) volume start stop) :
    ∃ path : ℝ → Space, ContinuousOn path (Icc start stop) ∧ path start = initial ∧
      ∀ left right, start ≤ left → left ≤ right → right ≤ stop →
        path right - path left = ∫ time in left..right, generator time (path time) := by
  let weight (time : ℝ) := exp (2 * size * (time - start))
  have positive (time : ℝ) : 0 < weight time := exp_pos _
  have wc : Continuous weight := by unfold weight; fun_prop
  let Curves := C(Icc start stop, Space)
  let unweight (curve : Curves) (time : ℝ) := weight time • curve (projIcc start stop ordered time)
  let velocity (curve : Curves) (time : ℝ) :=
    generator time (unweight curve time)
  have integrable (curve : Curves) : IntervalIntegrable (velocity curve) volume start stop :=
    integrates _ (wc.smul (curve.continuous.comp continuous_projIcc)).continuousOn
  let improve (curve : Curves) (time : ℝ) := initial + ∫ point in start..time, velocity curve point
  have ic (curve : Curves) : ContinuousOn (improve curve) (Icc start stop) := by
    rw [← uIcc_of_le ordered]
    exact continuousOn_const.add
      (intervalIntegral.continuousOn_primitive_interval' (integrable curve) left_mem_uIcc)
  let iterate (curve : Curves) : Curves := ⟨fun time => (weight time)⁻¹ • improve curve time,
    ((wc.inv₀ fun time => (positive time).ne').comp continuous_subtype_val).smul (ic curve).domRestrict⟩
  have contract : ContractingWith (1 / 2 : ℝ≥0) iterate := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun first second => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro time
    have hint (curve : Curves) : IntervalIntegrable (velocity curve) volume start time :=
      (integrable curve).mono_set (by
        rw [uIcc_of_le ordered, uIcc_of_le time.property.1]
        exact Icc_subset_Icc le_rfl time.property.2)
    change ‖(weight time)⁻¹ • improve first time - (weight time)⁻¹ • improve second time‖ ≤ _
    simp only [improve, ← smul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hint first) (hint second), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (positive time)), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [inv_mul_le_iff₀ (positive time), show 1 / 2 * ‖first - second‖ = ‖first - second‖ / 2 by ring]
    apply weighted_bound time.property.1 (norm_nonneg _)
    intro point member
    have mode := bounded point ⟨member.1.le, member.2.trans time.property.2⟩
    simp only [velocity, unweight, ← map_sub, ← smul_sub]
    apply ((generator point).le_opNorm _).trans
    rw [norm_smul, Real.norm_of_nonneg (positive point).le]
    exact mul_le_mul mode (mul_le_mul_of_nonneg_left
      ((first - second).norm_coe_le_norm _) (positive point).le) (by positivity) (by positivity)
  let curve := contract.fixedPoint iterate
  have fixed : iterate curve = curve := contract.fixedPoint_isFixedPt
  have identity (time : ℝ) (member : time ∈ Icc start stop) :
      unweight curve time = improve curve time := by
    have eq : (weight time)⁻¹ • improve curve time = curve ⟨time, member⟩ :=
      congrArg (fun fn : Curves => fn ⟨time, member⟩) fixed
    unfold unweight
    rw [projIcc_of_mem ordered member, ← eq, smul_inv_smul₀ (positive time).ne']
  refine ⟨unweight curve, (ic curve).congr identity, ?_, ?_⟩
  · rw [identity _ (left_mem_Icc.mpr ordered)]
    simp [improve]
  intro left right hl hm hr
  have subinterval (time : ℝ) (member : time ∈ Icc start stop) :
      IntervalIntegrable (velocity curve) volume start time :=
    (integrable curve).mono_set (by
      rw [uIcc_of_le ordered, uIcc_of_le member.1]
      exact Icc_subset_Icc le_rfl member.2)
  have left_in : left ∈ Icc start stop := ⟨hl, hm.trans hr⟩
  have right_in : right ∈ Icc start stop := ⟨hl.trans hm, hr⟩
  rw [identity right right_in, identity left left_in]
  unfold improve
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    (subinterval _ right_in) (subinterval _ left_in)]

theorem trajectory_exists (plant : Plant dim) (input : State dim) (gain : Row dim)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) (initial : State dim) :
    ∃ path, Trajectory plant input gain signal start stop initial path := by
  simpa only [Trajectory, system_apply] using
    linear_integral_exists (fun time => system plant input gain (signal time))
      ordered initial (add_nonneg (norm_nonneg plant) (norm_nonneg (gain.smulRight input)))
      (fun time member => system_norm _ _ _ (valid.2 time (hs.trans member.1)))
      (fun _ continuous => valid.integrable_velocity hs ordered continuous plant input gain)

end Excitation
