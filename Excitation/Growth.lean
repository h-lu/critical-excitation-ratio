module

public import Excitation.Flow
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology Metric
open scoped NNReal
namespace Excitation

variable {start stop : ℝ} {profile cost : ℝ → ℝ}

theorem ac_comparison (ordered : start ≤ stop)
    (continuous : AbsolutelyContinuousOnInterval profile start stop)
    (integrable : IntervalIntegrable cost volume start stop)
    (growth : ∀ᵐ time : ℝ, time ∈ Icc start stop → deriv profile time ≤ cost time * profile time) :
    profile stop ≤ exp (∫ time in start..stop, cost time) * profile start := by
  let primitive (time : ℝ) := ∫ point in start..time, cost point
  let factor (time : ℝ) := exp (-primitive time)
  have ac : AbsolutelyContinuousOnInterval primitive start stop :=
    integrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have factor_ac : AbsolutelyContinuousOnInterval factor start stop := by
    obtain ⟨radius, bounded⟩ := isCompact_uIcc.exists_bound_of_continuousOn ac.neg.continuousOn
    obtain ⟨_, lip⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
      (by decide) (convex_closedBall (0 : ℝ) radius) (isCompact_closedBall ..)
    exact lip.comp_absolutelyContinuousOnInterval
      (fun time member => mem_closedBall_zero_iff.mpr (bounded time member)) ac.neg
  have product := factor_ac.mul continuous
  have hd := integrable.ae_hasDerivAt_integral
  have hp := continuous.ae_differentiableAt
  rw [uIcc_of_le ordered] at hd hp
  have zero : (deriv (factor * profile)) ≤ᵐ[volume.restrict (Icc start stop)] fun _ => 0 := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hd, hp, growth] with time hd' hp' bound
    intro member
    have hd'' : HasDerivAt primitive (cost time) time := hd' member _ (left_mem_Icc.mpr ordered)
    have df : HasDerivAt factor (factor time * -cost time) time := hd''.neg.exp
    change deriv (factor * profile) time ≤ 0
    rw [(df.mul (hp' member).hasDerivAt).deriv]
    have hfactor : 0 ≤ factor time := (exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left (bound member) hfactor]
  have final := intervalIntegral.integral_mono_ae_restrict ordered product.intervalIntegrable_deriv
    intervalIntegrable_const zero
  rw [product.integral_deriv_eq_sub, intervalIntegral.integral_zero, sub_nonpos] at final
  simpa [factor, primitive, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] using final

section Gauge

variable {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

def Supports (size : Space → ℝ) (point : Space) (row : Space →L[ℝ] ℝ) : Prop :=
  row point = size point ∧ ∀ other, row other ≤ size other

theorem norm_support (point : Space) :
    ∃ row : Space →L[ℝ] ℝ, Supports (fun other => ‖other‖) point row ∧ ‖row‖ ≤ 1 := by
  obtain ⟨row, small, value⟩ := exists_dual_vector'' ℝ point
  refine ⟨row, ⟨by simpa using value, fun other => ?_⟩, small⟩
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using row.le_of_opNorm_le small other)

theorem Supports.deriv_eq {size : Space → ℝ} {path : ℝ → Space} {velocity : Space}
    {row : Space →L[ℝ] ℝ} {time : ℝ} (support : Supports size (path time) row)
    (motion : HasDerivAt path velocity time) (diff : DifferentiableAt ℝ (size ∘ path) time) :
    deriv (size ∘ path) time = row velocity := by
  have minimum : IsLocalMin ((size ∘ path) - (row ∘ path)) time := by
    apply Eventually.of_forall
    intro other
    simp only [Pi.sub_apply, Function.comp_apply, support.1, sub_self]
    exact sub_nonneg.mpr (support.2 _)
  exact sub_eq_zero.mp (minimum.hasDerivAt_eq_zero
    (diff.hasDerivAt.sub (row.hasFDerivAt.comp_hasDerivAt time motion)))

structure Gauge (Space : Type) [NormedAddCommGroup Space] [NormedSpace ℝ Space] where
  size : Space → ℝ
  nonneg : ∀ point, 0 ≤ size point
  symmetric : ∀ point, size (-point) = size point
  upper : ℝ
  inverse : ℝ
  upper_pos : 0 < upper
  inverse_pos : 0 < inverse
  le_norm : ∀ point, size point ≤ upper * ‖point‖
  norm_le : ∀ point, ‖point‖ ≤ inverse * size point
  support : ∀ point, ∃ row, Supports size point row

def euclidean (Space : Type) [NormedAddCommGroup Space] [NormedSpace ℝ Space] : Gauge Space where
  size := fun point => ‖point‖
  nonneg := norm_nonneg
  symmetric := norm_neg
  upper := 1
  inverse := 1
  upper_pos := one_pos
  inverse_pos := one_pos
  le_norm := fun point => by simp
  norm_le := fun point => by simp
  support := fun point => (norm_support point).imp fun _ facts => facts.1

theorem Gauge.lipschitz (measure : Gauge Space) :
    LipschitzWith ⟨measure.upper, measure.upper_pos.le⟩ measure.size := by
  have side (first second : Space) : measure.size first - measure.size second ≤
      measure.upper * dist first second := by
    obtain ⟨row, value, bounded⟩ := measure.support first
    rw [dist_eq_norm, ← value]
    exact (sub_le_sub_left (bounded second) _).trans ((map_sub row first second).symm.trans_le
      ((bounded _).trans (measure.le_norm _)))
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨side _ _, by rw [dist_comm]; exact side _ _⟩

theorem Gauge.bound (measure : Gauge Space) {path velocity : ℝ → Space}
    (ordered : start ≤ stop) (ac : AbsolutelyContinuousOnInterval path start stop)
    (motion : ∀ᵐ time : ℝ, time ∈ Icc start stop → HasDerivAt path (velocity time) time)
    (integrable : IntervalIntegrable cost volume start stop)
    (growth : ∀ time ∈ Icc start stop, ∃ row, Supports measure.size (path time) row ∧
      row (velocity time) ≤ cost time * measure.size (path time)) :
    measure.size (path stop) ≤ exp (∫ time in start..stop, cost time) * measure.size (path start) := by
  have sizes := measure.lipschitz.comp_absolutelyContinuousOnInterval ac
  apply ac_comparison ordered sizes integrable
  have diff := sizes.ae_differentiableAt
  rw [uIcc_of_le ordered] at diff
  filter_upwards [diff, motion] with time hd hm
  intro member
  obtain ⟨row, support, upper⟩ := growth time member
  rw [support.deriv_eq (hm member) (hd member)]
  exact upper

end Gauge

variable {dim : ℕ} {plant : Plant dim} {input initial : State dim} {gain : Row dim}
  {signal : ℝ → ℝ} {path other : ℝ → State dim}

theorem trajectory_unique (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (first : Trajectory plant input gain signal start stop initial path)
    (second : Trajectory plant input gain signal start stop initial other) :
    EqOn path other (Icc start stop) := by
  let size := ‖plant‖ + ‖gain.smulRight input‖
  let velocity (time : ℝ) := system plant input gain (signal time) (path time - other time)
  have diff : ∀ᵐ time : ℝ, time ∈ Icc start stop → HasDerivAt (path - other) (velocity time) time := by
    filter_upwards [first.ae_deriv valid hs ordered, second.ae_deriv valid hs ordered]
      with time hp ho
    intro member
    rw [show velocity time = _ from map_sub (system plant input gain (signal time)) _ _]
    exact (hp member).sub (ho member)
  have ac := (first.ac valid hs ordered).sub (second.ac valid hs ordered)
  intro point member
  have sub : uIcc start point ⊆ uIcc start stop := by
    rw [uIcc_of_le member.1, uIcc_of_le ordered]
    exact Icc_subset_Icc le_rfl member.2
  have result := (euclidean (State dim)).bound (velocity := velocity) member.1 (ac.mono sub)
    (diff.mono fun _ ht hmem => ht (Icc_subset_Icc le_rfl member.2 hmem))
    (intervalIntegrable_const (c := size)) (by
      intro time ht
      obtain ⟨row, support, _⟩ := norm_support (path time - other time)
      exact ⟨row, support, (support.2 _).trans ((system plant input gain (signal time)).le_of_opNorm_le
        (system_norm _ _ _ (valid.2 _ (hs.trans ht.1))) _)⟩)
  simpa [euclidean, first.2.1, second.2.1, sub_eq_zero] using result

theorem Trajectory.lower (sol : Trajectory plant input gain signal start stop initial path)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) {size : ℝ}
    (control : ∀ time ∈ Icc start stop, ‖system plant input gain (signal time)‖ ≤ size) :
    exp (-size * (stop - start)) * ‖initial‖ ≤ ‖path stop‖ := by
  have ac := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (sol.ac valid hs ordered)
  have hd := ac.ae_differentiableAt
  rw [uIcc_of_le ordered] at hd
  have lower := ac_comparison ordered ac.neg (intervalIntegrable_const (c := -size)) (by
    filter_upwards [hd, sol.ae_deriv valid hs ordered] with time diff motion
    intro member
    obtain ⟨row, support, _⟩ := norm_support (path time)
    let velocity := system plant input gain (signal time) (path time)
    have hvel : ‖velocity‖ ≤ size * ‖path time‖ :=
      (system plant input gain (signal time)).le_of_opNorm_le (control time member) _
    have neg : row (-velocity) ≤ ‖-velocity‖ := support.2 (-velocity)
    rw [map_neg, norm_neg] at neg
    rw [(diff member).hasDerivAt.neg.deriv, support.deriv_eq (motion member) (diff member)]
    simp only [Pi.neg_apply, Function.comp_apply, neg_mul_neg]
    exact neg.trans hvel)
  simp only [Pi.neg_apply, Function.comp_apply, sol.2.1, intervalIntegral.integral_const,
    smul_eq_mul, mul_neg, neg_le_neg_iff] at lower
  rw [mul_comm (-size), mul_neg]
  exact lower

end Excitation
