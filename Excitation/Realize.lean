module

public import Excitation.Closing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Excitation

variable {dim order : ℕ} {plant : Plant dim} {input : State dim} {gain : Row dim}
  {off full mat : EndChain order} {change : State dim ≃L[ℝ] Chain order}
  {window ratio rate speed duration start stop level : ℝ}
  {control : Control} {signal : ℝ → ℝ}

def Simulates (plant : Plant dim) (input : State dim) (gain : Row dim)
    (change : State dim ≃L[ℝ] Chain order) (speed : ℝ) (off full : EndChain order) : Prop :=
  ∀ level point, change (system plant input gain level point) =
    speed • mix off full level (change point)

def Decay (plant : Plant dim) (input : State dim) (gain : Row dim)
    (window ratio rate : ℝ) : Prop :=
  ∃ prefactor ≥ 0, ∀ signal (pe : PE window ratio signal) start stop
    (hs : 0 ≤ start) (ordered : start ≤ stop),
      ‖transition plant input gain pe.1 hs ordered‖ ≤ prefactor * exp (-rate * (stop - start))

theorem Simulates.constant (coordinates : Simulates plant input gain change speed off full)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (matchLevel : ∀ time ∈ Ioc start stop, signal time = level) (initial : State dim) :
    change (transition plant input gain valid hs ordered initial) =
      evolve (mix off full level) (speed * (stop - start)) (change initial) := by
  let generator := mix off full level
  let clock (time : ℝ) := speed * (time - start)
  let curve (time : ℝ) := change.symm (evolve generator (clock time) (change initial))
  have smooth : ContDiff ℝ 1 curve :=
    change.symm.contDiff.comp ((evolve_smooth generator (change initial)).comp
      (show ContDiff ℝ 1 clock by unfold clock; fun_prop))
  have sol : Trajectory plant input gain signal start stop initial curve := by
    apply (trajectory_iff_ode valid hs ordered).mpr
    refine ⟨smooth.contDiffOn.absolutelyContinuousOnInterval, by simp [curve, clock], ?_⟩
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with time member
    have tick : HasDerivAt clock speed time := by
      simpa [clock] using ((hasDerivAt_id' time).sub_const start).const_mul speed
    have motion := change.symm.hasFDerivAt.comp_hasDerivAt time
      ((evolve_point generator (change initial) (clock time)).scomp time tick)
    rw [matchLevel time member, ← system_apply]
    have velocity : system plant input gain level (curve time) =
        change.symm (speed • generator (evolve generator (clock time) (change initial))) := by
      apply change.injective
      rw [coordinates, ContinuousLinearEquiv.apply_symm_apply]
      simp [generator]
    rw [velocity]
    exact motion
  rw [← sol.endpoint valid hs ordered]
  exact change.apply_symm_apply _

theorem Runs.realize (runs : Runs off full control duration mat)
    (coordinates : Simulates plant input gain change speed off full) (positive : 0 < speed)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (clock : speed * (stop - start) = duration)
    (agrees : ∀ time ∈ Ioc start stop, signal time = control.drive (speed * (time - start)))
    (initial : State dim) :
    change (transition plant input gain valid hs ordered initial) = mat (change initial) := by
  induction runs generalizing start stop initial with
  | empty =>
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp clock).resolve_left positive.ne')
    subst stop
    obtain ⟨path, sol⟩ := trajectory_exists plant input gain valid hs ordered initial
    rw [← sol.endpoint valid hs ordered, sol.2.1]
    rfl
  | atom _ _ =>
    rw [← clock]
    exact coordinates.constant valid hs ordered agrees _
  | @append early late front tail first last left right ihLeft ihRight =>
    let cut := start + early / speed
    have position : speed * (cut - start) = early := by
      unfold cut
      rw [add_sub_cancel_left, mul_div_cancel₀ _ positive.ne']
    have before : start ≤ cut := le_add_of_nonneg_right (div_nonneg left.nonneg positive.le)
    have after : cut ≤ stop := by
      apply le_of_mul_le_mul_left _ positive
      linarith [right.nonneg]
    have remainder : speed * (stop - cut) = late := by linarith
    have frontMatch (time : ℝ) (member : time ∈ Ioc start cut) :
        signal time = front.drive (speed * (time - start)) := by
      rw [agrees time ⟨member.1, member.2.trans after⟩]
      exact ite_eq_left ((mul_le_mul_of_nonneg_left (sub_le_sub_right member.2 start)
        positive.le).trans_eq position)
    have tailMatch (time : ℝ) (member : time ∈ Ioc cut stop) :
        signal time = tail.drive (speed * (time - cut)) := by
      rw [agrees time ⟨before.trans_lt member.1, member.2⟩]
      have later : early < speed * (time - start) := position.symm.trans_lt
        (mul_lt_mul_of_pos_left (sub_lt_sub_right member.1 _) positive)
      simp only [Control.join, ite_eq_right later.not_ge]
      congr 1
      linarith
    rw [transition_comp plant input gain valid hs before after, ContinuousLinearMap.comp_apply,
      ihRight (hs.trans before) after remainder tailMatch, ihLeft hs before position frontMatch]
    rfl

theorem Decay.tests (decay : Decay plant input gain window ratio rate)
    (coordinates : Simulates plant input gain change speed off full) (positive : 0 < speed)
    (hw : 0 < window) : TestDecay off full (speed * window) ratio (rate * window) := by
  obtain ⟨prefactor, hm, decay⟩ := decay
  let forward := change.toContinuousLinearMap
  let backward := change.symm.toContinuousLinearMap
  let constant := ‖forward‖ * prefactor * ‖backward‖
  refine ⟨constant, fun count control mat runs template cycle budget => ?_⟩
  have pe := cycle.pe positive budget
  have ordered : 0 ≤ (count : ℝ) * window := by positivity
  let flow := transition plant input gain pe.1 le_rfl ordered
  have conjugate : mat = forward.comp (flow.comp backward) := by
    ext point : 1
    have result := runs.realize coordinates positive pe.1 le_rfl ordered (by ring)
      (by intro time _; simp) (change.symm point)
    rw [ContinuousLinearEquiv.apply_symm_apply] at result
    exact result.symm
  rw [conjugate]
  have bound : ‖flow‖ ≤ prefactor * exp (-rate * (count * window)) := by
    simpa only [sub_zero] using decay _ pe _ _ le_rfl ordered
  calc
    _ ≤ ‖forward‖ * (‖flow‖ * ‖backward‖) := (forward.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (flow.opNorm_comp_le _) (norm_nonneg _))
    _ ≤ ‖forward‖ * (prefactor * exp (-rate * (count * window)) * ‖backward‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bound (norm_nonneg _)) (norm_nonneg _)
    _ = constant * exp (-(count * (rate * window))) := by
      rw [show -rate * (count * window) = -(count * (rate * window)) by ring]
      unfold constant
      ring
    _ ≤ _ := by
      rw [sub_eq_add_neg, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp constant]) (exp_pos _).le

end Excitation
