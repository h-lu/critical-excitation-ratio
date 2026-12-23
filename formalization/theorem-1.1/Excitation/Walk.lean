module

public import Excitation.Threshold
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Excitation

variable {order : ℕ}

def evolve (generator : EndChain order) (duration : ℝ) : EndChain order :=
  NormedSpace.exp (duration • generator)

@[simp] theorem evolve_zero (generator : EndChain order) : evolve generator 0 = 1 := by
  simp [evolve]

theorem evolve_add (generator : EndChain order) (early late : ℝ) :
    evolve generator (early + late) = evolve generator late * evolve generator early := by
  rw [add_comm]
  unfold evolve
  rw [add_smul]
  let := NormedAlgebra.restrictScalars ℚ ℝ (EndChain order)
  exact NormedSpace.exp_add_of_commute (((Commute.refl generator).smul_left late).smul_right early)

theorem evolve_deriv (generator : EndChain order) (time : ℝ) :
    HasDerivAt (evolve generator) (generator * evolve generator time) time :=
  hasDerivAt_exp_smul_const' generator time

theorem evolve_point (generator : EndChain order) (state : Chain order) (time : ℝ) :
    HasDerivAt (fun duration => evolve generator duration state)
      (generator (evolve generator time state)) time := by
  simpa using (evolve_deriv generator time).clm_apply (hasDerivAt_const time state)

theorem evolve_smooth (generator : EndChain order) (state : Chain order) :
    ContDiff ℝ 1 (fun time => evolve generator time state) := by
  have diff : Differentiable ℝ (fun time => evolve generator time state) :=
    fun time => (evolve_point generator state time).differentiableAt
  refine contDiff_one_iff_deriv.mpr ⟨diff, ?_⟩
  rw [show deriv (fun time => evolve generator time state) = _ from
    funext (fun time => (evolve_point generator state time).deriv)]
  exact generator.continuous.comp diff.continuous

theorem evolve_bound (generator : EndChain order) {duration : ℝ} (nonneg : 0 ≤ duration) :
    ‖evolve generator duration‖ ≤ exp (‖generator‖ * duration) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro state
  have estimate := (euclidean (Chain order)).bound
    (path := fun time => evolve generator time state)
    (velocity := fun time => generator (evolve generator time state)) nonneg
    (evolve_smooth generator state).contDiffOn.absolutelyContinuousOnInterval
    (.of_forall fun time _ => evolve_point _ _ _)
    (intervalIntegrable_const (c := ‖generator‖)) (by
      intro time _
      obtain ⟨row, support, _⟩ := norm_support (evolve generator time state)
      exact ⟨row, support, (support.2 _).trans (generator.le_opNorm _)⟩)
  simpa [euclidean, mul_comm duration] using estimate

def mix (off full : EndChain order) (level : ℝ) : EndChain order :=
  off - level • (off - full)

@[simp] theorem mix_zero (off full : EndChain order) : mix off full 0 = off := by
  ext point : 1
  simp [mix]

@[simp] theorem mix_one (off full : EndChain order) : mix off full 1 = full := by
  ext point : 1
  simp [mix]

inductive Walk (off full : EndChain order) : ℝ → ℝ → EndChain order → Prop where
  | atom {duration level : ℝ} (nonneg : 0 ≤ duration) (allowed : level ∈ Icc (0 : ℝ) 1) :
    Walk off full duration (level * duration) (evolve (mix off full level) duration)
  | append {early late firstMass lastMass : ℝ} {first last : EndChain order}
      (prefixPath : Walk off full early firstMass first)
      (suffixPath : Walk off full late lastMass last) :
    Walk off full (early + late) (firstMass + lastMass) (last * first)

variable {off full mat : EndChain order} {duration mass : ℝ}

theorem Walk.idle (off full : EndChain order) (nonneg : 0 ≤ duration) :
    Walk off full duration 0 (evolve off duration) := by
  simpa using Walk.atom (off := off) (full := full) nonneg (left_mem_Icc.mpr zero_le_one)

theorem Walk.active (off full : EndChain order) (nonneg : 0 ≤ duration) :
    Walk off full duration duration (evolve full duration) := by
  simpa using Walk.atom (off := off) (full := full) nonneg (right_mem_Icc.mpr zero_le_one)

theorem Walk.zero (off full : EndChain order) : Walk off full 0 0 1 := by
  simpa using Walk.idle off full (le_refl 0)

theorem Walk.range (path : Walk off full duration mass mat) : 0 ≤ mass ∧ mass ≤ duration := by
  induction path with
  | atom nonneg allowed =>
    exact ⟨mul_nonneg allowed.1 nonneg, mul_le_of_le_one_left nonneg allowed.2⟩
  | append _ _ left right => exact ⟨add_nonneg left.1 right.1, add_le_add left.2 right.2⟩

theorem Walk.nonneg (path : Walk off full duration mass mat) : 0 ≤ duration :=
  path.range.1.trans path.range.2

theorem Walk.bound (path : Walk off full duration mass mat) :
    ‖mat‖ ≤ exp ((‖off‖ + ‖off - full‖) * duration) := by
  induction path with
  | @atom duration level nonneg allowed =>
    refine (evolve_bound _ nonneg).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ nonneg))
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg allowed.1]
    exact mul_le_of_le_one_left (norm_nonneg _) allowed.2
  | append _ _ early late =>
    rw [mul_add, exp_add, mul_comm (exp _)]
    exact (norm_mul_le _ _).trans (mul_le_mul late early (norm_nonneg _) (exp_pos _).le)

theorem Walk.split (path : Walk off full duration mass mat) (cut : ℝ)
    (hc : 0 ≤ cut) (fits : cut ≤ duration) :
    ∃ firstMass lastMass first last, Walk off full cut firstMass first ∧
      Walk off full (duration - cut) lastMass last ∧ mass = firstMass + lastMass ∧ mat = last * first := by
  induction path generalizing cut with
  | @atom duration level nonneg allowed =>
    refine ⟨_, _, _, _, .atom hc allowed, .atom (sub_nonneg.mpr fits) allowed, by ring, ?_⟩
    rw [← evolve_add, add_sub_cancel]
  | @append early late firstMass lastMass first last left right ihLeft ihRight =>
    rcases le_total cut early with before | after
    · obtain ⟨small, rest, beginMap, restMap, smallPath, restPath, rfl, rfl⟩ := ihLeft cut hc before
      refine ⟨_, _, _, _, smallPath, ?_, by rw [add_assoc], by rw [mul_assoc]⟩
      rw [show early + late - cut = early - cut + late by ring]
      exact restPath.append right
    · obtain ⟨small, rest, beginMap, restMap, smallPath, restPath, rfl, rfl⟩ :=
        ihRight (cut - early) (sub_nonneg.mpr after) (by linarith)
      have front := left.append smallPath
      rw [add_sub_cancel] at front
      refine ⟨_, _, _, _, front, ?_, by rw [add_assoc], by rw [mul_assoc]⟩
      rw [show early + late - cut = late - (cut - early) by ring]
      exact restPath

end Excitation
