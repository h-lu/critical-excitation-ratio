module

public import Analysis46.ResponseLimit
public import Analysis46.Price
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
open scoped NNReal

variable {m : ℕ} {s t : ℝ} {u : ℝ → ℝ} {k : Gain m} {b : X m}
    {D F : Op m} {path : ℝ → X m}

def impulse (D : Op m) (b : X m) (k : Gain m) (t : ℝ) := k (evolve D t b)

theorem impulse_cont (D : Op m) (b : X m) (k : Gain m) :
    Continuous (impulse D b k) :=
  k.continuous.comp (evolve_smooth D b).continuous

theorem ac_sum {ι : Type} (J : Finset ι) (y : ι → ℝ → ℝ)
    (ac : ∀ i, AbsolutelyContinuousOnInterval (y i) s t) :
    AbsolutelyContinuousOnInterval (fun v => ∑ i ∈ J, y i v) s t := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const (α := ℝ) (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ac i).add ih

theorem impulse_ac (D : Op m) (k : Gain m)
    (ac : AbsolutelyContinuousOnInterval path s t) :
    AbsolutelyContinuousOnInterval (fun v => k (evolve D (t-v) (path v))) s t := by
  let y (i : Fin (m+1)) (v : ℝ) := path v i * impulse D (axis i) k (t-v)
  have each (i) : AbsolutelyContinuousOnInterval (y i) s t := by
    have smooth : ContDiff ℝ 1 (fun v => impulse D (axis i) k (t-v)) :=
      k.contDiff.comp ((evolve_smooth D (axis i)).comp (contDiff_const.sub contDiff_id))
    exact ((coordinate i).lipschitzWith.comp_absolutelyContinuousOnInterval ac).mul
      smooth.contDiffOn.absolutelyContinuousOnInterval
  apply (ac_sum Finset.univ y each).congr
  intro v _
  symm
  change k (evolve D (t-v) (path v)) = _
  rw [expand_chain (path v)]
  simp [y, impulse, map_sum]

theorem mix_rank (eq : F = D + k.smulRight b) (x : X m) (a : ℝ) :
    mix D F a x = D x + (a*k x) • b := by
  rw [eq,mix,sub_add_cancel_left]
  simp [mul_smul]

theorem duhamel (sol : Switched D F u s t path) (hst : s ≤ t)
    (eq : F = D + k.smulRight b) :
    k (path t) = impulse D (path s) k (t-s) +
      ∫ v in s..t, impulse D b k (t-v) * u v * k (path v) := by
  let r (v : ℝ) := k (evolve D (t-v) (path v))
  have ac : AbsolutelyContinuousOnInterval r s t := impulse_ac D k sol.1
  have diff : (∫ v in s..t, deriv r v) =
      ∫ v in s..t, impulse D b k (t-v) * u v * k (path v) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [sol.2] with v hd
    intro hv
    rw [uIoc_of_le hst] at hv
    have first := (evolve_deriv D (t-v)).scomp v ((hasDerivAt_id' v).const_sub t)
    have both := first.clm_apply (hd (Ioc_subset_Icc_self hv))
    have comm : Commute D (evolve D (t-v)) :=
      ((Commute.refl D).smul_right (t-v)).exp_right
    have f := k.hasFDerivAt.comp_hasDerivAt v both
    change deriv r v = _
    rw [show deriv r v = _ from f.deriv, mix_rank eq, comm.eq]
    simp only [neg_smul,one_smul,neg_apply, mul_apply_eq_comp, map_add,
      Function.comp_apply, map_neg, map_smul, smul_eq_mul, impulse]
    ring
  rw [ac.integral_deriv_eq_sub] at diff
  simpa [r,impulse] using sub_eq_iff_eq_add'.mp diff

theorem response_of_switched (sol : Switched D F u s t path)
    (_hst : s ≤ t) (init : path s = b) (eq : F = D + k.smulRight b) :
    Response (impulse D b k) u s t (fun v => k (path v)) := by
  refine ⟨k.continuous.comp_continuousOn (sol.1.continuousOn.mono Icc_subset_uIcc), ?_⟩
  intro x hx
  simpa only [init] using duhamel (sol.restrict le_rfl hx.1 hx.2) hx.1 eq

theorem complement {u} (hu : Signal u) : Signal (fun i => 1 - u i) := by
  refine ⟨aemeasurable_const.sub hu.1, fun i hi => ?_⟩
  obtain ⟨a,b⟩ := hu.2 i hi
  exact ⟨sub_nonneg.mpr b,sub_le_self _ a⟩

theorem switched_flip (sol : Switched F D u s t path) :
    Switched D F (fun v => 1-u v) s t path := by
  refine ⟨sol.1, sol.2.mono fun i hd hi => ?_⟩
  have eq : mix D F (1-u i) = mix F D (u i) := by
    unfold mix
    ext x j
    simp [sub_apply,smul_apply,Pi.smul_apply]
    ring
  rw [eq]
  exact hd hi

end Pricing
