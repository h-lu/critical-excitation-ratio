module

public import Excitation.Pressure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real Metric Filter Topology
namespace Excitation

variable {order : ℕ} {off full mat : EndChain order}
  {ratio price rate cap duration mass : ℝ}

def Invariant (off full : EndChain order) (ratio price rate : ℝ)
    (measure : Gauge (Chain order)) : Prop :=
  ∀ duration mass mat, Walk off full duration mass mat → ∀ point,
    measure.size (mat point) ≤ exp (charge ratio price rate duration mass) * measure.size point

theorem Envelope.invariant (bound : Envelope off full ratio price rate cap) :
    ∃ measure : Gauge (Chain order), measure.inverse = 1 ∧ measure.upper = exp cap ∧
      Invariant off full ratio price rate measure := by
  let family := {op : EndChain order | ∃ duration mass mat, Walk off full duration mass mat ∧
    op = exp (-charge ratio price rate duration mass) • mat}
  have identity : (1 : EndChain order) ∈ family := by
    exact ⟨0, 0, 1, Walk.zero _ _, by simp [charge]⟩
  have enclosed : family ⊆ closedBall 0 (exp cap) := by
    rintro _ ⟨duration, mass, mat, path, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
      exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add, add_comm _ cap]
    exact bound _ _ _ path
  have compact := (isCompact_closedBall _ _).closure_of_subset enclosed
  have achieved (point : Chain order) : ∃ op ∈ closure family,
      IsMaxOn (fun op : EndChain order => ‖op point‖) (closure family) op :=
    compact.exists_isMaxOn ⟨_, subset_closure identity⟩
      ((continuous_id.clm_apply continuous_const).norm.continuousOn)
  choose maximizing member maximum using achieved
  let size (point : Chain order) := ‖maximizing point point‖
  have dominates (point : Chain order) (op : EndChain order) (inside : op ∈ closure family) :
      ‖op point‖ ≤ size point := maximum point inside
  have inverse (point : Chain order) : ‖point‖ ≤ 1 * size point := by
    simpa using dominates point _ (subset_closure identity)
  have upper (point : Chain order) : size point ≤ exp cap * ‖point‖ := by
    have norm_bound := mem_closedBall_zero_iff.mp (closure_minimal enclosed isClosed_closedBall
      (member point))
    exact (maximizing point).le_of_opNorm_le norm_bound _
  have symmetric (point : Chain order) : size (-point) = size point := by
    apply le_antisymm
    · unfold size
      rw [map_neg, norm_neg]
      exact dominates _ _ (member _)
    · simpa [size] using dominates (-point) _ (member point)
  have supporting (point : Chain order) : ∃ row, Supports size point row := by
    obtain ⟨row, support, _⟩ := norm_support (maximizing point point)
    exact ⟨row.comp (maximizing point), support.1,
      fun other => (support.2 _).trans (dominates other _ (member point))⟩
  let measure : Gauge (Chain order) :=
    ⟨size, fun _ => norm_nonneg _, symmetric, exp cap, 1, exp_pos _, one_pos, upper, inverse, supporting⟩
  refine ⟨measure, rfl, rfl, ?_⟩
  intro duration mass mat path point
  let target := {op : EndChain order | ‖op (mat point)‖ ≤
    exp (charge ratio price rate duration mass) * size point}
  have closed : IsClosed target := isClosed_le
    (continuous_id.clm_apply continuous_const).norm continuous_const
  have included : family ⊆ target := by
    rintro _ ⟨late, extra, last, part, rfl⟩
    have composed : exp (-charge ratio price rate (duration + late) (mass + extra)) •
        (last * mat) ∈ family := ⟨_, _, _, path.append part, rfl⟩
    have inequality := dominates point _ (subset_closure composed)
    rw [charge_add, neg_add, exp_add, mul_smul, smul_apply, norm_smul,
      Real.norm_of_nonneg (exp_pos _).le, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at inequality
    exact inequality
  exact closure_minimal included closed (member (mat point))

theorem slope_compare {left right : ℝ → ℝ} {first last : ℝ}
    (dl : HasDerivAt left first 0) (dr : HasDerivAt right last 0)
    (zero : left 0 = right 0) (bound : ∀ time ≥ 0, left time ≤ right time) : first ≤ last := by
  apply le_of_tendsto_of_tendsto dl.tendsto_slope_zero_right dr.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with time ht
  simp only [zero_add, zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_refl _) _ |>.trans
    (sub_le_sub_right (bound time (le_of_lt ht)) _)) (inv_nonneg.mpr (le_of_lt ht))

theorem infinitesimal_bound {generator : EndChain order} {measure : Gauge (Chain order)}
    {slope : ℝ} (growth : ∀ time ≥ 0, ∀ point,
      measure.size (evolve generator time point) ≤ exp (slope * time) * measure.size point)
    {point : Chain order} {row : Readout order} (support : Supports measure.size point row) :
    row (generator point) ≤ slope * measure.size point := by
  have dt := row.hasFDerivAt.comp_hasDerivAt 0 (evolve_point generator point 0)
  have dc := (((hasDerivAt_id' (0 : ℝ)).const_mul slope).exp.mul_const (measure.size point))
  have compare := slope_compare dt dc (by simp [support.1])
    (fun time ht => (support.2 _).trans (growth time ht point))
  simpa using compare

theorem Invariant.support {measure : Gauge (Chain order)}
    (invariant : Invariant off full ratio price rate measure)
    {point : Chain order} {row : Readout order} (norming : Supports measure.size point row) :
    row (off point) ≤ (price * ratio + rate) * measure.size point ∧
    row (full point) ≤ (price * ratio + rate - price) * measure.size point := by
  constructor
  · refine infinitesimal_bound (fun time ht other => ?_) norming
    rw [show (price * ratio + rate) * time = charge ratio price rate time 0 by unfold charge; ring]
    exact invariant _ _ _ (Walk.idle _ _ ht) other
  · refine infinitesimal_bound (fun time ht other => ?_) norming
    rw [show (price * ratio + rate - price) * time = charge ratio price rate time time by unfold charge; ring]
    exact invariant _ _ _ (Walk.active _ _ ht) other

end Excitation
