module

public import Analysis46.Match
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {h : ℝ → ℝ} {a D t C : ℝ} {z : ℂ}

theorem StrictPair.ranges (g : StrictPair a D L h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in rightZero, Ranges C t h (altered a L t) (reference a L t) := by
  obtain ⟨C,hi,ev⟩ := g.settings
  have cp := zero_lt_one.trans_le hi
  refine ⟨32*C,by positivity,?_⟩
  filter_upwards [ev,g.decays,g.altered_far,g.ref_far,
    right_pow_lt (n := 37) (by decide) (by positivity : 0 < 1/(16*C))] with t s d e u sm
  refine ⟨d.regular,g.ref_regular s.pos,g.ref_value s.pos,
    fun _ hz => s.estimate sm.le hz,fun z hz big => ⟨?_,u z hz big⟩⟩
  exact (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)) (n := 2))).trans (e z hz big)

theorem StrictPair.tubes (g : StrictPair a D L h) :
    Tendsto (fun t => tube (altered a L t) (reference a L t)) rightZero (𝓝 0) := by
  obtain ⟨C,cp,ev⟩ := g.ranges
  exact range_limit g.inverse.1 cp ev

theorem StrictPair.ref_limit (g : StrictPair a D L h) (hz : z ∈ half) :
    Tendsto (fun t => reference a L t z) rightZero (𝓝 (product a L z)⁻¹) := by
  have l : Tendsto (fun t : ℝ => warp (t^100) z) rightZero (𝓝 z) := by
    have lim := Complex.continuous_ofReal.continuousAt.tendsto.comp (right_zero.pow 100)
    have e := tendsto_const_nhds (x := z) |>.div ((lim.mul_const z).const_add (1:ℂ))
      (by simp)
    simpa [Function.comp_def,warp] using! e
  exact (((g.valid.entire a).continuous.continuousAt.tendsto).comp l).inv₀ (g.valid.closed_ne _ hz)

theorem StrictPair.altered_limit (g : StrictPair a D L h) (hz : z ∈ half) :
    Tendsto (fun t => altered a L t z) rightZero (𝓝 (product a L z)⁻¹) := by
  obtain ⟨C,_,ev⟩ := g.ranges
  have top := tendsto_inv_nhdsGT_zero.comp (pow_right (n := 51) (by decide))
  have q := g.ref_limit hz
  have bound : Tendsto (fun t => C*t^190 * ‖z‖^3 * ‖reference a L t z‖) rightZero (𝓝 0) := by
    simpa using ((((right_zero.pow 190).const_mul C).mul_const (‖z‖^3)).mul q.norm)
  have diff : Tendsto (fun t => altered a L t z - reference a L t z) rightZero (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bound
    filter_upwards [ev,top.eventually (eventually_ge_atTop ‖z‖)] with t b lt
    exact b.near z hz lt
  simpa using diff.add q

/-- Error tolerance measured from the intermediate product. The estimate compares actual
kernels, with a constant uniform over the damping parameter. -/
theorem StrictPair.tolerance (g : StrictPair a D L h) {c : ℝ} (hc : cost h < c) :
    ∃ ε > (0:ℝ), ∀ᶠ t in rightZero, ∀ V k, Regular V → Tracks V k →
      tube V (altered a L t) < ε → cost k < c := by
  obtain ⟨M,hM,b⟩ := g.inverse.1.bound
  obtain ⟨ε,he,ctl⟩ := cost_near g.inverse.1 hc M hM.le
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [g.tubes.eventually (gt_mem_nhds (half_pos he)),g.decays,right_pos] with t lt d p
  intro V k hv tr sm
  have ref := g.ref_tracks p
  have e := (tube_triangle hv d.regular (g.ref_regular p)).trans
    (by exact add_le_add sm.le lt.le : tube V (altered a L t) +
      tube (altered a L t) (reference a L t) ≤ ε/2+ε/2)
  rw [add_halves] at e
  apply (cost_lt_iff tr.1).mpr
  exact ctl _ _ ref.1 tr.1 (fun _ ht => (damp_abs (by positivity) _ ht).trans (b _ ht))
    (fun _ hl => S_damp g.inverse.1 (by positivity) hl)
    (fun _ hi => (tr.bound ref hv (g.ref_regular p) hi).trans e)

end Pricing
