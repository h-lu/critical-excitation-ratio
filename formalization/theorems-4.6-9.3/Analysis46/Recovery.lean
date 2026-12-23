module

public import Analysis46.Stretch
public import Analysis46.TrialPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {L : ℕ → Block} {a D c : ℝ} {f : ℂ → ℂ} {h : ℝ → ℝ}

/-- Consequences of approximation at all prices strictly above the given cost. -/
def Recover (f : ℂ → ℂ) (c : ℝ) :=
  starPrice ≤ c ∧ Nearby (observe (fun z => (f z)⁻¹)) c

theorem Decays.recover (g : Decays a D L)
    (tol : ∃ ε > (0:ℝ), ∀ V k, Regular V → Tracks V k →
      tube V (fun z => (product a L z)⁻¹) < ε → cost k < c) :
    Recover (product a L) c := by
  obtain ⟨b,α,t,r,ok,lim,pt⟩ := g.replace
  obtain ⟨ε,he,cl⟩ := tol
  have ev := lim.eventually (gt_mem_nhds he)
  have good (n : ℕ)
      (e : tube (exchange a b L α t (d n) (r n)) (fun z => (product a L z)⁻¹) < ε) :
      starPrice ≤ c ∧ Nearby (observe (exchange a b L α t (d n) (r n))) c := by
    obtain ⟨k,tk⟩ := (ok n).kernel
    have l := cl _ k (ok n).regular tk e
    exact ⟨((ok n).star_le tk).trans l.le,(ok n).nearby tk l⟩
  obtain ⟨n,en⟩ := ev.exists
  exact ⟨(good n en).1,Nearby.closed (observe_limit pt
    (fun j => inv_ne_zero (g.valid.closed_ne _ (probe_pos j).le)))
      (ev.mono fun i e => (good i e).2)⟩

theorem StrictPair.recover (g : StrictPair a D L h) (hc : cost h < c) :
    Recover (product a L) c := by
  obtain ⟨ε,hε,tol⟩ := g.tolerance hc
  have ev : ∀ᶠ t in rightZero, Recover (replacement a L t) c := by
    filter_upwards [g.decays,tol] with t d h using d.recover ⟨ε,hε,h⟩
  have lim := observe_limit (F := altered a L) (V := fun z => (product a L z)⁻¹)
    (fun _ hz => g.altered_limit hz) (fun j => inv_ne_zero (g.valid.closed_ne _ (probe_pos j).le))
  exact ⟨ev.exists.choose_spec.1,Nearby.closed lim (ev.mono fun _ ht => ht.2)⟩

theorem Admissible.recover (g : Admissible f h) (hc : cost h < c) : Recover f c := by
  obtain ⟨D,hd,t⟩ := g.type
  obtain ⟨a,L,ha,v,e⟩ := g.1
  subst f
  have lim : Tendsto (fun R : ℝ => R*cost h) (𝓝[>] 1) (𝓝 (cost h)) := by
    simpa using! ((continuous_id.mul (continuous_const (y := cost h))).continuousWithinAt
      (x := (1:ℝ)) (s := Ioi 1)).tendsto
  have ev : ∀ᶠ R in 𝓝[>] (1:ℝ), Recover (stretch R (product a L)) c := by
    filter_upwards [lim.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with R lt rp
    rw [stretch_prod]
    apply (g.strict v t ha hd rp).recover
    rwa [cost_dilate g.2.1.1 (zero_lt_one.trans rp)]
  have pt (z : ℂ) (hz : z ∈ half) :
      Tendsto (fun R : ℝ => (stretch R (product a L) z)⁻¹)
        (𝓝[>] 1) (𝓝 (product a L z)⁻¹) := by
    have arg : Tendsto (fun R : ℝ => (R:ℂ)*z) (𝓝[>] 1) (𝓝 z) := by
      simpa using! ((Complex.continuous_ofReal.mul (continuous_const (y := z))).continuousWithinAt
        (x := 1) (s := Ioi 1)).tendsto
    exact (((v.entire a).continuous.tendsto _).comp arg).inv₀ (v.closed_ne _ hz)
  exact ⟨ev.exists.choose_spec.1,Nearby.closed (observe_limit pt
    (fun j => inv_ne_zero (v.closed_ne _ (probe_pos j).le))) (ev.mono fun _ hr => hr.2)⟩

theorem Admissible.star_le (g : Admissible f h) : starPrice ≤ cost h :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc => (g.recover hc).1

end Pricing
