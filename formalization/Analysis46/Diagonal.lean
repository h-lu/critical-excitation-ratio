module

public import Analysis46.Classes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric
variable {D : ℕ → ℕ} {k : ∀ i, Gain (D i)} {c : ℕ → ℝ} {f g : ℂ → ℂ}

theorem schedule {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ m in atTop, P i m) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ m in atTop, P (j m) m := by
  classical
  choose N hn using fun i => eventually_atTop.mp (h i)
  let j (m : ℕ) := Nat.findGreatest (fun i => N i ≤ m) m
  refine ⟨j,tendsto_atTop.mpr fun i => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with m le b
    exact Nat.le_findGreatest le b
  filter_upwards [eventually_ge_atTop (N 0)] with m hm
  exact hn _ m (Nat.findGreatest_spec (P := fun i => N i ≤ m) (Nat.zero_le m) hm)

theorem approximate_rows {v : ℕ → ℂ} {C : ℝ} (h : ∀ c, C < c → Nearby v c) :
    ∃ (k : ∀ m, Gain m) (c : ℕ → ℝ), Tendsto c atTop (𝓝 C) ∧
      (∀ᶠ m in atTop, ∃ δ > 0, Growth (k m) (c m) δ) ∧
      Tendsto (fun m => readings (normalized (k m))) atTop (𝓝 v) := by
  obtain ⟨U,anti,mem⟩ := (𝓝 v).exists_antitone_seq
  have ev (j : ℕ) := h (C+d j) (lt_add_of_pos_right _ (d_pos j)) (U j) (mem.mpr ⟨j,Subset.rfl⟩)
  obtain ⟨j,lim,ok⟩ := schedule ev
  obtain ⟨k,b⟩ := choose_late ok
  refine ⟨k,fun m => C+d (j m),?_,b.mono fun _ hi => hi.1,?_⟩
  · simpa [Function.comp_def] using (d_zero.comp lim).const_add C
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨n,hn⟩ := mem.mp hV
  filter_upwards [b,lim.eventually (eventually_ge_atTop n)] with m hi le
  exact hn (anti le hi.2)

theorem probe_limit : Tendsto probe atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · simpa only [add_zero] using! d_zeroC.const_add 1
  exact fun eq => Complex.ofReal_ne_zero.mpr (d_pos n).ne' (add_eq_left.mp eq)

theorem readings_inj (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (q : readings f = readings g) : f = g := by
  apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ)
    (z₀ := (1:ℂ))
  exact probe_limit.frequently (Eventually.of_forall fun n => congrFun q n).frequently

theorem NearOptimal.upgrade (seq : NearOptimal D k c) (hf : Differentiable ℂ f)
    (pt : Tendsto (fun i => readings (normalized (k i))) atTop (𝓝 (readings f))) :
    DiskLimit D k f := by
  intro R hr
  refine ⟨dimension_large seq.dim R,fun V hV => ?_⟩
  by_contra bad
  obtain ⟨φ,mono,e⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨ψ,g,mono',cand,l⟩ := (seq.subseq mono).precompact
  obtain ⟨p,a,L,r⟩ := cand.raw
  have t : Tendsto (fun i => readings (normalized (k (φ (ψ i))))) atTop (𝓝 (readings g)) :=
    tendsto_pi_nhds.mpr fun n => l.point _
  have eq := readings_inj hf r.entire (tendsto_nhds_unique
    (pt.comp ((mono.comp mono').tendsto_atTop)) t)
  subst g
  obtain ⟨i,hi⟩ := ((l R hr).2 V hV).exists
  exact e (ψ i) hi

end Pricing
