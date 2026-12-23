module

public import Analysis46.CompactTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {s : ℝ} {D : ℕ → ℕ} {k : ∀ i, Gain (D i)} {c : ℕ → ℝ}
  {f : ℂ → ℂ} {z : ℂ} {h : ℝ → ℝ}

theorem Candidate.ne (g : Candidate f) (hz : 0 < z.re) : f z ≠ 0 := by
  obtain ⟨_,_,_,r⟩ := g.raw
  exact r.ne hz

theorem DiskLimit.shift (l : DiskLimit D k f) (hf : Candidate f) (hs : 0 < s)
    (hz : 0 < z.re) :
    Tendsto (fun i => shifted (k i) s z) atTop (𝓝 (f s / f (s+z))) := by
  have ne := hf.ne (show 0 < ((s:ℂ)+z).re from add_pos hs hz)
  refine ((l.point s).div (l.point _) ne).congr' ?_
  filter_upwards [(l.point 1).eventually_ne (hf.ne zero_lt_one)] with i hi
  have q : quotient (k i) 1 ≠ 0 := by
    intro e
    exact hi (by simp [normalized,e])
  rw [Pi.div_apply,normalized,normalized,div_div_div_cancel_right₀ q]
  rfl

theorem raised_pos (hs : Small s) : 0 < raisedPrice s limitPrice :=
  div_pos limit_pos (by linarith [hs.gap (show limitPrice ≤ 2 by linarith [limit_lt_one])])

theorem NearOptimal.shifted (seq : NearOptimal D k c) (l : DiskLimit D k f) (hs : Small s) :
    ∃ h, Shifted f s h ∧ cost h ≤ raisedPrice s limitPrice := by
  obtain ⟨φ,g,h,mono,t,good⟩ := seq.series hs
  have b : ∀ᶠ i in atTop, Kernel (g i) ∧ ∀ x ≥ 0, |g i x| ≤ 3/s := by
    filter_upwards [good] with i hi
    obtain ⟨fr,e⟩ := hi
    rw [e]; exact ⟨fr.valid,fr.bound⟩
  have vh := t.valid b
  refine ⟨h,⟨vh,fun z hz => ?_⟩,cost_le (M := 3/s) (raised_pos hs).le (fun r hr => ?_)⟩
  · have u := (l.shift (seq.candidate l) hs.1 (re_inv_pos hz)).comp mono.tendsto_atTop
    apply tendsto_nhds_unique_of_eventuallyEq
      ((laplace_limit hz b t.point).const_sub 1) u
    filter_upwards [good] with i hi
    obtain ⟨fr,e⟩ := hi
    rw [e]
    exact fr.lap.2 _ hz
  have lim := (((raised_lim hs (seq.lim.comp mono.tendsto_atTop)).mul_const r).rexp).const_mul (3/s)
  refine S_limit (M := 3/s) vh hr (div_pos (by norm_num) hs.1) ?_ t lim
  filter_upwards [good,b] with i hi hb
  refine ⟨hb.1,hb.2,?_⟩
  obtain ⟨fr,e⟩ := hi
  rw [e]
  exact fr.response r hr

theorem NearOptimal.upper (seq : NearOptimal D k c) (l : DiskLimit D k f)
    (hs : Small s) (sh : Shifted f s h) : cost h ≤ raisedPrice s limitPrice := by
  obtain ⟨g,hg,b⟩ := seq.shifted l hs
  rw [← sh.cost_eq,hg.cost_eq]
  exact b

end Pricing
