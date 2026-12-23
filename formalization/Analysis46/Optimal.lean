module

public import Analysis46.Variational
public import Analysis46.Disks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped ENNReal
variable {f : ℂ → ℂ} {s : ℝ} {h : ℝ → ℝ}

theorem Profile.lower (g : Profile f) : ENNReal.ofReal starPrice ≤ action f := by
  refine le_liminf_of_le (h := ?_)
  filter_upwards [g.admissible] with s hs
  obtain ⟨k,t⟩ := hs.1
  rw [t.cost_eq]
  exact ENNReal.ofReal_le_ofReal (hs.2 _ t).star_le

theorem optimal_of_tail {D : ℕ → ℕ} {k : ∀ i, Gain (D i)} {c : ℕ → ℝ}
    (dim : Tendsto D atTop atTop) (lim : Tendsto c atTop (𝓝 starPrice))
    (ok : ∀ᶠ i in atTop, Growth (k i) (c i) 0) (l : DiskLimit D k f) : OptimalLimit f := by
  obtain ⟨φ,mono,h,loc⟩ := tail_rows dim ok l
  exact ⟨D ∘ φ,fun i => k (φ i),c ∘ φ,dim.comp mono.tendsto_atTop,
    lim.comp mono.tendsto_atTop,h,loc⟩

theorem exists_optimal : ∃ f, OptimalLimit f := by
  obtain ⟨D,k,c,w,near,l⟩ := exists_candidate
  exact ⟨w,optimal_of_tail near.dim (limit_eq_star ▸ near.lim) near.growth l⟩

theorem OptimalLimit.near (o : OptimalLimit f) :
    ∃ (D : ℕ → ℕ) (k : ∀ i, Gain (D i)) (c : ℕ → ℝ),
      NearOptimal D k c ∧ DiskLimit D k f := by
  obtain ⟨D,k,c,dim,lim,ok,t⟩ := o
  rw [← limit_eq_star] at lim
  exact ⟨D,k,c,⟨dim,lim,Eventually.of_forall fun i => (ok i).2.1⟩,
    (LocalLimit.iff_disks dim).mp t⟩

theorem OptimalLimit.profile (o : OptimalLimit f) : Profile f := by
  obtain ⟨_,_,_,near,l⟩ := o.near
  exact near.profile l

theorem OptimalLimit.shifted (o : OptimalLimit f) (hs : Small s) : ∃ k, Shifted f s k := by
  obtain ⟨_,_,_,near,l⟩ := o.near
  obtain ⟨k,t,_⟩ := near.shifted l hs
  exact ⟨k,t⟩

theorem OptimalLimit.admissible (o : OptimalLimit f) (hs : Small s) (t : Shifted f s h) :
    Admissible (sectionAt f s) h := by
  obtain ⟨⟨_,_,_,v⟩,⟨_,large,ty⟩,_⟩ := o.profile
  exact v.admissible hs (v.type_iff.mp ty) large t (o.shifted ⟨half_pos hs.1,by linarith [hs.1,hs.2]⟩)

theorem OptimalLimit.bounds (o : OptimalLimit f) (hs : Small s) (t : Shifted f s h) :
    starPrice ≤ cost h ∧ cost h ≤ raisedPrice s starPrice := by
  obtain ⟨_,_,_,near,l⟩ := o.near
  exact ⟨(o.admissible hs t).star_le,by rw [← limit_eq_star]; exact near.upper l hs t⟩

theorem OptimalLimit.cost_limit (o : OptimalLimit f) :
    Tendsto (shiftedCost f) rightZero (𝓝 starPrice) := by
  have b : ∀ᶠ s in rightZero, starPrice ≤ shiftedCost f s ∧
      shiftedCost f s ≤ raisedPrice s starPrice := by
    filter_upwards [small_eventually] with s hs
    obtain ⟨k,tk⟩ := o.shifted hs
    rw [tk.cost_eq]
    exact o.bounds hs tk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (raised_at_zero starPrice) (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

theorem OptimalLimit.selector_limit (o : OptimalLimit f) (u : ℝ → ℝ → ℝ)
    (hu : ∀ᶠ s in rightZero, Shifted f s (u s)) :
    Tendsto (fun s => cost (u s)) rightZero (𝓝 starPrice) :=
  o.cost_limit.congr' (hu.mono fun _ h => h.cost_eq)

theorem OptimalLimit.action_eq (o : OptimalLimit f) : action f = ENNReal.ofReal starPrice :=
  (ENNReal.tendsto_ofReal o.cost_limit).liminf_eq

theorem OptimalLimit.minimal (o : OptimalLimit f) : Minimizer f :=
  ⟨o.profile,fun _ g => o.action_eq.trans_le g.lower⟩

theorem least_action : IsLeast (action '' {f | Profile f}) (ENNReal.ofReal starPrice) := by
  obtain ⟨w,o⟩ := exists_optimal
  refine ⟨⟨w,o.profile,o.action_eq⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact Profile.lower hf

theorem Minimizer.action_eq (m : Minimizer f) : action f = ENNReal.ofReal starPrice := by
  obtain ⟨g,o⟩ := exists_optimal
  exact le_antisymm ((m.2 g o.profile).trans_eq o.action_eq) m.1.lower

end Pricing
