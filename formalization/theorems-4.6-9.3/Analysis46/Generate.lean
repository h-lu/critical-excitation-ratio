module

public import Analysis46.Place
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {a b c : ℝ} {E : Finset ℕ} {L : List Block} {h : ℝ → ℝ}

theorem choose_late {ι : Type} {p : Filter ι} {Y : ι → Type} [∀ i, Nonempty (Y i)]
    {P : ∀ i, Y i → Prop} (ev : ∀ᶠ i in p, ∃ y, P i y) :
    ∃ y : ∀ i, Y i, ∀ᶠ i in p, P i (y i) := by
  classical
  have e (i : ι) : ∃ y, (∃ y, P i y) → P i y := by
    by_cases h : ∃ y, P i y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun b => (h b).elim⟩
  choose y hy using e
  exact ⟨y,ev.mono fun i hi => hy i hi⟩

theorem re_ne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by intro e; simp [e] at hz

def Generated (a b : ℝ) (E : Finset ℕ) (L : List Block) (m : ℕ) (k : Gain m) : Prop :=
  Hurwitz (d m) k ∧ (∀ z ∈ half, z ≠ 0 → (quotient k z)⁻¹ = finiteSource a b E L m z) ∧
    Tracks (finiteSource a b E L m) (finiteKernel (d m) k)

theorem Data.generate (h : Data a b E L) :
    ∃ k : ∀ m, Gain m, ∀ᶠ m in atTop, Generated a b E L m (k m) := by
  apply choose_late
  filter_upwards [h.rows] with m hm
  obtain ⟨k,hk,eq⟩ := hm
  refine ⟨k,hk,eq,hk.inverse.1,fun z hz => ?_⟩
  rw [← eq _ (re_inv_pos hz).le (inv_ne_zero (re_ne hz)),quotient_eq]
  exact hk.inverse.2 z hz

theorem Data.uniform (dta : Data a b E L) :
    ∃ (k : ∀ m, Gain m) (g : ℝ → ℝ), Tracks (source a b E L) g ∧
      (∀ᶠ m in atTop, Generated a b E L m (k m)) ∧
      TendstoUniformlyOn (fun m => finiteKernel (d m) (k m)) g atTop (Ici 0) := by
  obtain ⟨k,ge⟩ := dta.generate
  have ctrl := dta.finite_control
  obtain ⟨g,tr,lim⟩ := tracks_limit (k := fun m => finiteKernel (d m) (k m))
    dta.regular (ctrl.regular.and (ge.mono fun _ hi => hi.2.2))
    (ctrl.tubes dta.regular) ctrl.point
  exact ⟨k,g,tr,ge,lim⟩

theorem Data.kernel (d : Data a b E L) : ∃ g, Tracks (source a b E L) g := by
  obtain ⟨_,g,t,_⟩ := d.uniform
  exact ⟨g,t⟩

theorem RationalData.inverse (d : RationalData a b E L) :
    ∃ h, Inverse (trial a b E L) h := by
  obtain ⟨h,tr⟩ := d.data.kernel
  exact ⟨h,d.data.tracks.mp tr⟩

theorem Data.strict (hd : Data a b E L) (tr : Tracks (source a b E L) h) (hi : cost h < c) :
    ∃ k : ∀ m, Gain m, ∀ᶠ m in atTop, Generated a b E L m (k m) ∧ ∃ δ > 0, Growth (k m) c δ := by
  obtain ⟨k,gen⟩ := hd.generate
  obtain ⟨ε,he,near⟩ := tr.cost_near hd.regular hi
  have ctrl := hd.finite_control
  refine ⟨k,?_⟩
  filter_upwards [gen,ctrl.regular,(ctrl.tubes hd.regular).eventually (gt_mem_nhds he)]
    with m hm reg sm
  exact ⟨hm,hm.1.strict ((cost_lt_iff hm.2.2.1).mpr (near _ _ reg hm.2.2 sm))⟩

theorem Data.lower (hd : Data a b E L) (tr : Tracks (source a b E L) h) :
    limitPrice ≤ cost h := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨k,hk⟩ := hd.strict tr hc
  apply le_of_tendsto price_limit
  filter_upwards [hk] with m hm
  obtain ⟨δ,pos,g⟩ := hm.2
  exact (g.weak pos.le).price_le

end Pricing
