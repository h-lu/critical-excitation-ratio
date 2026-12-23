module

public import Analysis46.Invert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {a b c : ℝ} {E : Finset ℕ} {L : List Block} {h : ℝ → ℝ}

theorem Data.realize (d : Data a b E L) :
    ∃ F h, IsTrial a b E L F ∧ Inverse F h ∧ FromFormula F h ∧
      Integrable (boundary F) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ g, FromFormula F g ↔ Inverse F g) ∧
      ∀ G g, IsTrial a b E L G → Inverse G g → G = F ∧ EqOn g h (Ici 0) := by
  obtain ⟨F,t⟩ := d.extension
  obtain ⟨h,tr⟩ := d.kernel
  have inv := (t.inverse_iff d).mpr (d.tracks.mp tr)
  obtain ⟨value,int,decay⟩ := t.inversion d inv
  refine ⟨F,h,t,inv,value,int,decay,fun _ => t.formula_iff d,fun G g u v => ?_⟩
  have eq := u.unique t d
  exact ⟨eq,Inverse.unique (eq ▸ v) inv⟩

theorem trial_lower : limitPrice ∈ lowerBounds trials := by
  rintro _ ⟨a,b,E,L,F,h,good,ent,value,l,hl,rfl⟩
  have inv := (ent.formula_iff good.data).mp value
  have pos : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  exact (good.data.lower (good.data.tracks.mpr ((ent.inverse_iff good.data).mp inv))).trans (cost_le_quote inv.1 pos)


theorem trials_nonempty : trials.Nonempty := by
  have ok : Data 2 0 ∅ [] := by constructor <;> norm_num
  obtain ⟨_,_,_,_,rat⟩ := ok.approx
  obtain ⟨F,h,t,_,value,_⟩ := (rat 0).data.realize
  exact ⟨_,_,_,_,_,F,h,rat 0,t,value,1,le_rfl,rfl⟩

theorem star_glb : IsGLB trials starPrice := isGLB_csInf trials_nonempty ⟨_,trial_lower⟩

theorem limit_le_star : limitPrice ≤ starPrice := star_glb.2 trial_lower

theorem star_pos : 0 < starPrice := limit_pos.trans_le limit_le_star

theorem Data.star_le (d : Data a b E L) (tr : Tracks (source a b E L) h) :
    starPrice ≤ cost h := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨u,v,F,ctrl,rat⟩ := d.approx
  obtain ⟨ε,he,near⟩ := tr.cost_near d.regular hc
  obtain ⟨i,hi⟩ := ((ctrl.tubes d.regular).eventually (gt_mem_nhds he)).exists
  obtain ⟨g,tg⟩ := (rat i).data.kernel
  obtain ⟨n,hn,low⟩ := near _ _ (rat i).data.regular tg hi
  obtain ⟨G,ent⟩ := (rat i).data.extension
  have inv := (ent.inverse_iff (rat i).data).mpr ((rat i).data.tracks.mp tg)
  exact (star_glb.1 (show quoteAt g n ∈ trials from
    ⟨_,_,_,_,G,g,rat i,ent,(ent.formula_iff (rat i).data).mpr inv,n,hn,rfl⟩)).trans low.le

end Pricing
