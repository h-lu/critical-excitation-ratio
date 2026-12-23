module

public import Analysis46.RankBound
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric
variable {ι : Type} {p : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}

/-- Convergence also for arguments moving in a fixed bounded region. -/
def Joint (p : Filter ι) (F : ι → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃i : α → ι⦄ ⦃w : α → ℂ⦄ ⦃z : ℂ⦄,
    Tendsto i l p → Tendsto w l (𝓝 z) → Tendsto (fun t => F (i t) (w t)) l (𝓝 (f z))

theorem Joint.point (h : Joint p F f) (z : ℂ) : Tendsto (fun i => F i z) p (𝓝 (f z)) :=
  h tendsto_id tendsto_const_nhds

theorem Joint.loc (h : Joint p F f) (c : Continuous f) : TendstoLocallyUniformly F f p := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
  exact (((c.tendsto z).comp tendsto_snd).prodMk_nhds
    (h tendsto_fst tendsto_snd)).mono_right (nhds_le_uniformity _)

theorem Joint.uniform (h : Joint p F f) (c : Continuous f) {K : Set ℂ} (hk : IsCompact K) :
    TendstoUniformlyOn F f p K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    (h.loc c).tendstoLocallyUniformlyOn

theorem tprod_limit {a : ι → ℕ → ℂ} {b : ℕ → ℂ} {B : ℕ → ℝ} (sum : Summable B)
    (h : ∀ j, Tendsto (fun i => a i j) p (𝓝 (b j)))
    (le : ∀ᶠ i in p, ∀ j, ‖a i j - 1‖ ≤ B j) :
    Tendsto (fun i => ∏' j, a i j) p (𝓝 (∏' j, b j)) := by
  simpa only [add_sub_cancel] using
    tendsto_tprod_one_add_of_dominated_convergence
      (f := fun i j => a i j - 1) (g := fun j => b j - 1) sum
      (fun j => (h j).sub_const 1) le

theorem prod_good {a : ℕ → ℂ} (h : Summable (fun j => ‖a j - 1‖)) :
    Multipliable a := by
  simpa only [add_sub_cancel] using
    multipliable_one_add_of_summable (f := fun j => a j - 1) h

theorem prod_ne {a : ℕ → ℂ} (h : Summable (fun j => ‖a j - 1‖)) (ne : ∀ j, a j ≠ 0) :
    ∏' j, a j ≠ 0 := by
  simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable
    (f := fun j => a j - 1) (by simpa only [add_sub_cancel]) h

def NormalProd (u : ℕ → ℂ → ℂ) : Prop := (∀ j, Differentiable ℂ (u j)) ∧
  ∀ R : ℝ, 0 < R → ∃ B : ℕ → ℝ, Summable B ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ j, ‖u j z - 1‖ ≤ B j

namespace NormalProd

variable {u : ℕ → ℂ → ℂ}

theorem sum (h : NormalProd u) (z : ℂ) : Summable (fun j => ‖u j z - 1‖) := by
  obtain ⟨B,s,b⟩ := h.2 (‖z‖+1) (by positivity)
  exact s.of_nonneg_of_le (fun _ => norm_nonneg _) (b z (by linarith))

theorem continuous (h : NormalProd u) : Continuous (fun z => ∏' j, u j z) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨B,s,b⟩ := h.2 (‖z‖+1) (by positivity)
  refine tprod_limit (a := fun z j => u j z) s (fun j => (h.1 j).continuous.tendsto z) ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖z‖))]
    with w hw using b w hw.le

theorem truncations (h : NormalProd u) :
    Joint atTop (fun (s : Finset ℕ) z => ∏ j ∈ s, u j z) (fun z => ∏' j, u j z) := by
  intro α l i w z hi hw
  obtain ⟨B,s,b⟩ := h.2 (‖z‖+1) (by positivity)
  let a := fun t j => if j ∈ i t then u j (w t) else 1
  have eq (t : α) : ∏' j, a t j = ∏ j ∈ i t, u j (w t) := by
    rw [tprod_eq_prod (s := i t) (by intro j hj; simp [a,hj])]
    exact Finset.prod_congr rfl fun j hj => ite_eq_left hj
  simp_rw [← eq]
  refine tprod_limit s (fun j => (((h.1 j).continuous.tendsto z).comp hw).congr' ?_) ?_
  · filter_upwards [hi.eventually (eventually_ge_atTop ({j} : Finset ℕ))] with t ht
    simp [a,show j ∈ i t from ht (Finset.mem_singleton_self j)]
  filter_upwards [hw.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with t ht
  intro j
  specialize b (w t) ht.le j
  unfold a
  split
  · exact b
  simpa using (norm_nonneg _).trans b

theorem diff (h : NormalProd u) : Differentiable ℂ (fun z => ∏' j, u j z) := by
  apply differentiableOn_univ.mp
  apply (h.truncations.loc h.continuous).tendstoLocallyUniformlyOn.differentiableOn _ isOpen_univ
  exact Eventually.of_forall fun _ =>
    (Differentiable.fun_finsetProd fun j _ => h.1 j).differentiableOn

end NormalProd

end Pricing
