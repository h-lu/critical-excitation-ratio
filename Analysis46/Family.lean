module

public import Analysis46.TubeLimit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {G : ℕ → ℂ → ℂ} {k : ℕ → ℝ → ℝ} {U V : ℂ → ℂ} {h g : ℝ → ℝ}

/-- Compactness of the transform estimate in the supremum norm. -/
theorem tracks_limit (hu : Regular U)
    (ok : ∀ᶠ i in atTop, Regular (G i) ∧ Tracks (G i) (k i))
    (le : Tendsto (fun i => tube (G i) U) atTop (𝓝 0))
    (pt : ∀ z ∈ half, Tendsto (fun i => G i z) atTop (𝓝 (U z))) :
    ∃ h, Tracks U h ∧ TendstoUniformlyOn k h atTop (Ici 0) := by
  have unif (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ t ≥ 0, dist (k i t) (k j t) < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ok.and (le.eventually (gt_mem_nhds (half_pos he))))
    refine ⟨N, fun i hi j hj t ht => ?_⟩
    obtain ⟨⟨ri,ti⟩,ei⟩ := hN i hi
    obtain ⟨⟨rj,tj⟩,ej⟩ := hN j hj
    rw [Real.dist_eq]
    refine ((ti.bound tj ri rj ht).trans (tube_triangle ri hu rj)).trans_lt ?_
    rw [tube_symm U]
    linarith
  have localLim (t : ℝ) : ∃ x, 0 ≤ t → Tendsto (fun i => k i t) atTop (𝓝 x) := by
    by_cases ht : 0 ≤ t
    · have c : CauchySeq (fun i => k i t) := by
        apply Metric.cauchySeq_iff.mpr
        intro ε he
        obtain ⟨N,hN⟩ := unif ε he
        exact ⟨N,fun i hi j hj => hN i hi j hj t ht⟩
      obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun b => (ht b).elim⟩
  choose h lim using localLim
  have conv : TendstoUniformlyOn k h atTop (Ici 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := unif (ε/2) (half_pos he)
    filter_upwards [eventually_ge_atTop N] with j hj
    intro t ht
    refine lt_of_le_of_lt (le_of_tendsto ((lim t ht).dist tendsto_const_nhds) ?_)
      (half_lt_self he)
    filter_upwards [eventually_ge_atTop N] with i hi using (hN i hi j hj t ht).le
  have hc := conv.continuousOn (ok.mono fun _ hi => hi.2.1.1).frequently
  have close := Metric.tendstoUniformlyOn_iff.mp conv 1 zero_lt_one
  obtain ⟨i,hi,near⟩ := (ok.and close).exists
  obtain ⟨M,hm⟩ := hi.2.1.2
  have b (t : ℝ) (ht : 0 ≤ t) : |h t| ≤ M+1 := by
    have d := near t ht
    rw [Real.dist_eq] at d
    have le := abs_add_le (k i t) (h t - k i t)
    rw [add_sub_cancel] at le
    exact le.trans (add_le_add (hm t ht) d.le)
  refine ⟨h,⟨⟨hc,M+1,b⟩,fun z hz => ?_⟩,conv⟩
  have bounds : ∀ᶠ j in atTop, Kernel (k j) ∧ ∀ t ≥ 0, |k j t| ≤ M+1+1 := by
    filter_upwards [ok,close] with j hj near'
    refine ⟨hj.2.1,fun t ht => ?_⟩
    have d := near' t ht
    rw [Real.dist_eq] at d
    have abs := abs_sub (h t) (h t - k j t)
    rw [sub_sub_cancel] at abs
    exact abs.trans (add_le_add (b t ht) d.le)
  exact tendsto_nhds_unique_of_eventuallyEq
    ((laplace_limit hz bounds lim).const_sub 1)
    (pt _ (in_half_inv (show 0 ≤ z.re from hz.le))) (ok.mono fun i hi => hi.2.2 z hz)

theorem Tracks.unique (tr : Tracks U h) (tr' : Tracks U g) : EqOn h g (Ici 0) :=
  laplace_unique tr.1 tr'.1 fun z hz =>
    sub_right_injective ((tr.2 z hz).trans (tr'.2 z hz).symm)

/-- A transfer perturbation small enough for one fixed integer budget. -/
theorem Tracks.cost_near {c : ℝ} (tr : Tracks U h) (reg : Regular U) (high : cost h < c) :
    ∃ ε > 0, ∀ V g, Regular V → Tracks V g → tube V U < ε →
      ∃ n : ℕ, 1 ≤ n ∧ quoteAt g n < c := by
  obtain ⟨M,hM,b⟩ := tr.1.bound
  obtain ⟨ε,he,ctl⟩ := Pricing.cost_near tr.1 high M hM.le
  exact ⟨ε,he,fun V g hv tg lt => ctl h g tr.1 tg.1 b (fun _ _ => le_rfl)
    (fun _ hi => (tg.bound tr hv reg hi).trans lt.le)⟩

end Pricing
