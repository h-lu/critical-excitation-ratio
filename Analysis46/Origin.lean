module

public import Analysis46.Family
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric

variable {ι : Type} {p : Filter ι} {F G : ι → ℂ → ℂ} {U V : ℂ → ℂ}

/-- Uniform analytic control near the origin of the reciprocal plane. -/
structure Origin (p : Filter ι) (F : ι → ℂ → ℂ) : Prop where
  zero : ∀ᶠ i in p, F i 0 = 1
  diff : ∀ᶠ q in p ×ˢ 𝓝 (0:ℂ), DifferentiableAt ℂ (F q.1) q.2
  lim : Tendsto (fun q : ι × ℂ => F q.1 q.2) (p ×ˢ 𝓝 0) (𝓝 1)

theorem Origin.mul (f : Origin p F) (g : Origin p G) :
    Origin p (fun i z => F i z * G i z) := by
  refine ⟨?_,?_,by simpa using f.lim.mul g.lim⟩
  · filter_upwards [f.zero,g.zero] with i hi hj; simp [hi,hj]
  filter_upwards [f.diff,g.diff] with q hf hg using hf.mul hg

theorem Origin.inv (f : Origin p F) : Origin p (fun i z => (F i z)⁻¹) := by
  refine ⟨?_,?_,by simpa using f.lim.inv₀ one_ne_zero⟩
  · filter_upwards [f.zero] with i hi; simp [hi]
  filter_upwards [f.diff,f.lim.eventually_ne one_ne_zero] with q hf ne using hf.inv ne

theorem Origin.div (f : Origin p F) (g : Origin p G) :
    Origin p (fun i z => F i z / G i z) := by
  simpa only [div_eq_mul_inv] using f.mul g.inv

theorem Origin.const (p : Filter ι) (hz : U 0 = 1) (hd : Differentiable ℂ U) :
    Origin p (fun _ => U) := by
  refine ⟨Eventually.of_forall fun _ => hz,Eventually.of_forall fun _ => hd _,?_⟩
  exact hz ▸ (hd.continuous.continuousAt (x := 0)).tendsto.comp tendsto_snd

theorem Origin.one (p : Filter ι) : Origin p (fun _ _ => 1) :=
  Origin.const (U := fun _ => 1) p rfl (differentiable_const _)

theorem Origin.prod {α : Type} (J : Finset α) {A : α → ι → ℂ → ℂ}
    (h : ∀ j ∈ J, Origin p (A j)) : Origin p (fun i z => ∏ j ∈ J, A j i z) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using Origin.one p
  | @insert j J hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).mul
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

theorem Origin.bands (f : Origin p F) : ∃ r M, ∀ᶠ i in p, Band (F i) r M := by
  have le : ∀ᶠ q in p ×ˢ 𝓝 (0:ℂ), ‖F q.1 q.2‖ < 2 :=
    f.lim.norm.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨pa,ha,pb,hb,both⟩ := eventually_prod_iff.mp (f.diff.and le)
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r,2,?_⟩
  filter_upwards [f.zero,ha] with i zero hi
  exact ⟨rp,by norm_num,zero,fun z hz => (both hi (b hz)).1.differentiableWithinAt,
    fun z hz => (both hi (b (mem_ball_zero_iff.mpr hz))).2.le⟩

theorem Origin.regular (f : Origin p F) (hc : ∀ᶠ i in p, ContinuousOn (F i) half)
    (hb : ∀ᶠ i in p, ∃ K, ∀ z ∈ half, ‖F i z‖ ≤ K) :
    ∀ᶠ i in p, Regular (F i) := by
  obtain ⟨r,M,b⟩ := f.bands
  filter_upwards [hc,hb,b] with i hi hK bi using ⟨hi,hK,r,M,bi⟩

theorem of_origin (h : Origin (atTop : Filter ℕ) (fun _ => U))
    (hc : ContinuousOn U half) (hb : ∃ K, ∀ z ∈ half, ‖U z‖ ≤ K) :
    Regular U := ((h.regular (Eventually.of_forall fun _ => hc)
      (Eventually.of_forall fun _ => hb)).exists).choose_spec

/-- Convergence coupled with a uniform bound on the closed half-plane. -/
structure Controlled (p : Filter ι) (F : ι → ℂ → ℂ) (U : ℂ → ℂ) : Prop where
  origin : Origin p F
  continuous : ∀ᶠ i in p, ContinuousOn (F i) half
  bounded : ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in p, ∀ z ∈ half, ‖F i z‖ ≤ K
  point : ∀ z ∈ half, Tendsto (fun i => F i z) p (𝓝 (U z))

theorem Controlled.regular (h : Controlled p F U) : ∀ᶠ i in p, Regular (F i) := by
  obtain ⟨K,_,b⟩ := h.bounded
  exact h.origin.regular h.continuous (b.mono fun _ hi => ⟨K,hi⟩)

theorem Controlled.tubes [p.IsCountablyGenerated] (h : Controlled p F U) (hu : Regular U) :
    Tendsto (fun i => tube (F i) U) p (𝓝 0) := by
  obtain ⟨K,_,b⟩ := h.bounded
  exact tube_limit hu h.regular h.origin.bands
    ⟨K,b.mono (fun _ hi z hz => hi z (show 0 ≤ z.re by rw [hz]))⟩ h.point

theorem Controlled.mul (f : Controlled p F U) (g : Controlled p G V) :
    Controlled p (fun i z => F i z * G i z) (fun z => U z * V z) := by
  obtain ⟨K,hK,b⟩ := f.bounded
  obtain ⟨L,hL,d⟩ := g.bounded
  refine ⟨f.origin.mul g.origin,?_,⟨K*L,mul_pos hK hL,?_⟩,fun z hz => (f.point z hz).mul
    (g.point z hz)⟩
  · filter_upwards [f.continuous,g.continuous] with i hi hj using hi.mul hj
  filter_upwards [b,d] with i hi hj
  intro z hz
  rw [norm_mul]
  exact mul_le_mul (hi _ hz) (hj _ hz) (norm_nonneg _) hK.le

end Pricing
