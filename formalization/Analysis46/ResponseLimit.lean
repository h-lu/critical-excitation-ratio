module

public import Analysis46.Scale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real

variable {h g : ℝ → ℝ} {l M K : ℝ}

theorem S_congr (hh : Kernel h) (hg : Kernel g) (eq : EqOn h g (Ici 0)) (hl : 0 ≤ l) :
    S h l = S g l := by
  have aux {a b : ℝ → ℝ} (ha : Kernel a) (hb : Kernel b) (e : EqOn a b (Ici 0)) :
      S a l ≤ S b l := by
    obtain ⟨R,hR,bound⟩ := ha.bound
    simpa using S_close ha hb hl hR.le bound (le_refl 0)
      (fun i hi => by simp [e (show i ∈ Ici 0 from hi)]) (le_refl _)
  exact le_antisymm (aux hh hg eq) (aux hg hh eq.symm)

theorem cost_congr (hh : Kernel h) (hg : Kernel g) (eq : EqOn h g (Ici 0)) : cost h = cost g := by
  have same : charges h = charges g := by
    ext c
    exact and_congr_right' (exists_congr fun _ => forall_congr' fun i =>
      forall_congr' fun hi => by rw [S_congr hh hg eq hi])
  exact congrArg sInf same

/-- Limits on bounded time intervals preserve a uniform response bound.
A varying price is allowed. -/
theorem S_limit {ι : Type} {p : Filter ι} [p.NeBot] {k : ι → ℝ → ℝ} {A : ι → ℝ}
    (hh : Kernel h) (hl : 0 ≤ l) (hm : 0 < M)
    (good : ∀ᶠ i in p, Kernel (k i) ∧ (∀ x ≥ 0, |k i x| ≤ M) ∧ S (k i) l ≤ A i)
    (loc : ∀ R ≥ 0, TendstoUniformlyOn k h p (Icc 0 R))
    (lim : Tendsto A p (𝓝 K)) : S h l ≤ K := by
  apply S_le hh hl
  intro s t u r w hr b
  let err (e : ℝ) := exp (M*l) * (e + l * (e*S h l))
  have small : Tendsto (fun e => K + err e) (𝓝[>] 0) (𝓝 K) := by
    have hc : Continuous (fun e => K + err e) := by unfold err; fun_prop
    simpa [err] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ge_of_tendsto small ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have lim' : Tendsto (fun i => A i + err ε) p (𝓝 (K + err ε)) := lim.add_const _
  apply ge_of_tendsto lim'
  filter_upwards [good, Metric.tendstoUniformlyOn_iff.mp (loc _ (sub_nonneg.mpr w.le)) ε he]
    with i hi close
  obtain ⟨q,hq⟩ := w.response hi.1
  have diff := hq.diff hr w hi.1 hh hm.le (fun _ hx => hi.2.1 _ hx.1)
    (le_of_lt he) (fun j hj => by
      have le := (close j hj).le
      rwa [dist_comm, Real.dist_eq] at le) (S_nonneg hh hl)
    (fun _ hx => (hr.left hx).le_S (w.left hx) hh ((w.loss hx).trans b)) b
  have abs := abs_sub (q t) (q t - r t)
  rw [sub_sub_cancel] at abs
  exact abs.trans (add_le_add ((hq.le_S w hi.1 b).trans hi.2.2) diff)

end Pricing
