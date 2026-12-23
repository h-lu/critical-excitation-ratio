module

public import Analysis46.ExponentialSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric
variable {s M d₀ : ℝ} {D : ℕ → ℕ} {k : ∀ i, Gain (D i)} {c : ℕ → ℝ}
  {v : ℕ → ℕ → ℝ} {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ}

def LocalTime (g : ℕ → ℝ → ℝ) (h : ℝ → ℝ) :=
  ∀ R ≥ 0, TendstoUniformlyOn g h atTop (Icc 0 R)

theorem LocalTime.point (lim : LocalTime g h) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun i => g i x) atTop (𝓝 (h x)) :=
  (lim x hx).tendsto_at (right_mem_Icc.mpr hx)

theorem LocalTime.valid (lim : LocalTime g h)
    (ok : ∀ᶠ i in atTop, Kernel (g i) ∧ ∀ x ≥ 0, |g i x| ≤ M) : Kernel h := by
  refine ⟨fun x hx => ?_,M,fun x hx => le_of_tendsto (lim.point x hx).abs
    (ok.mono fun _ hi => hi.2 x hx)⟩
  have c : ContinuousOn h (Icc 0 (x+1)) :=
    (lim _ (le_trans hx (lt_add_one x).le)).continuousOn
    (ok.mono fun _ hi => hi.1.1.mono Icc_subset_Ici_self).frequently
  exact (c x ⟨hx,(lt_add_one x).le⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one x))))

theorem extract_series (ok : ∀ᶠ i in atTop, seqBound M d₀ (v i)) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧
      LocalTime (fun i => expSeries (v (φ i))) h := by
  let J (n : ℕ) := Icc (-(M*d₀^n)) (M*d₀^n)
  have comp : IsCompact (univ.pi J) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have b : ∀ᶠ i in atTop, v i ∈ univ.pi J :=
    ok.mono fun _ hi j _ => abs_le.mp (hi j)
  obtain ⟨u,_,φ,mono,t⟩ := comp.tendsto_subseq' b.frequently
  exact ⟨φ,expSeries u,mono,fun _ hr =>
    series_limit (mono.tendsto_atTop.eventually ok) (tendsto_pi_nhds.mp t) hr⟩

theorem NearOptimal.series (seq : NearOptimal D k c) (hs : Small s) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℝ → ℝ) (h : ℝ → ℝ), StrictMono φ ∧ LocalTime g h ∧
      ∀ᶠ i in atTop, ∃ f : Frame (k (φ i)) s (c (φ i)), g i = f.kernel := by
  have ev : ∀ᶠ i in atTop, ∃ v, ∃ f : Frame (k i) s (c i), v = f.coefficient := by
    filter_upwards [seq.frames hs] with i hi
    obtain ⟨f⟩ := hi
    exact ⟨_,f,rfl⟩
  obtain ⟨u,eu⟩ := choose_late ev
  have b : ∀ᶠ i in atTop, seqBound (3/s) (2/s) (u i) := by
    filter_upwards [eu] with i hi
    obtain ⟨f,e⟩ := hi
    rw [e]; exact f.coef_bound
  obtain ⟨φ,h,mono,lim⟩ := extract_series b
  refine ⟨φ,_,h,mono,lim,?_⟩
  filter_upwards [mono.tendsto_atTop.eventually eu] with i hi
  obtain ⟨f,e⟩ := hi
  exact ⟨f,by rw [e,f.series]⟩

theorem raised_lim (hs : Small s) (t : Tendsto c atTop (𝓝 limitPrice)) :
    Tendsto (fun i => raisedPrice s (c i)) atTop (𝓝 (raisedPrice s limitPrice)) := by
  have hp : 0 < 1-s*limitPrice := by linarith [hs.gap (show limitPrice ≤ 2 by linarith [limit_lt_one])]
  exact t.div ((t.const_mul s).const_sub 1) hp.ne'

end Pricing
