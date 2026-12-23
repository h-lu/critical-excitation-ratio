module

public import Analysis46.Generate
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

/-- Interior evaluation points accumulating at one. -/
def probe (n : ℕ) : ℂ := 1 + (d n:ℂ)
def readings (f : ℂ → ℂ) (n : ℕ) := f (probe n)
def observe (V : ℂ → ℂ) (n : ℕ) := V 1 / V (probe n)

theorem probe_pos (n : ℕ) : 0 < (probe n).re := by
  simpa [probe] using add_pos zero_lt_one (d_pos n)

theorem one_half : (1:ℂ) ∈ half := by simp [half]

theorem observe_row {m : ℕ} {k : Gain m} (gen : Generated a b E L m k) :
    readings (normalized k) = observe (finiteSource a b E L m) := by
  funext n
  rw [readings,normalized,observe,← gen.2.1 _ one_half one_ne_zero,
    ← gen.2.1 _ (probe_pos n).le (re_ne (probe_pos n)),inv_div_inv]

theorem observe_limit {ι : Type} {p : Filter ι} {F : ι → ℂ → ℂ} {V : ℂ → ℂ}
    (lim : ∀ z ∈ half, Tendsto (fun i => F i z) p (𝓝 (V z)))
    (ne : ∀ n, V (probe n) ≠ 0) :
    Tendsto (fun i => observe (F i)) p (𝓝 (observe V)) :=
  tendsto_pi_nhds.mpr fun n => (lim _ one_half).div (lim _ (probe_pos n).le) (ne n)

def Nearby (v : ℕ → ℂ) (c : ℝ) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ᶠ m in atTop, ∃ k : Gain m, (∃ δ > 0, Growth k c δ) ∧
    readings (normalized k) ∈ U

theorem Nearby.closed {ι : Type} {p : Filter ι} [p.NeBot] {V : ι → ℕ → ℂ} {v : ℕ → ℂ}
    (lim : Tendsto V p (𝓝 v)) (h : ∀ᶠ i in p, Nearby (V i) c) : Nearby v c := by
  intro U hU
  obtain ⟨i,hi,hv⟩ := (h.and (lim.eventually (eventually_eventually_nhds.mpr hU))).exists
  exact hi U hv

theorem Data.nearby (d : Data a b E L) (tr : Tracks (source a b E L) h) (hc : cost h < c) :
    Nearby (observe (source a b E L)) c := by
  obtain ⟨k,ge⟩ := d.strict tr hc
  have lim := observe_limit d.finite_control.point (fun n => d.source_ne (probe_pos n).le)
  intro U hU
  filter_upwards [ge,lim.eventually hU] with m gen near
  exact ⟨k m,gen.2,by rw [observe_row gen.1]; exact near⟩

end Pricing
