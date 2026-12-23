module

public import Analysis46.Saturation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-! Direct checks of the conventions in (2.3), (3.1)–(3.3), and Definition 9.2. -/
open Real
open scoped ENNReal

variable {h g u r q : ℝ → ℝ} {s t c δ l : ℝ} {m : ℕ} {k : Gain m} {f : ℂ → ℂ}

/-- Null measurability is measurability for the completed measure. -/
theorem signal_completed : Signal u ↔
    NullMeasurable u (volume.restrict (Ici 0)) ∧ ∀ x ≥ 0, u x ∈ Icc (0:ℝ) 1 :=
  Excitation.signal_iff_completed

theorem growth_unrestricted : Growth k c δ ↔
    Excitation.UnrestrictedGrowth (A m) (B k) (c-δ) (-δ) :=
  growth_iff.trans Excitation.unrestricted_iff_common.symm

/-- Every admissible control has a response, uniquely specified at all times of the interval.
Both integrals in the loss-budget definition really exist. -/
theorem response_well_posed (hh : Kernel h) (hu : Signal u) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable u volume s t ∧ ∃ r, Response h u s t r ∧
      (∀ x ∈ Icc s t, IntervalIntegrable (fun y => h (x-y) * u y * r y) volume s x) ∧
      ∀ q, Response h u s t q → EqOn r q (Icc s t) := by
  let w : Window u s t := ⟨hu,hs,hst⟩
  obtain ⟨r,hr⟩ := w.response hh
  refine ⟨w.int,r,hr,fun x hx => (w.left hx).integrates hh (hr.left hx).1,?_⟩
  intro q hq x hx
  exact Reacts.unique (g := fun i => h (i-s)) (v := fun i => h (i-s))
    (hr.left hx) (hq.left hx) hh (w.left hx) (fun _ _ => rfl)

theorem samples_lub (hh : Kernel h) (hl : 0 ≤ l) :
    (samples h l).Nonempty ∧ IsLUB (samples h l) (S h l) := by
  refine ⟨⟨_,samples_zero hh hl⟩,?_,?_⟩
  · rintro _ ⟨s,t,u,r,hs,hst,hu,loss,hr,rfl⟩
    exact hr.le_S ⟨hu,hs,hst⟩ hh loss
  intro M high
  exact S_le hh hl fun w hr b => high (samples_mem w hr b)

/-- Boundedness above is exactly the finite-supremum condition in (3.3). -/
theorem charge_iff : c ∈ charges h ↔ 0 ≤ c ∧
    BddAbove {y | ∃ l ≥ 0, y = exp (-c*l) * S h l} := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨M,b⟩
    refine ⟨M,?_⟩
    rintro _ ⟨l,hl,rfl⟩
    rw [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
    exact b _ hl
  rintro ⟨M,b⟩
  refine ⟨M,fun l hl => ?_⟩
  have eq : exp (-c*l) * S h l ≤ M := b ⟨l,hl,rfl⟩
  rwa [neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at eq

theorem Kernel.integer_glb (hh : Kernel h) :
    IsGLB {y | ∃ n : ℕ, 1 ≤ n ∧ y = quoteAt h n} (cost h) := by
  constructor
  · rintro _ ⟨n,hn,rfl⟩
    exact cost_le_quote hh (by exact_mod_cast hn : (0:ℝ) < n)
  intro x low
  by_contra! gt
  obtain ⟨n,hn,q⟩ := (cost_lt_iff hh).mp gt
  exact q.not_ge (low ⟨n,hn,rfl⟩)

theorem Profile.has_selection (pr : Profile f) :
    ∃ v : ℝ → ℝ → ℝ, ∀ᶠ s in rightZero, Shifted f s (v s) := by
  classical
  refine ⟨fun s => if e : ∃ k, Shifted f s k then e.choose else 0,?_⟩
  filter_upwards [pr.2.2] with s hs
  rw [dite_eq_left hs]
  exact hs.choose_spec

theorem action_selection {v : ℝ → ℝ → ℝ} (hv : ∀ᶠ s in rightZero, Shifted f s (v s)) :
    action f = liminf (fun s => ENNReal.ofReal (cost (v s))) rightZero :=
  liminf_congr (hv.mono fun _ h => congrArg ENNReal.ofReal h.cost_eq)

theorem minimizes_iff_equal : Minimizer f ↔ Profile f ∧ action f = ENNReal.ofReal starPrice := by
  refine ⟨fun m => ⟨m.1,m.action_eq⟩,fun h => ⟨h.1,fun _ p => ?_⟩⟩
  exact h.2.trans_le p.lower

end Pricing
