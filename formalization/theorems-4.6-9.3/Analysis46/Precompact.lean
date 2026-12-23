module

public import Analysis46.Return
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-- Locally uniform convergence on every fixed disk, eventually free from the moving pole. -/
def DiskLimit (d : ℕ → ℕ) (k : ∀ i, Gain (d i)) (f : ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → (∀ᶠ i in atTop, R < ((d i + 1 : ℕ) : ℝ)) ∧
    TendstoUniformlyOn (fun i => normalized (k i)) f atTop (Metric.closedBall 0 R)

open Metric

variable {f g : ℂ → ℂ} {s a : ℝ} {p : ℕ} {L : ℕ → Block} {z : ℂ}
  {D : ℕ → ℕ} {r : ∀ i, Gain (D i)} {u : ℕ → ℝ}
  {H : ℕ → List Block} {T : ℝ} {φ : ℕ → ℕ}

theorem Represents.entire (h : Represents f p a L) : Differentiable ℂ f := by
  have eq : f = fun z => z^p * product a L z / product a L 1 := funext h.2.2.2
  rw [eq]
  exact (Differentiable.mul (by fun_prop) (h.2.2.1.entire a)).div_const _

theorem Represents.ne (h : Represents f p a L) (hz : 0 < z.re) : f z ≠ 0 := by
  rw [h.2.2.2]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (re_ne hz)) (h.2.2.1.open_ne a hz))
    (h.2.2.1.open_ne a zero_lt_one)

theorem Represents.one (h : Represents f p a L) : f 1 = 1 := by
  rw [h.2.2.2,one_pow,one_mul,div_self (h.2.2.1.open_ne a zero_lt_one)]

theorem dimension_large (hd : Tendsto D atTop atTop) (R : ℝ) :
    ∀ᶠ i in atTop, R < ((D i+1:ℕ):ℝ) :=
  (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hd)).eventually
    (eventually_gt_atTop R)

theorem DiskLimit.point (h : DiskLimit D r f) (z : ℂ) :
    Tendsto (fun i => normalized (r i) z) atTop (𝓝 (f z)) :=
  (h (‖z‖+1) (by positivity)).2.tendsto_at (mem_closedBall_zero_iff.mpr (lt_add_one _).le)

theorem DiskLimit.unique (h : DiskLimit D r f) (g' : DiskLimit D r g) : f = g :=
  funext fun z => tendsto_nhds_unique (h.point z) (g'.point z)

theorem DiskLimit.subseq (h : DiskLimit D r f) (mono : StrictMono φ) :
    DiskLimit (D ∘ φ) (fun i => r (φ i)) f :=
  fun R hr => ⟨mono.tendsto_atTop.eventually (h R hr).1,
    fun V hV => mono.tendsto_atTop.eventually ((h R hr).2 V hV)⟩

theorem Extracted.centered (e : Extracted D r u s H L T) :
    DiskLimit D r (center s (product (T-totalMass L+1) L)) := by
  let G := product (T-totalMass L+1) L
  have hp := e.blocks.small
  have ne : G (1-s) ≠ 0 := e.blocks.valid.open_ne _ (by simp; linarith [hp.2])
  have diff : Continuous G := (e.blocks.valid.entire _).continuous
  have cont : Continuous (center s G) := by unfold center; fun_prop
  have j : Joint atTop (fun i => normalized (r i)) (center s G) := by
    intro α l i w z hi hw
    apply ((e.joint hi (hw.sub_const (s:ℂ))).div
      (e.joint hi (tendsto_const_nhds (x := 1-(s:ℂ)))) ne).congr'
    filter_upwards [hi.eventually (e.seq.frames hp)] with t ht
    obtain ⟨fr⟩ := ht
    exact (slide_normal fr.ne _).symm
  exact fun R _ => ⟨dimension_large e.seq.dim R,j.uniform cont (isCompact_closedBall ..)⟩

/-- An arbitrary sequence of near-optimal rows has a further subsequence
with both the raw normal form and a reflected estimate after a fixed shift. -/
structure Candidate (f : ℂ → ℂ) : Prop where
  raw : ∃ p a L, Represents f p a L
  shifted : ∃ s a L, Small s ∧ 1 ≤ a ∧ Valid true L ∧ f = center s (product a L) ∧
    ∀ z : ℂ, 0 < z.re →
      Real.exp (2*z.re) ≤ envelope s * ‖1+z‖^2 * ‖product a L z‖

theorem NearOptimal.precompact (h : NearOptimal D r u) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧ Candidate f ∧
      DiskLimit (D ∘ φ) (fun i => r (φ i)) f := by
  obtain ⟨s,hs,cap⟩ := select_small
  obtain ⟨φ,H,L,T,mono,b,g⟩ := h.select hs
  have e : Extracted (D ∘ φ) (fun i => r (φ i)) (u ∘ φ) s H L T :=
    ⟨h.subseq mono,b,g⟩
  have ha : 1 ≤ T-totalMass L+1 := by linarith [b.total_le]
  have gap := (mul_le_mul_of_nonneg_left e.mass_le hs.1.le).trans_lt cap
  obtain ⟨p,rep⟩ := b.valid.unshift hs b.round gap ha
  exact ⟨φ,_,mono,⟨⟨p,_,_,rep⟩,s,_,L,hs,ha,b.valid,rfl,e.reflect⟩,e.centered⟩

theorem NearOptimal.candidate (h : NearOptimal D r u) (dl : DiskLimit D r f) :
    Candidate f := by
  obtain ⟨φ,g,mono,hg,lim⟩ := h.precompact
  rwa [(dl.subseq mono).unique lim]

end Pricing
