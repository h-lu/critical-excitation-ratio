module

public import Analysis46.PowerJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {m : ℕ} {k : Gain m} {s c : ℝ} {K : List Block}

/-- The shifted quotient before normalization at one. -/
def slide (k : Gain m) (s : ℝ) (z : ℂ) := quotient k (s+z) / quotient k s

theorem Selection.slide (h : Selection s c k K) (z : ℂ) :
    slide k s z = added K z / advance m s z := by
  have e := congrArg Inv.inv (h.quotient z)
  simpa only [shifted,inv_div,Pricing.slide] using e

theorem slide_normal (n : quotient k s ≠ 0) (z : ℂ) :
    normalized k z = slide k s (z-s) / slide k s (1-s) := by
  simp only [normalized,slide,add_sub_cancel]
  rw [div_div_div_cancel_right₀ n]

theorem product_extra (a : ℝ) (L : ℕ → Block) (z : ℂ) :
    product (a+1) L z = product a L z / Complex.exp (-z) := by
  simp only [product,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul,Complex.exp_add,
    Complex.exp_neg,div_inv_eq_mul]
  ring

structure NearOptimal (D : ℕ → ℕ) (k : ∀ i, Gain (D i)) (c : ℕ → ℝ) : Prop where
  dim : Tendsto D atTop atTop
  lim : Tendsto c atTop (𝓝 limitPrice)
  growth : ∀ᶠ i in atTop, Growth (k i) (c i) 0

variable {D : ℕ → ℕ} {r : ∀ i, Gain (D i)} {u : ℕ → ℝ}
  {L : ℕ → Block} {H : ℕ → List Block} {T : ℝ} {φ : ℕ → ℕ}

theorem NearOptimal.subseq (h : NearOptimal D r u) (mono : StrictMono φ) :
    NearOptimal (D ∘ φ) (fun i => r (φ i)) (u ∘ φ) :=
  ⟨h.dim.comp mono.tendsto_atTop,h.lim.comp mono.tendsto_atTop,
    mono.tendsto_atTop.eventually h.growth⟩

theorem NearOptimal.cap (h : NearOptimal D r u) : ∀ᶠ i in atTop, u i ≤ 2 :=
  h.lim.eventually (ge_mem_nhds (by linarith [limit_lt_one]))

theorem NearOptimal.frames (h : NearOptimal D r u) (hs : Small s) :
    ∀ᶠ i in atTop, Nonempty (Frame (r i) s (u i)) := by
  filter_upwards [h.growth,h.cap] with i g b using g.frame hs b

theorem NearOptimal.select (h : NearOptimal D r u) (hs : Small s) :
    ∃ (φ : ℕ → ℕ) (H : ℕ → List Block) (L : ℕ → Block) (T : ℝ),
      StrictMono φ ∧ Blocks atTop s H L T ∧
      ∀ᶠ i in atTop, Selection s (u (φ i)) (r (φ i)) (H i) := by
  have sel : ∀ᶠ i in atTop, ∃ K, Selection s (u i) (r i) K := by
    filter_upwards [h.growth,h.cap] with i g b using g.select hs b
  obtain ⟨K,g⟩ := choose_late sel
  have good : ∀ᶠ i in atTop, ChainBound s (K i) := by
    filter_upwards [g,h.cap] with i hi b using hi.chain hs b
  obtain ⟨L,T,φ,mono,lim,tot⟩ := extract_blocks hs good
  exact ⟨φ,K ∘ φ,L,T,mono,⟨hs,mono.tendsto_atTop.eventually good,lim,tot⟩,
    mono.tendsto_atTop.eventually g⟩

structure Extracted (D : ℕ → ℕ) (r : ∀ i, Gain (D i)) (u : ℕ → ℝ) (s : ℝ)
    (H : ℕ → List Block) (L : ℕ → Block) (T : ℝ) : Prop where
  seq : NearOptimal D r u
  blocks : Blocks atTop s H L T
  sel : ∀ᶠ i in atTop, Selection s (u i) (r i) (H i)

namespace Extracted
variable (e : Extracted D r u s H L T)
include e

theorem joint : Joint atTop (fun i => slide (r i) s) (product (T-totalMass L+1) L) := by
  intro α p i w z hi hw
  rw [product_extra]
  apply ((e.blocks.joint hi hw).div
    (advance_limit s (e.seq.dim.comp hi) hw) (Complex.exp_ne_zero _)).congr'
  filter_upwards [hi.eventually e.sel] with t sel
  exact (sel.slide _).symm

theorem mass_le : totalMass L ≤ shiftBound s limitPrice - 1 := by
  have hs := e.blocks.small
  have gap : 0 < 1-s*limitPrice := by linarith [hs.gap (show limitPrice ≤ 2 by linarith [limit_lt_one])]
  have cont : ContinuousAt (fun c => shiftBound s c - 1) limitPrice := by
    have := gap.ne'
    unfold shiftBound
    fun_prop
  apply e.blocks.total_le.trans
  refine le_of_tendsto_of_tendsto e.blocks.total (cont.tendsto.comp e.seq.lim) ?_
  filter_upwards [e.sel] with i sel using sel.trace

theorem reflect (z : ℂ) (hz : 0 < z.re) :
    Real.exp (2*z.re) ≤ envelope s * ‖1+z‖^2 * ‖product (T-totalMass L+1) L z‖ := by
  have h : ‖Complex.exp z‖ ≤ envelope s * ‖1+z‖^2 * ‖product (T-totalMass L) L z‖ := by
    refine le_of_tendsto_of_tendsto (reach_power s e.seq.dim (tendsto_const_nhds (x := z))).norm
      ((e.blocks.joint.point z).norm.const_mul _) ?_
    filter_upwards [e.sel] with i sel
    rw [norm_pow]
    exact sel.reflect _ hz
  rw [product_extra,norm_div,Complex.norm_exp,Complex.neg_re,Real.exp_neg,div_inv_eq_mul,
    ← mul_assoc,two_mul,Real.exp_add]
  rw [Complex.norm_exp] at h
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

end Extracted

end Pricing
