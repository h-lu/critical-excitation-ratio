module

public import Analysis46.Origin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation

def weight (L : List Block) := (L.map mult).sum
def added (L : List Block) (z : ℂ) := (L.map fun w => factor w z).prod
def removed (E : Finset ℕ) (μ : ℕ → ℂ) (z : ℂ) := ∏ j ∈ E, factor (μ j,true) z

def Exact (w : Block) : Prop := w.2 = false → w.1.im = 0
def Positive (w : Block) : Prop := 0 < w.1.re ∧ Exact w
def RationalBlock (w : Block) : Prop :=
  Positive w ∧ w.1.re ∈ Set.range Rat.cast ∧ w.1.im ∈ Set.range Rat.cast

/-- The full family of Definition 4.2 before rational approximation. -/
structure Data (a b : ℝ) (E : Finset ℕ) (L : List Block) : Prop where
  large : 1 < a
  pos : 0 ≤ b
  total : 2 ≤ a+b
  empty : b = 0 → E = ∅
  size : 2 * E.card ≤ weight L
  poles : ∀ w ∈ L, Positive w

variable {a b : ℝ} {E : Finset ℕ} {L : List Block} {w : Block} {z ξ : ℂ}

theorem RationalData.data (h : RationalData a b E L) : Data a b E L := by
  obtain ⟨ha,hb,ht,he,hl,_,_,hw⟩ := h
  exact ⟨ha,hb,ht,he,hl, fun w h => ⟨(hw _ h).1,(hw _ h).2.1⟩⟩

theorem Data.rational (h : Data a b E L) (ra : a ∈ Set.range Rat.cast)
    (rb : b ∈ Set.range Rat.cast) (rl : ∀ w ∈ L, RationalBlock w) : RationalData a b E L :=
  ⟨h.large,h.pos,h.total,h.empty,h.size,ra,rb,fun w hw =>
    ⟨(h.poles w hw).1,(h.poles w hw).2,(rl w hw).2⟩⟩

@[simp] theorem added_nil : added [] z = 1 := by simp [added]
@[simp] theorem added_cons : added (w::L) z = factor w z * added L z := by simp [added]
@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons : weight (w::L) = mult w + weight L := rfl
@[simp] theorem added_append (K L : List Block) (z : ℂ) :
    added (K++L) z = added K z * added L z := by simp [added]
@[simp] theorem weight_append (K L : List Block) : weight (K++L) = weight K + weight L := by
  simp [weight]

@[simp] theorem factor_zero (w : Block) : factor w 0 = 1 := by simp [factor]
@[simp] theorem factor_empty (q : Bool) (z : ℂ) : factor (0,q) z = 1 := by simp [factor]
@[simp] theorem added_zero (L : List Block) : added L 0 = 1 := by
  induction L <;> simp_all
@[simp] theorem removed_zero (E : Finset ℕ) (μ : ℕ → ℂ) : removed E μ 0 = 1 := by
  simp [removed]

theorem factor_diff (w : Block) : Differentiable ℂ (factor w) := by
  unfold factor
  split <;> fun_prop

theorem added_diff (L : List Block) : Differentiable ℂ (added L) := by
  induction L with
  | nil => exact differentiable_const _
  | cons w L ih =>
    simp only [show added (w::L) = fun z => factor w z * added L z by ext; simp]
    exact (factor_diff w).mul ih

theorem removed_diff (E : Finset ℕ) (μ : ℕ → ℂ) : Differentiable ℂ (removed E μ) := by
  exact Differentiable.fun_finsetProd (fun _ _ => factor_diff _)

theorem factor_ne_half (hp : 0 < ξ.re) (hz : z ∈ half) : 1 + ξ * z ≠ 0 := by
  have ne : ξ ≠ 0 := by intro h; simp [h] at hp
  rw [show 1 + ξ * z = ξ * (ξ⁻¹ + z) by rw [mul_add,mul_inv_cancel₀ ne]]
  apply mul_ne_zero ne
  exact fun eq => (add_pos_of_pos_of_nonneg
    (show 0 < ξ⁻¹.re by rw [Complex.inv_re]; exact div_pos hp (Complex.normSq_pos.mpr ne))
    (show 0 ≤ z.re from hz)).ne (by simpa using congrArg Complex.re eq.symm)

theorem Positive.ne (hw : Positive w) (hz : z ∈ half) : factor w z ≠ 0 := by
  unfold factor
  refine mul_ne_zero (factor_ne_half hw.1 hz) ?_
  split
  · exact factor_ne_half (by simpa using hw.1) hz
  exact one_ne_zero

theorem added_ne (h : ∀ w ∈ L, Positive w) (hz : z ∈ half) : added L z ≠ 0 := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.forall_mem_cons] at h
    exact mul_ne_zero (h.1.ne hz) (ih h.2)

theorem mu_pos (hb : 0 < b) (j : ℕ) : 0 < (mu b j).re := by
  let w : ℂ := 1 - Complex.I * Real.pi * ((j:ℂ)+1/2)
  have re : w.re = 1 := by simp [w,Complex.sub_re,Complex.mul_re]
  have ne : w ≠ 0 := by intro h; simp [h] at re
  change 0 < ((b:ℂ)/w).re
  rw [div_eq_mul_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.inv_re,re]
  exact mul_pos hb (div_pos zero_lt_one (Complex.normSq_pos.mpr ne))

theorem Data.removed_ne (h : Data a b E L) (hz : z ∈ half) : removed E (mu b) z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hb : 0 < b := h.pos.lt_of_ne (fun he => by simp [h.empty he.symm] at hj)
  exact Positive.ne ⟨mu_pos hb j, by simp [Exact]⟩ hz

end Pricing
