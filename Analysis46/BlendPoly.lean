module

public import Analysis46.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Polynomial
variable {D m : ℕ} {a b : ℝ} {E : Finset ℕ} {L : List Block} {z : ℂ}

def blendPoly (D m : ℕ) (a b : ℝ) : ℂ[X] :=
  C (1+(q:ℂ))⁻¹ * (lin (upper a b * (d m:ℂ)) ^ width D m +
    C (q:ℂ) * lin (lower a b * (d m:ℂ)) ^ width D m)

theorem blend_shape (D m : ℕ) (a b : ℝ) :
    Shape (width D m) (blendPoly D m a b) := by
  have degree : (blendPoly D m a b).natDegree ≤ width D m := by
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_add_le_of_degree_le
    · simp [natDegree_pow]
    exact (natDegree_C_mul_le ..).trans (by simp [natDegree_pow])
  have top (x : ℂ) : (lin x ^ width D m).coeff (width D m) = 1 := by
    simpa [natDegree_pow] using ((mon_lin x).pow (width D m)).coeff_natDegree
  have t : (blendPoly D m a b).coeff (width D m) = 1 := by
    rw [blendPoly,coeff_C_mul,coeff_add,coeff_C_mul,top,top,mul_one,inv_mul_cancel₀ q_ne]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ degree t,
    natDegree_eq_of_le_of_coeff_ne_zero degree (t ▸ one_ne_zero),by simp [blendPoly]⟩

theorem eval_blend (D m : ℕ) (a b : ℝ) (z : ℂ) :
    (blendPoly D m a b).eval z =
      mixPair ((z + upper a b * (d m:ℂ)) ^ width D m)
        ((z + lower a b * (d m:ℂ)) ^ width D m) := by
  simp only [blendPoly,eval_mul,eval_C,eval_add,eval_pow,eval_lin,mixPair,div_eq_mul_inv]
  rw [mul_comm]

theorem flip_blend (D m : ℕ) (a b : ℝ) (hz : z ≠ 0) :
    flipPoly (width D m) (blendPoly D m a b) z = blend D m a b z := by
  have stepEq (x : ℝ) : (z⁻¹ + x*(d m:ℂ))^width D m * z^width D m = raised D m x z := by
    rw [← mul_pow,add_mul,inv_mul_cancel₀ hz]
    rfl
  rw [flipPoly,eval_blend,mul_comm,mix_mul,stepEq,stepEq]
  rfl

theorem pos_add_ne {w : ℂ} (hw : 0 < w.re) (hz : z ∈ half) : z+w ≠ 0 := by
  intro e
  have pos : 0 < (z+w).re := add_pos_of_nonneg_of_pos hz hw
  simp [e] at pos

theorem insert_nonzero (h : ∀ w ∈ L, Positive w) (hz : z ∈ half) :
    (insertPoly L).eval z ≠ 0 := by
  induction L with
  | nil => simp [insertPoly]
  | cons w L ih =>
    simp only [List.forall_mem_cons] at h
    change (blockPoly w * insertPoly L).eval z ≠ 0
    rw [eval_mul]
    refine mul_ne_zero ?_ (ih h.2)
    rw [blockPoly,eval_mul,eval_lin]
    refine mul_ne_zero (pos_add_ne h.1.1 hz) ?_
    split
    · rw [eval_lin]
      exact pos_add_ne (by simpa using h.1.1) hz
    simp

theorem Data.blend_nonzero (h : Data a b E L) (D m : ℕ) (hz : z ∈ half) :
    (blendPoly D m a b).eval z ≠ 0 := by
  by_cases hn : z = 0
  · subst z
    rw [eval_blend,zero_add,zero_add]
    have up := zero_lt_one.trans_le h.one_le
    have np := d_pos m
    apply mix_ne
    · simp only [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos up]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h.lower_le (abs_nonneg _)) _
    exact pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr up.ne')
      (Complex.ofReal_ne_zero.mpr np.ne'))
  have ne := h.blend_ne D m (in_half_inv hz)
  rw [← flip_blend _ _ _ _ (inv_ne_zero hn),flipPoly,inv_inv] at ne
  exact right_ne_zero_of_mul ne

end Pricing
