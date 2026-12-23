module

public import Analysis46.Groups
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation
variable {s x : ℝ} {w : Block} {L : List Block} {i j : ℕ}

def blank : Block := (0,false)
def pad (L : List Block) (j : ℕ) := if h : j < L.length then L[j] else blank

theorem pad_in (h : j < L.length) : pad L j = L[j] := dite_eq_left h
theorem pad_out (h : L.length ≤ j) : pad L j = blank := dite_eq_right (not_lt.mpr h)
theorem pad_mem (h : j < L.length) : pad L j ∈ L := by rw [pad_in h]; exact List.getElem_mem h
@[simp] theorem mass_blank : mass blank = 0 := by simp [mass,blank]
@[simp] theorem factor_blank (z : ℂ) : factor blank z = 1 := by simp [blank]

theorem pad_round (h : ∀ w ∈ L, Exact w ∧ Round s w.1) (j : ℕ) :
    Exact (pad L j) ∧ Round s (pad L j).1 := by
  by_cases hj : j < L.length
  · exact h _ (pad_mem hj)
  rw [pad_out (not_lt.mp hj)]
  simp [Exact,Round,blank]

theorem Desc.sorted (h : Desc L) : Antitone (fun j => ‖(pad L j).1‖) := by
  intro i j le
  change ‖(pad L j).1‖ ≤ ‖(pad L i).1‖
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  by_cases hj : j < L.length
  · rw [pad_in hj,pad_in (lt.trans hj)]
    exact List.pairwise_iff_getElem.mp h _ _ (lt.trans hj) hj lt
  rw [pad_out (not_lt.mp hj)]
  simpa only [blank,norm_zero] using norm_nonneg (pad L i).1

theorem list_pad (L : List Block) : List.ofFn (fun i : Fin L.length => pad L i.val) = L := by
  convert List.ofFn_getElem (xs := L) using 2
  exact funext fun i => pad_in i.isLt

theorem pad_sum {M : Type} [AddCommMonoid M] (L : List Block) (f : Block → M) :
    ∑ j ∈ Finset.range L.length, f (pad L j) = (L.map f).sum := by
  have h := congrArg (fun l => (List.map f l).sum) (list_pad L)
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (pad L j))]
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using h

theorem pad_prod {M : Type} [CommMonoid M] (L : List Block) (f : Block → M) :
    ∏ j ∈ Finset.range L.length, f (pad L j) = (L.map f).prod := by
  have h := congrArg (fun l => (List.map f l).prod) (list_pad L)
  rw [← Fin.prod_univ_eq_prod_range (fun j => f (pad L j))]
  simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_def] using h

theorem pad_added (L : List Block) (z : ℂ) :
    ∏ j ∈ Finset.range L.length, factor (pad L j) z = added L z :=
  pad_prod L (fun w => factor w z)

theorem mass_nonneg (h : 0 ≤ w.1.re) : 0 ≤ mass w := mul_nonneg (Nat.cast_nonneg _) h

theorem mult_ge (w : Block) : 1 ≤ (mult w:ℝ) := by unfold mult; split <;> norm_num
theorem mult_le (w : Block) : (mult w:ℝ) ≤ 2 := by unfold mult; split <;> norm_num

theorem re_mass (h : 0 ≤ w.1.re) : w.1.re ≤ mass w :=
  le_mul_of_one_le_left h (mult_ge w)

theorem norm_factor (w : Block) (x : ℝ) : ‖factor w x‖ = ‖1+w.1*x‖ ^ mult w := by
  rcases w with ⟨z,_|_⟩
  · simp [factor,mult]
  have e : 1 + conj z * x = conj (1+z*x) := by simp
  change ‖(1+z*x)*(1+conj z*x)‖ = ‖1+z*x‖^2
  rw [norm_mul,e,Complex.norm_conj,sq]

theorem norm_linear (z : ℂ) (x : ℝ) :
    ‖1+z*x‖^2 = 1 + 2*z.re*x + (‖z‖ * x)^2 := by
  rw [norm_one_add_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem linear_ge {z : ℂ} (hp : 0 ≤ z.re) (hx : 0 ≤ x) : 1 ≤ ‖1+z*x‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _),norm_linear]
  nlinarith [mul_nonneg hp hx,sq_nonneg (‖z‖*x)]

theorem factor_ge (hp : 0 ≤ w.1.re) (hx : 0 ≤ x) : 1 ≤ ‖factor w x‖ := by
  rw [norm_factor]; exact one_le_pow₀ (linear_ge hp hx)

theorem factor_fee (hp : 0 ≤ w.1.re) (hx : 0 ≤ x) (pay : 1 ≤ ‖w.1‖*x) :
    log 2 ≤ 2 * log ‖factor w x‖ := by
  rw [show 2 * log ‖factor w x‖ = log (‖factor w x‖^2) by rw [log_pow]; norm_num]
  apply log_le_log (by norm_num)
  rw [norm_factor]
  have ge : ‖1+w.1*x‖ ≤ ‖1+w.1*x‖ ^ mult w :=
    le_self_pow₀ (linear_ge hp hx) (by unfold mult; split <;> norm_num)
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) ge _)
  rw [norm_linear]
  nlinarith [mul_nonneg hp hx]

end Pricing
