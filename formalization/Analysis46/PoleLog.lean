module

public import Analysis46.Admissible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {x a D u : ℝ} {w : Block} {b : Bool}

theorem log_prod_sum {g : ℕ → ℂ} (m : Multipliable g) (ne : ∀ i, g i ≠ 0)
    (nz : (∏' i, g i) ≠ 0) : HasSum (fun i => log ‖g i‖) (log ‖∏' i, g i‖) := by
  apply (m.hasProd.norm.log (norm_ne_zero_iff.mpr nz)).congr
  intro J
  rw [norm_prod,log_prod]
  exact fun i _ => norm_ne_zero_iff.mpr (ne i)

theorem Valid.log_sum (v : Valid b L) (a : ℝ) (hx : 0 < x) :
    HasSum (fun j => log ‖factor (L j) x‖) (log ‖product a L x‖ - a*x) := by
  have nz := right_ne_zero_of_mul (v.open_ne a (show 0 < (x:ℂ).re from hx))
  rw [product,norm_mul,log_mul (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))
    (norm_ne_zero_iff.mpr nz),Complex.norm_exp,log_exp,Complex.re_ofReal_mul,
    Complex.ofReal_re,add_sub_cancel_left]
  exact log_prod_sum (v.multi _) (fun j => norm_pos_iff.mp
    (zero_lt_one.trans_le (factor_ge (v.re j) hx.le))) nz

def amount (w : Block) (x : ℝ) := (‖w.1‖*x)^2
def logTerm (w : Block) (u x : ℝ) := (mult w:ℝ) * log (1+u*amount w x)
def logGap (w : Block) (x : ℝ) := 2*log ‖factor w x‖ - logTerm w 1 x

theorem amount_nn (w : Block) (x : ℝ) : 0 ≤ amount w x := sq_nonneg _

theorem log_term_bound (w : Block) (hu : 0 ≤ u) (x : ℝ) :
    logTerm w u x ∈ Icc (0:ℝ) (2*(u*x^2)*‖w.1‖^2) := by
  have nn := mul_nonneg hu (amount_nn w x)
  have pos := log_nonneg (le_add_of_nonneg_right nn)
  have le := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one nn)
  rw [add_sub_cancel_left] at le
  exact ⟨mul_nonneg (Nat.cast_nonneg _) pos,
    (mul_le_mul (mult_le w) le pos (by norm_num)).trans_eq (by unfold amount; ring)⟩

theorem Valid.log_terms (v : Valid b L) (hu : 0 ≤ u) (x : ℝ) :
    Summable (fun j => logTerm (L j) u x) :=
  (v.squares.mul_left (2*(u*x^2))).of_nonneg_of_le
    (fun _ => (log_term_bound _ hu _).1) (fun _ => (log_term_bound _ hu _).2)

theorem gap_formula (hp : 0 ≤ w.1.re) (hx : 0 < x) :
    logGap w x = (mult w:ℝ) * log (1+2*w.1.re*x/(1+amount w x)) := by
  have ne := add_pos_of_pos_of_nonneg zero_lt_one (amount_nn w x)
  have e : 1+2*w.1.re*x/(1+amount w x) = ‖1+w.1*x‖^2/(1+amount w x) := by
    rw [norm_linear]
    field_simp
    unfold amount
    ring
  rw [e,log_div (pow_ne_zero _ (zero_lt_one.trans_le (linear_ge hp hx.le)).ne') ne.ne',
    log_pow,logGap,logTerm,one_mul,norm_factor,log_pow]
  push_cast
  ring

theorem gap_bound (hp : 0 ≤ w.1.re) (hx : 0 < x) :
    logGap w x / x ∈ Icc (0:ℝ) (2 * mass w / (1+amount w x)) := by
  rw [gap_formula hp hx]
  have ne := add_pos_of_pos_of_nonneg zero_lt_one (amount_nn w x)
  have nn : 0 ≤ 2*w.1.re*x/(1+amount w x) := by positivity
  have le := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one nn)
  rw [add_sub_cancel_left] at le
  exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (le_add_of_nonneg_right nn))) hx.le,
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le
      (Nat.cast_nonneg (mult w))) hx.le).trans_eq (by unfold mass; field_simp)⟩

end Pricing
