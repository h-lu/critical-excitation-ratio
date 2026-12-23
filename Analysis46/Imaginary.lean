module

public import Analysis46.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {w : Block} {R r s : ℝ} {z : ℂ}

def axisPair (w : Block) (R : ℝ) :=
  √((1-(‖w.1‖*R)^2)^2 + 4*(w.1.re*R)^2)

theorem axis_sq (w : Block) (R : ℝ) :
    axisPair w R ^ 2 = (1-(‖w.1‖*R)^2)^2 + 4*(w.1.re*R)^2 :=
  sq_sqrt (by positivity)

theorem axis_nonneg (w : Block) (R : ℝ) : 0 ≤ axisPair w R := sqrt_nonneg _

theorem axis_lower (w : Block) (R : ℝ) : |1-(‖w.1‖*R)^2| ≤ axisPair w R :=
  le_of_sq_le_sq (by rw [sq_abs,axis_sq]; exact le_add_of_nonneg_right (by positivity)) (axis_nonneg ..)

theorem axis_upper (hw : 0 ≤ w.1.re) (hp : 0 ≤ R) :
    axisPair w R ≤ |1-(‖w.1‖*R)^2| + 2*w.1.re*R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [axis_sq,add_sq,sq_abs]
  linarith [mul_nonneg (abs_nonneg (1-(‖w.1‖*R)^2)) (mul_nonneg hw hp)]

theorem axis_real (h : w.1.im = 0) (R : ℝ) :
    axisPair w R = 1+(‖w.1‖*R)^2 := by
  apply (sq_eq_sq₀ (axis_nonneg ..) (by positivity)).mp
  rw [axis_sq,mul_pow,mul_pow,Complex.sq_norm,Complex.normSq_apply,h]
  ring

theorem axis_formula (e : Exact w) (hz : z.re = 0) :
    ‖factor w z‖^2 = axisPair w ‖z‖ ^ mult w := by
  rcases w with ⟨x,_|_⟩
  · rw [axis_real (e rfl)]
    simp [factor,mult,Excitation.norm_one_add_sq,Complex.mul_re,hz,show x.im = 0 from e rfl]
  change ‖(1+x*z)*(1+conj x*z)‖^2 = axisPair (x,true) ‖z‖ ^ 2
  rw [axis_sq,norm_mul,mul_pow,Excitation.norm_one_add_sq,Excitation.norm_one_add_sq]
  simp only [Complex.mul_re,hz,Complex.conj_re,Complex.conj_im,norm_mul,Complex.norm_conj,
    mul_pow,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem axis_pos (e : Exact w) (hz : z.re = 0) (ne : factor w z ≠ 0) :
    0 < axisPair w ‖z‖ := by
  apply lt_of_le_of_ne (axis_nonneg ..)
  intro eq
  have h := pow_pos (norm_pos_iff.mpr ne) 2
  rw [axis_formula e hz,← eq,zero_pow (show mult w ≠ 0 by unfold mult; split <;> decide)] at h
  exact lt_irrefl _ h

theorem axis_log (e : Exact w) (hz : z.re = 0) :
    2 * log ‖factor w z‖ = mult w * log (axisPair w ‖z‖) := by
  rw [← log_pow,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,← log_pow,axis_formula e hz]

theorem Valid.block_ne (v : Valid true L) (hz : z ∈ half) : blockProd L z ≠ 0 :=
  right_ne_zero_of_mul (v.closed_ne 0 hz)

theorem exact_push (e : Exact w) (s : ℝ) : Exact (pushReal s w) := by
  intro h
  simp [pushReal,e h]

theorem Valid.push_ne (v : Valid true L) (hs : 0 ≤ s) (hz : z ∈ half) (j : ℕ) :
    factor (pushReal s (L j)) z ≠ 0 := by
  rcases hs.eq_or_lt with rfl|p
  · simpa [pushReal] using v.ne_factor hz j
  exact (v.pushed p j).ne hz

theorem Valid.retained_ne (v : Valid true L) (r : ℝ) (hs : 0 ≤ s) (hz : z ∈ half) :
    retained L r s z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => v.push_ne hs hz j

theorem log_retained (v : Valid true L) (r : ℝ) (hs : 0 ≤ s) (hz : z.re = 0) :
    2 * log ‖retained L r s z‖ =
    ∑ j ∈ cut L r, mult (L j) * log (axisPair (pushReal s (L j)) ‖z‖) := by
  rw [retained,norm_prod,log_prod (fun j _ => norm_ne_zero_iff.mpr (v.push_ne hs hz.ge j)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => axis_log (exact_push (v.exact j) s) hz

theorem log_blocks (v : Valid true L) (hz : z.re = 0) :
    HasSum (fun j => mult (L j) * log (axisPair (L j) ‖z‖)) (2 * log ‖blockProd L z‖) := by
  have h := log_prod_sum (v.multi z) (v.ne_factor hz.ge) (v.block_ne hz.ge)
  simp_rw [← fun j => axis_log (v.exact j) hz]
  exact h.mul_left 2

end Pricing
