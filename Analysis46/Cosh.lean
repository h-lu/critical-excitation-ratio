module

public import Analysis46.Damping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {x : ℂ}

def lattice (j : ℕ) := π * ((j:ℝ)+1/2)
def coshTerm (x : ℂ) (j : ℕ) := 1 + x^2 / (lattice j:ℂ)^2
def sinhTerm (x : ℂ) (j : ℕ) := 1 + x^2 / ((π:ℂ)*((j:ℂ)+1))^2

theorem lattice_pos (j : ℕ) : 0 < lattice j := by unfold lattice; positivity

theorem sinh_limit (x : ℂ) :
    Tendsto (fun n => x * ∏ j ∈ Finset.range n, sinhTerm x j) atTop (𝓝 (Complex.sinh x)) := by
  have b := Complex.tendsto_euler_sin_prod (x*Complex.I/(π:ℂ))
  have p : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [mul_div_cancel₀ _ p,Complex.sin_mul_I] at b
  have h := b.div_const Complex.I
  rw [mul_div_cancel_right₀ _ Complex.I_ne_zero] at h
  apply h.congr
  intro n
  rw [mul_div_right_comm,mul_div_cancel_right₀ _ Complex.I_ne_zero]
  apply congrArg (x * ·)
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [sinhTerm,div_pow,mul_pow,Complex.I_sq,mul_pow,div_div]
  ring

theorem double_sinhTerm (x : ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range (2*n), sinhTerm (2*x) j) =
    (∏ j ∈ Finset.range n, sinhTerm x j) * (∏ j ∈ Finset.range n, coshTerm x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : sinhTerm (2*x) (2*n) = coshTerm x n := by
      unfold sinhTerm coshTerm lattice
      push_cast
      rw [show (π:ℂ)*(2*(n:ℂ)+1) = 2 * (π*((n:ℂ)+1/2)) by ring,mul_pow,mul_pow,
        mul_div_mul_left _ _ (by norm_num : (2:ℂ)^2 ≠ 0)]
    have eq' : sinhTerm (2*x) (2*n+1) = sinhTerm x n := by
      unfold sinhTerm
      push_cast
      rw [show (π:ℂ)*(2*(n:ℂ)+1+1) = 2 * (π*((n:ℂ)+1)) by ring,mul_pow,mul_pow,
        mul_div_mul_left _ _ (by norm_num : (2:ℂ)^2 ≠ 0)]
    rw [Nat.mul_succ,Finset.prod_range_succ,Finset.prod_range_succ,ih,eq,eq',
      Finset.prod_range_succ,Finset.prod_range_succ]
    ring

theorem sinh_nonzero (hx : 0 < x.re) : Complex.sinh x ≠ 0 := by
  rw [Complex.sinh]
  apply div_ne_zero _ (by norm_num)
  apply sub_ne_zero.mpr
  intro e
  have ne := congrArg norm e
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Real.exp_eq_exp] at ne
  linarith

theorem cosh_limit (hx : 0 < x.re) :
    Tendsto (fun n => ∏ j ∈ Finset.range n, coshTerm x j) atTop (𝓝 (Complex.cosh x)) := by
  have top : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have den := (sinh_limit x).const_mul 2
  have ne := mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (sinh_nonzero hx)
  have b := ((sinh_limit (2*x)).comp top).div den ne
  rw [Complex.sinh_two_mul,mul_div_cancel_left₀ _ ne] at b
  apply b.congr'
  filter_upwards [den.eventually_ne ne] with n nn
  simp only [Pi.div_apply,Function.comp_apply,double_sinhTerm]
  rw [← mul_assoc, mul_assoc (2:ℂ) x,mul_div_cancel_left₀ _ nn]

end Pricing
