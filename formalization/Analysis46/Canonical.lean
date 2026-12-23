module

public import Analysis46.Entire
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation
variable {w : Block} {z : ℂ} {C R : ℝ} {b : Bool} {L : ℕ → Block}

def canonical (w : Block) (z : ℂ) := factor w z * Complex.exp (-(mass w*z))
def canonBound (C R : ℝ) := (R^2+(2*R)^2*exp (2*C*R))*exp (2*C*R)

theorem exp_err (x : ℂ) :
    ‖Complex.exp x - (1+x)‖ ≤ ‖x‖^2 * exp ‖x‖ := by
  simpa [Finset.sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp x 2

theorem canon_pos (C R : ℝ) : 0 ≤ canonBound C R := by unfold canonBound; positivity

theorem Exact.canonical_le (e : Exact w) (hc : ‖w.1‖ ≤ C) (hr : ‖z‖ ≤ R) :
    ‖canonical w z - 1‖ ≤ ‖w.1‖^2 * canonBound C R := by
  let x : ℂ := mass w*z
  let y : ℂ := squareMass w * z^2
  have rp := (norm_nonneg _).trans hr
  have mx : ‖x‖ ≤ ‖w.1‖ * (2*R) := by
    unfold x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mass_bound _) hr (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have b : ‖x‖ ≤ 2*C*R := mx.trans ((mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 2*R)).trans_eq (by ring))
  have my : ‖y‖ ≤ ‖w.1‖^2 * R^2 := by
    unfold y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (squareMass_mem _).1,norm_pow]
    exact mul_le_mul (squareMass_mem _).2 (pow_le_pow_left₀ (norm_nonneg _) hr 2)
      (sq_nonneg _) (sq_nonneg _)
  have eq : canonical w z - 1 =
      (y - (Complex.exp x - (1+x))) * Complex.exp (-x) := by
    rw [Pricing.canonical,e.factor_eq,sub_mul,sub_mul,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    change (1+x+y)*Complex.exp (-x)-1 = _
    ring
  rw [eq,norm_mul]
  have t := (exp_err x).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) mx 2)
    (exp_le_exp.mpr b) (exp_pos _).le (sq_nonneg _))
  have t' := (Complex.norm_exp_le_exp_norm (-x)).trans
    (exp_le_exp.mpr (show ‖-x‖ ≤ 2*C*R by rwa [norm_neg]))
  exact (mul_le_mul ((norm_sub_le ..).trans (add_le_add my t)) t'
    (norm_nonneg _) (by positivity)).trans_eq (by unfold canonBound; ring)

theorem d_le (j : ℕ) : d j ≤ 1 := by
  rw [d,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.succ_pos j

theorem d_sq : Summable (fun j => (d j)^2) := by
  simpa [d,div_pow] using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))

def totalMass (L : ℕ → Block) := ∑' j, mass (L j)

theorem exp_mass (v : Valid b L) (z : ℂ) :
    HasProd (fun j => Complex.exp (-(mass (L j)*z))) (Complex.exp (-(totalMass L*z))) := by
  have h : HasSum (fun j => (mass (L j):ℂ)) (totalMass L:ℂ) := by
    simpa only [HasSum,Complex.ofReal_sum,totalMass] using v.mass.hasSum.ofReal
  exact (h.mul_right z).neg.cexp

theorem canon_value (v : Valid b L) (z : ℂ) :
    ∏' j, canonical (L j) z = (∏' j, factor (L j) z)*Complex.exp (-(totalMass L*z)) :=
  ((v.multi z).hasProd.mul (exp_mass v z)).tprod_eq

end Pricing
