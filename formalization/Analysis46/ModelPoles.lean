module

public import Analysis46.Cosh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {a b : ℝ} {z : ℂ}

def model (b : ℝ) (j : ℕ) : Block := (mu b j,true)

theorem mu_eq (b : ℝ) (j : ℕ) : mu b j = b / (1 - Complex.I * lattice j) := by
  simp [mu,lattice,mul_assoc]

theorem lattice_sq (r : ℝ) : Complex.normSq (1-Complex.I*r) = 1+r^2 := by
  simp [Complex.normSq_apply,sq]

theorem mu_re (b : ℝ) (j : ℕ) : (mu b j).re = b / (1+lattice j^2) := by
  rw [mu_eq,Complex.div_re,lattice_sq]
  simp

theorem mu_sq (b : ℝ) (j : ℕ) : ‖mu b j‖^2 = b^2 / (1+lattice j^2) := by
  rw [mu_eq,Complex.sq_norm,Complex.normSq_div,lattice_sq,Complex.normSq_ofReal,sq b]

theorem mu_circle (b : ℝ) (j : ℕ) : b * (mu b j).re = ‖mu b j‖^2 := by
  rw [mu_re,mu_sq,sq b,mul_div_assoc]

theorem summable_chart_lattice : Summable (fun j => chart (lattice j)) := by
  have v : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have p := pi_pos
  apply (v.mul_left (4/π^2)).of_nonneg_of_le (fun _ => (chart_pos _).le)
  intro j
  unfold chart lattice
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg π) (show
    0 ≤ 4*((j:ℝ)+1/2)^2-((j:ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) j])]

theorem model_valid (hb : 0 ≤ b) : Valid true (model b) := by
  constructor
  · intro j
    rcases hb.eq_or_lt with rfl|hp
    · simp [model,mu]
    exact ⟨⟨(mu_pos hp _).le,fun _ _ => mu_pos hp _⟩,by simp [model]⟩
  apply (summable_chart_lattice.mul_left (b+b^2)).congr
  intro j
  simp only [model,mu_re,mu_sq,chart,add_mul,div_eq_mul_inv]

theorem cosh_one_ne : Complex.cosh 1 ≠ 0 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_cosh]
  exact Complex.ofReal_ne_zero.mpr (cosh_pos _).ne'

theorem model_term (b : ℝ) (z : ℂ) (j : ℕ) :
    factor (model b j) z = coshTerm (1+b*z) j / coshTerm 1 j := by
  have c : Exact (model b j) := by simp [model,Exact]
  have hn : (lattice j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lattice_pos _).ne'
  have h : 1+(lattice j:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1+lattice j^2).ne'
  rw [c.factor_eq]
  simp only [mass,model,mult,squareMass,ite_true,mu_sq,mu_re,coshTerm]
  push_cast
  have eq (x : ℂ) : 1 + x^2/(lattice j:ℂ)^2 =
      ((lattice j:ℂ)^2+x^2)/(lattice j:ℂ)^2 := by field_simp
  rw [eq,eq,div_div_div_cancel_right₀ (pow_ne_zero 2 hn),one_pow,add_comm ((lattice j:ℂ)^2) 1]
  field_simp
  ring

theorem model_cosh (hb : 0 ≤ b) (hz : z ∈ half) :
    blockProd (model b) z = Complex.cosh (1+b*z)/Complex.cosh 1 := by
  have p : 0 < (1+b*z).re := by
    rw [Complex.add_re,Complex.one_re,Complex.re_ofReal_mul]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb hz)
  have lim := (cosh_limit p).div (cosh_limit (x := 1) zero_lt_one) cosh_one_ne
  refine tendsto_nhds_unique ((model_valid hb).multi z).hasProd.tendsto_prod_nat (lim.congr ?_)
  intro n
  simp only [Pi.div_apply,model_term,Finset.prod_div_distrib]

theorem model_twin (a : ℝ) (hb : 0 ≤ b) (hz : z ∈ half) :
    product a (model b) z = twin a b z := by
  rw [twin_cosh,← model_cosh hb hz]
  rfl

end Pricing
