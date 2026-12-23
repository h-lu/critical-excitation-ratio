module

public import Analysis46.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real
variable {L : ℕ → Block} {a D : ℝ} {p : ℕ} {f : ℂ → ℂ} {h : ℝ → ℝ} {z : ℂ}

theorem Admissible.entire (g : Admissible f h) : Differentiable ℂ f := by
  obtain ⟨a,L,_,v,e⟩ := g.1
  rw [e]
  exact v.entire a

theorem Admissible.ne (g : Admissible f h) (hz : z ∈ half) : f z ≠ 0 := by
  obtain ⟨a,L,_,v,e⟩ := g.1
  rw [e]
  exact v.closed_ne a hz

theorem Admissible.zero (g : Admissible f h) : f 0 = 1 := by
  obtain ⟨a,L,_,_,e⟩ := g.1
  rw [e,product_zero]

theorem Admissible.lower (g : Admissible f h) : Lower f 2 := by
  obtain ⟨K,b⟩ := g.2.2
  have le := b 0 (by simp)
  simp only [g.zero,inv_one,norm_one,norm_zero,Complex.zero_re,mul_zero,exp_zero,
    add_zero,one_pow,mul_one] at le
  have kp := zero_lt_one.trans_le le
  refine ⟨4*K,by positivity,fun z hz => ?_⟩
  have bound := b z hz.le
  have np := norm_pos_iff.mpr (g.ne hz.le)
  rw [norm_inv,inv_le_iff_one_le_mul₀ np,neg_mul,exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,
    one_le_div (exp_pos _)] at bound
  have comp : (1+‖z‖)^2 ≤ 4*‖1+z‖^2 := by
    rw [norm_one_add_sq]
    nlinarith [sq_nonneg (‖z‖ - 1)]
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left comp kp.le).trans_eq (by ring)

theorem Admissible.type (g : Admissible f h) :
    ∃ D, 2 ≤ D ∧ TypeLimit f D := g.lower.type (by norm_num) g.entire

theorem Represents.typeProduct (r : Represents f p a L) (t : TypeLimit f D) :
    TypeLimit (product a L) D := by
  have v := r.2.2.1
  have q := v.open_ne a (show 0 < (1:ℂ).re from zero_lt_one)
  have lim : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have c : Tendsto (fun x : ℝ => log ‖product a L 1‖ / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have l := (t.sub (lim.const_mul (p:ℝ))).add c
  rw [mul_zero,sub_zero,add_zero] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have u := Complex.ofReal_ne_zero.mpr hx.ne'
  have j := v.open_ne a (show 0 < (x:ℂ).re from hx)
  rw [r.2.2.2,norm_div,norm_mul,
    log_div (mul_ne_zero (norm_ne_zero_iff.mpr (pow_ne_zero p u)) (norm_ne_zero_iff.mpr j))
      (norm_ne_zero_iff.mpr q),log_mul (norm_ne_zero_iff.mpr (pow_ne_zero p u))
        (norm_ne_zero_iff.mpr j),norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.le,log_pow]
  ring

theorem exists_near : ∃ (k : ∀ m, Gain m) (c : ℕ → ℝ), NearOptimal id k c := by
  choose k hk using fun m => price_approach m (lt_add_of_pos_right _ (d_pos m))
  exact ⟨k,fun m => price m + d m,tendsto_id,
    by simpa using price_limit.add d_zero,Eventually.of_forall hk⟩

theorem exists_candidate :
    ∃ (D : ℕ → ℕ) (k : ∀ i, Gain (D i)) (c : ℕ → ℝ) (f : ℂ → ℂ),
      NearOptimal D k c ∧ DiskLimit D k f := by
  obtain ⟨k,c,seq⟩ := exists_near
  obtain ⟨φ,f,mono,_,lim⟩ := seq.precompact
  exact ⟨id ∘ φ,fun i => k (φ i),c ∘ φ,f,seq.subseq mono,lim⟩

end Pricing
