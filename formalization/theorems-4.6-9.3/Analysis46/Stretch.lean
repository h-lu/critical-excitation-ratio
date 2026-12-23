module

public import Analysis46.Replace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a R D : ℝ} {f : ℂ → ℂ} {h : ℝ → ℝ}

def stretch (R : ℝ) (f : ℂ → ℂ) (z : ℂ) := f (R*z)
def scaleList (R : ℝ) (L : ℕ → Block) (j : ℕ) : Block := (R*(L j).1,(L j).2)

theorem Valid.scaleList (v : Valid true L) (p : 0 < R) :
    Valid true (Pricing.scaleList R L) := by
  constructor
  · intro j
    refine ⟨⟨?_,fun _ ne => ?_⟩,?_⟩
    · rw [Pricing.scaleList,Complex.re_ofReal_mul]
      exact mul_nonneg p.le (v.re j)
    · rw [Pricing.scaleList,Complex.re_ofReal_mul]
      exact mul_pos p ((v.1 j).1.2 rfl (right_ne_zero_of_mul ne))
    intro q
    rw [Pricing.scaleList,Complex.im_ofReal_mul,v.exact j q,mul_zero]
  refine ((v.real_sum.mul_left R).add (v.squares.mul_left (R^2))).congr fun j => ?_
  simp only [Pricing.scaleList,Complex.re_ofReal_mul,norm_mul,Complex.norm_of_nonneg p.le,mul_pow]

theorem stretch_prod (R a : ℝ) (L : ℕ → Block) :
    stretch R (product a L) = product (R*a) (scaleList R L) := by
  funext z
  rw [stretch,product,product,Complex.ofReal_mul,mul_comm (R:ℂ) (a:ℂ),mul_assoc]
  apply congrArg (Complex.exp (a*(R*z)) * ·)
  refine tprod_congr (fun j => ?_)
  simp only [factor,scaleList,map_mul,Complex.conj_ofReal,mul_assoc,mul_left_comm (R:ℂ)]

theorem TypeLimit.stretch (t : TypeLimit f D) (p : 0 < R) :
    TypeLimit (Pricing.stretch R f) (R*D) := by
  have top := (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop).const_mul_atTop p
  apply ((Tendsto.comp t top).const_mul R).congr
  intro x
  simp only [Function.comp_apply,id_eq,Pricing.stretch,Complex.ofReal_mul]
  rw [div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ p.ne']

theorem Inverse.stretch (i : Inverse f h) (p : 0 < R) :
    Inverse (Pricing.stretch R f) (dilate R h) := by
  refine ⟨i.1.dilate p,fun z hz => ?_⟩
  have l : 0 < (z/R).re := by rw [Complex.div_ofReal_re]; exact div_pos hz p
  rw [laplace_dilate h p,i.2 _ l,inv_div,Pricing.stretch,div_eq_mul_inv]

theorem Admissible.stretch_bound (g : Admissible f h) (p : 0 < R)
    (t : TypeLimit f D) (large : 2 ≤ R*D) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ half, ‖(stretch R f z)⁻¹‖ ≤ K * (1+‖z‖)^2 * exp (-2*z.re) := by
  have l := (g.lower.weaken (by norm_num : (0:ℝ) ≤ 2)).improve g.entire t
  obtain ⟨K,b⟩ := l.inverse g.entire.continuous
  have one := b 0 (by simp [half])
  simp only [g.zero,inv_one,norm_one,norm_zero,add_zero,one_pow,mul_one,Complex.zero_re,
    mul_zero,exp_zero] at one
  have kp := zero_lt_one.trans_le one
  refine ⟨K*(1+R)^2,by positivity,fun z hz => ?_⟩
  have hi : (R:ℂ)*z ∈ half := by
    rw [half,mem_ofPred,Complex.re_ofReal_mul]
    exact mul_nonneg p.le hz
  refine (b _ hi).trans ?_
  rw [Complex.re_ofReal_mul,norm_mul,Complex.norm_of_nonneg p.le,mul_assoc K ((1+R)^2) _,← mul_pow]
  apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_nonneg z]) 2) kp.le
  linarith only [mul_le_mul_of_nonneg_right large (show 0 ≤ z.re from hz)]

theorem Admissible.dilated (g : Admissible f h) (p : 0 < R)
    (e : f = product a L) (v : Valid true L) (t : TypeLimit f D) (high : 1 ≤ R*a)
    (large : 2 ≤ R*D) : Admissible (stretch R f) (dilate R h) := by
  obtain ⟨K,_,b⟩ := g.stretch_bound p t large
  exact ⟨⟨_,_,high,v.scaleList p,e ▸ stretch_prod ..⟩,g.2.1.stretch p,K,b⟩

theorem Admissible.strict (g : Admissible (product a L) h) (v : Valid true L)
    (t : TypeLimit (product a L) D) (ha : 1 ≤ a) (hd : 2 ≤ D) (p : 1 < R) :
    StrictPair (R*a) (R*D) (scaleList R L) (dilate R h) := by
  have rp := zero_lt_one.trans p
  have large : 2 < R*D :=
    (show 2 < R*2 by linarith).trans_le (mul_le_mul_of_nonneg_left hd rp.le)
  have high := p.trans_le (le_mul_of_one_le_right rp.le ha)
  refine ⟨high,v.scaleList rp,?_,large,?_,?_⟩
  · rw [← stretch_prod]
    exact g.2.1.stretch rp
  · rw [← stretch_prod]
    exact t.stretch rp
  rw [← stretch_prod]
  exact g.stretch_bound rp t large.le

end Pricing
