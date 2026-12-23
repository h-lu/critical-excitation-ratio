module

public import Analysis46.RawShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {x a D : ℝ} {b : Bool} {L : ℕ → Block} {f : ℂ → ℂ} {p : ℕ}

theorem Valid.ray_product (h : Valid b L) (a : ℝ) (hx : 0 < x) :
    (‖product a L x‖ : ℂ) = product a L x := by
  let P (s : Finset ℕ) : ℂ := Complex.exp (a * (x:ℂ)) * ∏ j ∈ s, factor (L j) x
  have l : Tendsto P atTop (𝓝 (product a L x)) :=
    ((h.multi x).hasProd).const_mul (Complex.exp (a * (x:ℂ)))
  apply tendsto_nhds_unique l.norm.ofReal (l.congr' ?_)
  refine Eventually.of_forall fun s => ?_
  let F (j : ℕ) := 1 + Pricing.mass (L j)*x + squareMass (L j)*x^2
  have hf (j : ℕ) : 0 ≤ F j := by
    have nonnegative := mass_nonneg (h.re j)
    have := (squareMass_mem (L j)).1
    unfold F
    positivity
  have eq : P s = ((Real.exp (a*x) * ∏ j ∈ s, F j : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_prod]
    apply congrArg (Complex.exp (a * (x:ℂ)) * ·)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [(h.exact j).factor_eq,F,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
      Complex.ofReal_pow]
  change P s = (‖P s‖ : ℂ)
  rw [eq,Complex.norm_real,Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => hf j))]

theorem Represents.ray (r : Represents f p a L) (hx : 0 < x) :
    (‖f x‖ : ℂ) = f x := by
  rw [r.2.2.2,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hx.le,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,r.2.2.1.ray_product _ hx]
  rw [← Complex.ofReal_one,r.2.2.1.ray_product _ zero_lt_one]

theorem Represents.positive (r : Represents f p a L) (hx : 0 < x) :
    0 < (f x).re ∧ (f x).im = 0 := by
  rw [← r.ray hx,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨norm_pos_iff.mpr (r.ne hx),rfl⟩

theorem Represents.type_iff (r : Represents f p a L) : RealType f D ↔ TypeLimit f D := by
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← r.ray hx,Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

end Pricing
