module

public import Analysis46.Imaginary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {w : Block} {R r s b u x B : ℝ} {z : ℂ}

def clipped (B u x : ℝ) := if 1 ≤ x then score B u x else 0
def surcharge (B b : ℝ) := (2/b)*(1+(exp B)⁻¹)

theorem clipped_bounds (hu : u ∈ unitRange) (B : ℝ) {x : ℝ} (hx0 : 0 ≤ x) :
    |x^2-u^2| ≤ exp (clipped B u x) ∧
    x^2 ≤ (1+(exp B)⁻¹)*exp (clipped B u x) := by
  have u2 : u^2 ≤ 1 := pow_le_one₀ hu.1 hu.2
  unfold clipped
  split
  next hx =>
    have x1 := one_le_pow₀ hx (n := 2)
    rw [score,exp_log ((exp_pos _).trans_le (le_max_left ..)),
      abs_of_nonneg (sub_nonneg.mpr (u2.trans x1))]
    have le := le_max_right (exp B) (x^2-u^2)
    refine ⟨le,?_⟩
    have aux := mul_le_mul_of_nonneg_left (le_max_left (exp B) (x^2-u^2))
      (inv_nonneg.mpr (exp_pos B).le)
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at aux
    linarith
  next hx =>
    rw [exp_zero,mul_one]
    refine ⟨?_,(pow_le_one₀ hx0 (not_le.mp hx).le).trans
      (le_add_of_nonneg_right (by positivity))⟩
    rw [abs_le]
    exact ⟨by linarith [sq_nonneg x],by nlinarith [pow_le_one₀ (n := 2) hx0 (not_le.mp hx).le,sq_nonneg u]⟩

theorem inner_upper (hb : 0 < b) (hr : 0 < r) (hp : 0 < R) (big : 1 ≤ r*R)
    (B : ℝ) (j : ℕ) :
    log (axisPair (model b j) R) ≤
      log ((r*R)^2) + clipped B ((r*R)⁻¹) (‖mu b j‖/r) + surcharge B b*r := by
  have pr := mul_pos hr hp
  have hu : (r*R)⁻¹ ∈ unitRange := ⟨by positivity,inv_le_one_of_one_le₀ big⟩
  let v := clipped B ((r*R)⁻¹) (‖mu b j‖/r)
  have bd := clipped_bounds hu B (by positivity : 0 ≤ ‖mu b j‖/r)
  have hi : |1-(‖mu b j‖*R)^2| ≤ (r*R)^2 * exp v := by
    rw [abs_sub_comm,show (‖mu b j‖*R)^2-1 =
      (r*R)^2*((‖mu b j‖/r)^2-((r*R)⁻¹)^2) by field_simp,abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left bd.1 (sq_nonneg _)
  have re : 2 * (mu b j).re * R ≤ (r*R)^2 * exp v * (surcharge B b*r) := by
    have le : 2*(mu b j).re*R = (2/b*r*(r*R)) * (‖mu b j‖/r)^2 := by
      field_simp; linarith [mu_circle b j]
    rw [le,surcharge]
    refine (mul_le_mul_of_nonneg_left bd.2 (by positivity)).trans ?_
    refine (le_mul_of_one_le_right (by positivity) big).trans_eq (by ring)
  have ax : 0 < axisPair (model b j) R := by
    apply sqrt_pos.mpr
    have q : 0 < (model b j).1.re := mu_pos hb j
    positivity
  apply (log_le_iff_le_exp ax).mpr
  rw [exp_add,exp_add,exp_log (by positivity : 0 < (r*R)^2)]
  exact (axis_upper (w := model b j) (mu_pos hb j).le hp.le).trans
    ((add_le_add hi re).trans ((by ring :
      (r*R)^2 * exp v + (r*R)^2 * exp v * (surcharge B b*r) =
        (r*R)^2 * exp v * (surcharge B b*r+1)).trans_le
        (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))))

theorem push_norm_sq (hw : 0 ≤ w.1.re) (hs : 0 ≤ s) :
    ‖w.1‖^2 + s^2 ≤ ‖(pushReal s w).1‖^2 := by
  simp only [pushReal,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  nlinarith

theorem inner_lower (hw : 0 ≤ w.1.re) (hr : 0 < r) (hp : 0 < R) (big : 1 ≤ r*R)
    (hi : r ≤ ‖w.1‖) (hs : 0 < s) :
    log ((r*R)^2) + score (log (s^2)) ((r*R)⁻¹) (‖w.1‖/r) ≤
      log (axisPair (pushReal (s*r) w) R) := by
  have p := mul_pos hr hp
  have e : 0 ≤ (‖w.1‖/r)^2 - ((r*R)⁻¹)^2 :=
    sub_nonneg.mpr ((pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ big)).trans
      (one_le_pow₀ ((one_le_div hr).mpr hi)))
  rw [score,exp_log (by positivity : 0 < s^2),
    ← log_mul (by positivity : (r*R)^2 ≠ 0) (by positivity)]
  apply log_le_log (by positivity)
  refine (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right e)
    (le_add_of_nonneg_left (sq_nonneg s))) (sq_nonneg _)).trans ?_
  refine le_trans ?_ ((neg_le_abs _).trans (axis_lower _ _))
  rw [show (r*R)^2 * (s^2 + ((‖w.1‖/r)^2 - ((r*R)⁻¹)^2)) =
    (‖w.1‖^2+(s*r)^2)*R^2-1 by field_simp; ring,mul_pow]
  linarith [mul_le_mul_of_nonneg_right (push_norm_sq hw (mul_pos hs hr).le) (sq_nonneg R)]

end Pricing
