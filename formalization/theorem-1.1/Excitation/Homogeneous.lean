module

public import Excitation.CoeffWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Filter Topology
open scoped ComplexConjugate
namespace Excitation

variable {dim width : ℕ} {poly first second : ℂ[X]} {point : ℂ}

def polarPoly (dim : ℕ) (poly first second : ℂ[X]) :=
  ∑ idx ∈ Finset.range (dim + 1), C (poly.coeff idx) * first ^ (dim - idx) * second ^ idx

theorem polar_eval (degree : poly.natDegree ≤ dim) (second : ℂ[X])
    (nonzero : first.eval point ≠ 0) :
    (polarPoly dim poly first second).eval point =
      first.eval point ^ dim * poly.eval (second.eval point / first.eval point) := by
  rw [polarPoly, eval_finsetSum,
    eval_eq_sum_range' (show poly.natDegree < dim + 1 by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro idx member
  have le : idx ≤ dim := Nat.le_of_lt_succ (Finset.mem_range.mp member)
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_pow, div_pow]
  have fact := pow_sub_mul_pow (first.eval point) le
  field_simp
  linear_combination (poly.coeff idx * second.eval point ^ idx) * fact

theorem polar_degree (dim : ℕ) (poly : ℂ[X]) (small : first.natDegree ≤ width)
    (other : second.natDegree ≤ width) :
    (polarPoly dim poly first second).natDegree ≤ dim * width := by
  apply natDegree_sum_le_of_forall_le
  intro idx member
  have le : idx ≤ dim := Nat.le_of_lt_succ (Finset.mem_range.mp member)
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  refine (Nat.add_le_add ((natDegree_C_mul_le _ _).trans
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ small))) (Nat.mul_le_mul_left _ other)).trans ?_
  rw [← Nat.add_mul, Nat.sub_add_cancel le]

theorem polar_real (dim : ℕ) (real : poly.map conj = poly)
    (left : first.map conj = first) (right : second.map conj = second) :
    (polarPoly dim poly first second).map conj = polarPoly dim poly first second := by
  unfold polarPoly
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro idx _
  have eq : conj (poly.coeff idx) = poly.coeff idx := by rw [← coeff_map, real]
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_pow, eq, left, right]

theorem right_extension {left right : ℂ → ℝ}
    (hl : Continuous left) (hr : Continuous right)
    (le : ∀ point : ℂ, 0 < point.re → left point ≤ right point)
    (hp : 0 ≤ point.re) : left point ≤ right point := by
  have lim : Tendsto (fun step : ℝ => point + step) (𝓝[>] 0) (𝓝 point) := by
    have cont : Continuous (fun step : ℝ => point + step) := by fun_prop
    simpa using (cont.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply le_of_tendsto_of_tendsto ((hl.tendsto point).comp lim) ((hr.tendsto point).comp lim)
  filter_upwards [self_mem_nhdsWithin] with step member
  apply le
  rw [Complex.add_re, Complex.ofReal_re]
  exact add_pos_of_nonneg_of_pos hp member

theorem half_map {left right : ℂ} (strict : ‖right‖ < ‖left‖) :
    left + right ≠ 0 ∧ 0 < ((left - right) / (left + right)).re := by
  have nz : left + right ≠ 0 := by
    intro eq
    rw [add_eq_zero_iff_eq_neg.mp eq, norm_neg] at strict
    exact lt_irrefl _ strict
  refine ⟨nz, ?_⟩
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr nz)
  have lt := pow_lt_pow_left₀ strict (norm_nonneg _) (show 2 ≠ 0 by decide)
  simp only [Complex.sq_norm, Complex.normSq_apply] at lt
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im]
  linarith

end Excitation
