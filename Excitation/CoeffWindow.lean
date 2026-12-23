module

public import Excitation.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric Real
namespace Excitation

variable {poly : ℂ[X]} {dim : ℕ} {point : ℂ} {radius bound : ℝ}

def CoeffWindow (radius bound : ℝ) (poly : ℂ[X]) : Prop :=
  ∀ idx : ℕ, ‖poly.coeff idx‖ * (4 * radius) ^ idx ≤ bound

theorem poly_sample (poly : ℂ[X]) (idx : ℕ) : sample (valueOf poly) idx = poly.coeff idx := by
  induction idx generalizing poly with
  | zero =>
    simp only [sample, pow_zero, one_mul]
    exact (disk_mean poly.differentiable.differentiableOn).trans (coeff_zero_eq_eval_zero _).symm
  | succ idx ih =>
    have recu (freq : ℂ) (_ : freq ∈ rim) :
        valueOf poly freq = poly.coeff 0 + (1 : ℂ) * freq * valueOf poly.divX freq := by
      have eq := congrArg (eval freq) (X_mul_divX_add poly)
      rw [eval_add, eval_mul, eval_X, eval_C] at eq
      rw [one_mul, add_comm]
      exact eq.symm
    rw [sample_succ (next := valueOf poly.divX) poly.divX.continuous.continuousOn recu, one_mul, ih, coeff_divX]

theorem coeff_bound (bounded : ∀ freq ∈ rim, ‖poly.eval freq‖ ≤ bound) (idx : ℕ) :
    ‖poly.coeff idx‖ ≤ bound := by
  rw [← poly_sample, sample]
  refine norm_circleAverage_le_circleAverage_norm.trans (average_le ?_ ?_)
  · exact ((invpow_cont idx).mul poly.continuous.continuousOn).norm
  · intro freq member
    rw [norm_mul, norm_pow, norm_inv, rim_norm member, inv_one, one_pow, one_mul]
    exact bounded freq member

theorem coeff_window (pos : 0 ≤ radius)
    (bounded : ∀ point : ℂ, ‖point‖ ≤ 4 * radius → ‖poly.eval point‖ ≤ bound) :
    CoeffWindow radius bound poly := by
  have edge (freq : ℂ) (member : freq ∈ rim) :
      ‖(stretch poly (4 * radius)).eval freq‖ ≤ bound := by
    rw [stretch_eval]
    apply bounded
    rw [norm_mul, rim_norm member, mul_one, Complex.norm_of_nonneg (by positivity : 0 ≤ 4 * radius)]
  intro idx
  have cost := coeff_bound edge idx
  rwa [stretch_coeff, norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ 4 * radius)] at cost

theorem CoeffWindow.reduction (window : CoeffWindow radius bound poly)
    (positive : 0 < dim) (pos : 0 ≤ radius) (degree : poly.natDegree ≤ dim + 1) :
    CoeffWindow radius bound (Excitation.reduction dim poly) := by
  intro idx
  rw [reduction_coeff, norm_mul]
  refine le_trans ?_ (window idx)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_or_gt idx (dim + 1) with le | high
  · have range := correctionFactor_mem positive le
    rw [Complex.norm_of_nonneg range.1]
    exact mul_le_of_le_one_right (norm_nonneg _) range.2
  · rw [coeff_eq_zero_of_natDegree_lt (degree.trans_lt high), norm_zero, zero_mul]

theorem square_index_le (idx : ℕ) : (idx : ℝ) ^ 2 ≤ 4 * 2 ^ idx := by
  induction idx with
  | zero => norm_num
  | succ idx ih =>
    by_cases low : idx < 3
    · interval_cases idx <;> norm_num
    have high : (3 : ℝ) ≤ idx := by exact_mod_cast (not_lt.mp low)
    rw [Nat.cast_succ, pow_succ (2 : ℝ) idx]
    nlinarith

theorem halves_sum (len : ℕ) : (∑ idx ∈ Finset.range len, (1 / 2 : ℝ) ^ idx) ≤ 2 := by
  have eq : (∑ idx ∈ Finset.range len, (1 / 2 : ℝ) ^ idx) = 2 * (1 - (1 / 2 : ℝ) ^ len) := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    ring
  rw [eq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) len]

theorem CoeffWindow.term (window : CoeffWindow radius bound poly) (pos : 0 < dim)
    (inside : ‖point‖ ≤ radius) {idx : ℕ} (le : idx ≤ dim + 1) :
    ‖(Excitation.reduction dim poly).coeff idx * point ^ idx - poly.coeff idx * point ^ idx‖ ≤
      4 * bound / ((dim + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ idx := by
  have nonneg := (norm_nonneg _).trans inside
  have factor := correctionFactor_mem pos le
  rw [reduction_coeff, ← sub_mul, ← mul_sub_one, norm_mul, norm_mul, norm_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr factor.2), neg_sub]
  calc
    _ ≤ ‖poly.coeff idx‖ * ((4 * 2 ^ idx) / ((dim + 1 : ℕ) : ℝ) ^ 2) * radius ^ idx := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((correctionFactor_gap pos le).trans
        (div_le_div_of_nonneg_right (square_index_le idx) (sq_nonneg _))) (norm_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) inside _) (by positivity) (by positivity)
    _ = 4 * (‖poly.coeff idx‖ * (4 * radius) ^ idx) / ((dim + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ idx := by
      rw [show (2 : ℝ) ^ idx = (4 : ℝ) ^ idx * (1 / 2 : ℝ) ^ idx by rw [← mul_pow]; norm_num,
        mul_pow]
      ring
    _ ≤ _ := by gcongr; exact window idx

theorem CoeffWindow.error (window : CoeffWindow radius bound poly)
    (pos : 0 < dim) (nonneg : 0 ≤ bound) (degree : poly.natDegree ≤ dim + 1)
    (inside : ‖point‖ ≤ radius) :
    ‖(Excitation.reduction dim poly).eval point - poly.eval point‖ ≤
      8 * bound / ((dim + 1 : ℕ) : ℝ) ^ 2 := by
  have small : (Excitation.reduction dim poly).natDegree ≤ dim := by
    rw [Excitation.reduction, stretch, natDegree_comp]
    exact (Nat.mul_le_mul (deflate_degree (Nat.succ_pos _) degree)
      ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans (by simp)
  rw [eval_eq_sum_range' (show (Excitation.reduction dim poly).natDegree < dim + 2 by omega),
    eval_eq_sum_range' (show poly.natDegree < dim + 2 by omega), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun idx member =>
    window.term pos inside (show idx ≤ dim + 1 from Nat.le_of_lt_succ
      (Finset.mem_range.mp member)))).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (halves_sum _) (by positivity)).trans_eq (by ring)

theorem telescoping_cost {start : ℕ} (pos : 0 < dim) (nonneg : 0 ≤ bound) :
    (8 * bound / start - 8 * bound / dim) + 8 * bound / ((dim + 1 : ℕ) : ℝ) ^ 2 ≤
      8 * bound / start - 8 * bound / ((dim + 1 : ℕ) : ℝ) := by
  have low : 0 < (dim : ℝ) := by exact_mod_cast pos
  have le : 8 * bound / ((dim + 1 : ℕ) : ℝ) ^ 2 ≤
      8 * bound / dim - 8 * bound / ((dim + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    linarith
  linarith

theorem reduce_to {target : ℕ} {total cap : ℝ} (positive : 0 < target) (le : target ≤ dim)
    (pos : 0 ≤ total) (rad : 0 ≤ radius) (nonneg : 0 ≤ bound)
    (valid : Shield dim (total / dim) cap poly) (window : CoeffWindow radius bound poly) :
    ∃ next : ℂ[X], Shield target (total / target) cap next ∧
      ∀ point : ℂ, ‖point‖ ≤ radius →
        ‖next.eval point - poly.eval point‖ ≤ 8 * bound / target - 8 * bound / dim := by
  induction dim, le using Nat.le_induction generalizing poly with
  | base => exact ⟨poly, valid, fun _ _ => by simp⟩
  | succ dim le ih =>
    have first := positive.trans_le le
    obtain ⟨next, final, error⟩ := ih (valid.reduction pos) (window.reduction first rad valid.degree)
    refine ⟨next, final, fun point inside => ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((reduction dim poly).eval point) _).trans
      ((add_le_add (error point inside) (window.error first nonneg valid.degree inside)).trans
        (telescoping_cost first nonneg))

end Excitation
