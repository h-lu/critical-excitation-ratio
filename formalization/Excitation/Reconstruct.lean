module

public import Excitation.RatioError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric
open scoped ComplexConjugate
namespace Excitation

variable {dim order : ℕ} {poly : ℂ[X]} {point freq : ℂ} {rate root cap : ℝ}
  {gain : Readout order}

def makeGain (values : Fin (order + 1) → ℝ) : Readout order :=
  ∑ idx, values idx • coordinate idx

@[simp] theorem makeGain_axis (values : Fin (order + 1) → ℝ) (idx : Fin (order + 1)) :
    makeGain values (axis idx) = values idx := by
  simp [makeGain, sum_apply, smul_apply, axis, Pi.single_apply]

theorem realize_monic (degree : poly.natDegree ≤ order + 1) (real : poly.map conj = poly)
    (top : poly.coeff (order + 1) = 1) :
    ∃ gain : Readout order, characteristic (-gain) = poly := by
  let gain := makeGain (order := order) (fun idx => (poly.coeff idx.val).re)
  refine ⟨gain, ?_⟩
  ext idx
  rcases lt_trichotomy idx (order + 1) with lt | eq | gt
  · have scalar : conj (poly.coeff idx) = poly.coeff idx := by rw [← coeff_map, real]
    have low := characteristic_low (-gain) ⟨idx, lt⟩
    simp only [gain, neg_apply, makeGain_axis, Complex.ofReal_neg, neg_neg] at low
    exact low.trans (Complex.conj_eq_iff_re.mp scalar)
  · rw [eq, characteristic_top, top]
  · rw [coeff_eq_zero_of_natDegree_lt ((characteristic_degree _).trans_lt gt),
      coeff_eq_zero_of_natDegree_lt (degree.trans_lt gt)]

def unwarp (dim : ℕ) (root : ℝ) (poly : ℂ[X]) :=
  C (poly.eval 1)⁻¹ * polarPoly dim poly (X + C ((root : ℂ) - 1)) (X + C ((root : ℂ) + 1))

theorem unwarp_top (degree : poly.natDegree ≤ dim) (nz : poly.eval 1 ≠ 0) (root : ℝ) :
    (unwarp dim root poly).coeff dim = 1 := by
  rw [unwarp, coeff_C_mul]
  refine (congrArg ((poly.eval 1)⁻¹ * ·) ?_).trans (inv_mul_cancel₀ nz)
  rw [polarPoly, finsetSum_coeff, eval_eq_sum_range' (show poly.natDegree < dim + 1 by omega)]
  apply Finset.sum_congr rfl
  intro idx member
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp member)
  have left := (monic_X_add_C ((root : ℂ) - 1)).pow (dim - idx)
  have right := (monic_X_add_C ((root : ℂ) + 1)).pow idx
  have top := (left.mul right).coeff_natDegree
  rw [natDegree_mul left.ne_zero right.ne_zero, natDegree_pow, natDegree_pow, natDegree_X_add_C,
    natDegree_X_add_C, Nat.mul_one, Nat.mul_one, Nat.sub_add_cancel le] at top
  rw [mul_assoc, coeff_C_mul, top, one_pow]

theorem unwarp_real (dim : ℕ) (root : ℝ) (real : poly.map conj = poly) :
    (unwarp dim root poly).map conj = unwarp dim root poly := by
  have identity : conj (poly.eval 1) = poly.eval 1 := by
    rw [← eval₂_at_apply, ← eval_map, real, map_one]
  rw [unwarp, Polynomial.map_mul, Polynomial.map_C, map_inv₀, identity,
    polar_real _ real (by simp) (by simp)]

theorem unwarp_degree (dim : ℕ) (root : ℝ) (poly : ℂ[X]) :
    (unwarp dim root poly).natDegree ≤ dim :=
  (natDegree_C_mul_le _ _).trans ((polar_degree dim poly
    (natDegree_X_add_C _).le (natDegree_X_add_C _).le).trans (Nat.mul_one _).le)

theorem unwarp_denom (degree : poly.natDegree ≤ order + 1)
    (identity : characteristic (-gain) = unwarp (order + 1) root poly)
    (nz : 1 - freq ≠ 0) :
    denom root gain freq =
      (1 - freq) ^ (order + 1) * poly.eval (toHalf freq) / poly.eval 1 := by
  by_cases zero : freq = 0
  · have top := characteristic_top (-gain)
    rw [identity, unwarp, coeff_C_mul] at top
    have evalNZ : poly.eval 1 ≠ 0 := by
      intro bad
      rw [bad, inv_zero, zero_mul] at top
      exact zero_ne_one top
    simp [zero, toHalf, evalNZ]
  have left : eval (freq⁻¹ - root) (X + C ((root : ℂ) - 1)) = (1 - freq) / freq := by
    rw [eval_add, eval_X, eval_C]
    field_simp
    ring
  have right : eval (freq⁻¹ - root) (X + C ((root : ℂ) + 1)) = (1 + freq) / freq := by
    rw [eval_add, eval_X, eval_C]
    field_simp
    ring
  rw [denom_characteristic _ _ zero, identity, unwarp, eval_mul, eval_C,
    polar_eval degree _ (left.trans_ne (div_ne_zero nz zero)), left, right,
    div_div_div_cancel_right₀ zero, mul_left_comm _ (poly.eval 1)⁻¹, ← mul_assoc (freq ^ (order + 1)),
    ← mul_pow, mul_div_cancel₀ _ zero, div_eq_inv_mul _ (poly.eval 1)]
  rfl

theorem visible_of_safe (large : 1 < root) (safe : Safe root gain 1) : gain (axis 0) ≠ 0 := by
  have pos : 0 < root := zero_lt_one.trans large
  have nonzero := Complex.ofReal_ne_zero.mpr pos.ne'
  have inside : (root : ℂ)⁻¹ ∈ disk := by
    rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_of_nonneg pos.le,
      inv_le_iff_one_le_mul₀ pos, one_mul]
    exact large.le
  have bound := safe _ inside
  rw [Complex.ofReal_one, one_mul, denom_characteristic _ _ (inv_ne_zero nonzero),
    inv_inv, sub_self, ← coeff_zero_eq_eval_zero] at bound
  intro zero
  have eq := characteristic_low (-gain) 0
  rw [Fin.val_zero, neg_apply, zero, neg_zero, Complex.ofReal_zero, neg_zero] at eq
  rw [eq, mul_zero] at bound
  exact bound rfl

theorem Shield.unwarp_safe (valid : Shield (order + 1) rate cap poly) (pos : 0 < rate)
    (identity : characteristic (-gain) = unwarp (order + 1) root poly) :
    Safe root gain 1 := by
  let left := fun freq : ℂ => ‖1 - freq + (rate : ℂ) * (1 + freq)‖ ^ (order + 1)
  let right := fun freq : ℂ => cap * (‖denom root gain freq‖ * ‖poly.eval 1‖)
  have one := valid.eval_ne pos.le (point := 1) (by simp)
  have interior : ball (0 : ℂ) 1 ⊆ {freq | left freq ≤ right freq} := by
    intro freq inside
    have tiny := mem_ball_zero_iff.mp inside
    have nz : 1 - freq ≠ 0 := by
      intro bad
      rw [← sub_eq_zero.mp bad, norm_one] at tiny
      exact lt_irrefl _ tiny
    have le := mul_le_mul_of_nonneg_left (valid.covers _ (toHalf_pos tiny).le)
      (pow_nonneg (norm_nonneg (1 - freq)) (order + 1))
    rw [← mul_pow, ← norm_mul, mul_add, mul_one, mul_left_comm _ (rate : ℂ), toHalf,
      mul_div_cancel₀ _ nz, mul_left_comm _ cap] at le
    change left freq ≤ cap * (‖denom root gain freq‖ * ‖poly.eval 1‖)
    rw [unwarp_denom valid.degree identity nz, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr one),
      norm_mul, norm_pow]
    exact le
  have closed := closure_minimal interior (isClosed_le
    (show Continuous left by unfold left; fun_prop)
    (show Continuous right from continuous_const.mul
      ((diff_denom root gain).continuous.norm.mul continuous_const)))
  rw [closure_ball _ one_ne_zero] at closed
  intro freq member
  rw [Complex.ofReal_one, one_mul]
  by_cases zero : 1 - freq = 0
  · rw [← sub_eq_zero.mp zero]
    have bound : left 1 ≤ right 1 := closed (by simp)
    intro bad
    unfold left right at bound
    rw [bad, norm_zero, zero_mul, mul_zero, sub_self, zero_add, one_add_one_eq_two] at bound
    exact (pow_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne')
      (by norm_num : (2 : ℂ) ≠ 0))) _).not_ge bound
  have half : 0 ≤ (toHalf freq).re := by
    rw [toHalf_re]
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp member)))
      (sq_nonneg _)
  rw [unwarp_denom valid.degree identity zero]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ zero) (valid.eval_ne pos.le half)) one

def rootAt (rate : ℝ) : ℝ := (1 + rate) / (1 - rate)

theorem rootAt_large (range : rate ∈ Ioo (0 : ℝ) 1) : 1 < rootAt rate := by
  rw [rootAt, lt_div_iff₀ (sub_pos.mpr range.2)]
  linarith [range.1]

theorem rootAt_step (range : rate ∈ Ioo (0 : ℝ) 1) :
    2 * rate ≤ rootAt rate - 1 := by
  rw [le_sub_iff_add_le, rootAt, le_div_iff₀ (sub_pos.mpr range.2)]
  linarith [sq_nonneg rate]

theorem rootAt_open (range : rate ∈ Ioo (0 : ℝ) 1) (nz : 1 - freq ≠ 0) :
    1 - (rootAt rate : ℂ) * freq =
      (1 - freq) * (1 - (rate : ℂ) * toHalf freq) / (1 - (rate : ℂ)) := by
  have low : 1 - (rate : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr range.2).ne'
  simp only [rootAt, toHalf, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_sub]
  field_simp
  ring

theorem Shield.realize (valid : Shield (order + 1) rate cap poly) (range : rate ∈ Ioo (0 : ℝ) 1) :
    ∃ gain : Readout order, Safe (rootAt rate) gain 1 ∧ gain (axis 0) ≠ 0 ∧
      ∀ freq : ℂ, 1 - freq ≠ 0 → transfer (rootAt rate) gain freq =
        normalized (order + 1) rate (valueOf poly) (toHalf freq) := by
  have one := valid.eval_ne range.1.le (point := 1) (by simp)
  obtain ⟨gain, eq⟩ := realize_monic (unwarp_degree (order + 1) (rootAt rate) poly)
    (unwarp_real _ _ valid.real) (unwarp_top valid.degree one _)
  have safe := valid.unwarp_safe range.1 eq
  refine ⟨gain, safe, visible_of_safe (rootAt_large range) safe, fun freq nz => ?_⟩
  rw [transfer, rootAt_open range nz, unwarp_denom valid.degree eq nz, div_pow, mul_pow,
    div_div_div_comm, mul_div_mul_left _ _ (pow_ne_zero _ nz),
    normalized, fraction, fraction, valueOf, valueOf, mul_one]

end Excitation
