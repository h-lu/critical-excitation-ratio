module

public import Excitation.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate : ℝ}
  {point : ℂ}

theorem pow_decay {value : ℝ} (high : Huge base)
    (gap : base / 500 ≤ (dim : ℝ) * (1 - value ^ 2)) : value ^ dim ≤ 1 / base ^ 500 := by
  apply le_trans _ high.decay
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq (Real.exp _), ← Real.exp_add]
  refine (pow_le_pow_left₀ (sq_nonneg _) (show value ^ 2 ≤ Real.exp (value ^ 2 - 1)
    by linarith [Real.add_one_le_exp (value ^ 2 - 1)]) dim).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

theorem attenuation_gap {width : ℝ} (hp : 0 ≤ point.re) (large : width ≤ ‖point‖)
    (pos : 0 ≤ width) (hs : 0 < extra) (low : 0 ≤ newRate) (le : 2 * newRate ≤ extra)
    (thin : extra * width ≤ 1) :
    extra ^ 2 * width ^ 2 / 4 ≤ 1 - attenuation newRate extra point ^ 2 := by
  let part := extra ^ 2 * width ^ 2 / 4
  have quarter : part ≤ 1 / 4 := by
    change extra ^ 2 * width ^ 2 / 4 ≤ _
    rw [← mul_pow]
    linarith [pow_le_pow_left₀ (mul_nonneg hs.le pos) thin 2]
  have small : part ≤ extra ^ 2 * ‖point‖ ^ 2 / 4 := by unfold part; gcongr
  have cost : part * ‖1 + (extra : ℂ) * point‖ ^ 2 ≤
      ‖1 + (extra : ℂ) * point‖ ^ 2 - ‖1 + (newRate : ℂ) * point‖ ^ 2 := by
    rw [realFactor_sq, realFactor_sq]
    have first := mul_le_mul_of_nonneg_right quarter (show 0 ≤ 2 * extra * point.re by positivity)
    have second := mul_le_mul_of_nonneg_right quarter
      (show 0 ≤ extra ^ 2 * ‖point‖ ^ 2 by positivity)
    have third := mul_le_mul_of_nonneg_right le hp
    have fourth := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (show 0 ≤ 2 * newRate by positivity) le 2) (sq_nonneg ‖point‖)
    linarith only [small, first, second, third, fourth, mul_nonneg hs.le hp,
      mul_nonneg (sq_nonneg extra) (sq_nonneg ‖point‖)]
  change part ≤ 1 - _
  rw [le_sub_comm, attenuation, div_pow, div_le_iff₀
    (pow_pos (norm_pos_iff.mpr (realFactor_ne hs.le hp)) 2)]
  linarith

variable (change : Adjustment base params rate newRate eps count extra)
include change

theorem Adjustment.attenuation_decay (hp : 0 ≤ point.re) (far : base ^ 51 ≤ ‖point‖) :
    attenuation newRate extra point ^ (count - 2) ≤ 1 / base ^ 500 := by
  have high := change.spec.high
  have pos := high.pos
  have short : extra * base ^ 51 ≤ 1 := by linarith [change.sparse]
  have gap := attenuation_gap hp far (by positivity) change.thin change.positive.le
    change.increase short
  have large : (4 : ℝ) ≤ count := by
    rw [change.spec.number]
    linarith [high.big (expon := 90) (by decide)]
  have enough : 2 ≤ count := by exact_mod_cast (show (2 : ℝ) ≤ count by linarith)
  have half : (count : ℝ) / 2 ≤ ((count - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub enough, Nat.cast_ofNat]
    linarith
  apply pow_decay high
  refine le_trans ?_ (mul_le_mul half gap (by positivity) (by positivity))
  calc
    _ ≤ 1 / base ^ 101 * (base ^ 51) ^ 2 / 8 := by field_simp; norm_num
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right change.quadratic
      (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)

theorem Adjustment.attenuation_weight (hp : 0 ≤ point.re) :
    (1 + cutoff dim point) * attenuation newRate extra point ≤ 3 * base ^ 96 := by
  have high := change.spec.high
  have pos := high.pos
  have large := (change.attenuation_mem hp).2
  have nonneg := cutoff_nonneg dim point
  have inner : cutoff dim point * newRate ≤ 1 :=
    (mul_le_mul (min_le_right _ _) change.le_rate change.positive.le
      (Nat.cast_nonneg (α := ℝ) dim)).trans change.spec.mass.2
  have old : cutoff dim point ≤ ‖point‖ := min_le_left _ _
  have up : cutoff dim point * ‖1 + (newRate : ℂ) * point‖ ≤ 2 * ‖point‖ := by
    refine (mul_le_mul_of_nonneg_left (realFactor_upper change.positive.le point) nonneg).trans ?_
    linarith [mul_le_mul_of_nonneg_right inner (norm_nonneg point)]
  have small : cutoff dim point * attenuation newRate extra point ≤ 2 * base ^ 96 := by
    rw [attenuation, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr (realFactor_ne change.thin.le hp))]
    refine up.trans ?_
    have low := (div_le_iff₀ (pow_pos pos 96)).mp change.extraRange.1
    have cost := mul_le_mul_of_nonneg_left (realFactor_lower change.thin.le hp)
      (pow_pos pos 96).le
    linarith [mul_le_mul_of_nonneg_right low (norm_nonneg point)]
  rw [add_mul, one_mul]
  linarith [one_le_pow₀ (n := 96) high.one]

theorem Adjustment.tail_cost (hp : 0 ≤ point.re) (far : base ^ 51 ≤ ‖point‖) :
    8 * (1 + cutoff dim point) ^ 2 * attenuation newRate extra point ^ count ≤ 1 / base ^ 300 := by
  have high := change.spec.high
  have pos := high.pos
  have enough : 2 ≤ count := by
    have le : (2 : ℝ) ≤ count := by rw [change.spec.number]; linarith [high.big (expon := 90) (by decide)]
    exact_mod_cast le
  have att := (change.attenuation_mem hp).1
  have low := cutoff_nonneg dim point
  calc
    _ = 8 * ((1 + cutoff dim point) * attenuation newRate extra point) ^ 2 *
        attenuation newRate extra point ^ (count - 2) := by
      rw [mul_pow, mul_assoc, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le enough]
    _ ≤ 8 * (3 * base ^ 96) ^ 2 * (1 / base ^ 500) := by
      gcongr 8 * ?_ ^ 2 * ?_
      · exact change.attenuation_weight hp
      · exact change.attenuation_decay hp far
    _ ≤ _ := by
      field_simp
      linarith [high.big (expon := 8) (by decide)]

theorem Adjustment.global (hp : 0 ≤ point.re) :
    ‖1 + (newRate : ℂ) * point‖ ^ (dim + count) ≤
      base ^ 104 * ‖adjustedPacket params eps count extra point‖ := by
  have high := change.spec.high
  have pos := high.pos
  refine (change.envelope hp).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rcases le_total (base ^ 51) ‖point‖ with far | near
  · exact (change.tail_cost hp far).trans ((div_le_self zero_le_one
      (one_le_pow₀ high.one)).trans (one_le_pow₀ high.one))
  have att := change.attenuation_mem hp
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ att.1 att.2)).trans ?_
  have low := cutoff_nonneg dim point
  have le : 1 + cutoff dim point ≤ 2 * base ^ 51 :=
    (add_le_add_right (min_le_left _ _) _).trans (near_width high near)
  refine le_trans (b := 8 * (2 * base ^ 51) ^ 2) (by gcongr) ?_
  field_simp
  linarith [high.big (expon := 2) (by decide)]

theorem Adjustment.far (hp : 0 ≤ point.re) (far : base ^ 51 ≤ ‖point‖) :
    ‖fraction (dim + count) newRate (adjustedPacket params eps count extra) point‖ ≤
      1 / base ^ 300 := by
  have nz := adjusted_ne change.profile.soft change.spec.damp.1.le change.thin.le hp count
  rw [fraction, norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr nz)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (realFactor_minus change.positive.le hp) _).trans
    ((change.envelope hp).trans (mul_le_mul_of_nonneg_right (change.tail_cost hp far) (norm_nonneg _)))

end Excitation
