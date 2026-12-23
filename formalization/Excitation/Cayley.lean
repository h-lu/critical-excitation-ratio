module

public import Excitation.Mirror
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

def toHalf (freq : ℂ) := (1 + freq) / (1 - freq)
def toDisk (point : ℂ) := (point - 1) / (point + 1)
def folded (pole : ℂ) := (1 - pole) / (1 + pole)
def slope (root : ℝ) := (root - 1) / (root + 1)
def Soft (param : ℂ) : Prop := ‖param‖ ^ 2 ≤ param.re

variable {point freq pole param : ℂ} {root : ℝ}

theorem norm_add_one_sq (point : ℂ) : ‖point + 1‖ ^ 2 = ‖point‖ ^ 2 + 1 + 2 * point.re := by
  simp [Complex.sq_norm, Complex.normSq_add]

theorem norm_sub_one_sq (point : ℂ) : ‖point - 1‖ ^ 2 = ‖point‖ ^ 2 + 1 - 2 * point.re := by
  simp [Complex.sq_norm, Complex.normSq_sub]

theorem norm_one_add_sq (point : ℂ) : ‖1 + point‖ ^ 2 = 1 + 2 * point.re + ‖point‖ ^ 2 := by
  rw [add_comm, norm_add_one_sq]
  ring

theorem norm_one_sub_sq (point : ℂ) : ‖1 - point‖ ^ 2 = 1 - 2 * point.re + ‖point‖ ^ 2 := by
  rw [norm_sub_rev, norm_sub_one_sq]
  ring

theorem norm_one_add_ge (hp : 0 ≤ point.re) : 1 ≤ ‖1 + point‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [hp]

theorem one_plus_ne (hp : 0 ≤ point.re) : 1 + point ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (norm_one_add_ge hp))

theorem plus_one_ne (hp : 0 ≤ point.re) : point + 1 ≠ 0 := add_comm point 1 ▸ one_plus_ne hp

theorem toDisk_mem (hp : 0 ≤ point.re) : toDisk point ∈ disk := by
  rw [mem_closedBall_zero_iff, toDisk, norm_div, div_le_iff₀ (norm_pos_iff.mpr (plus_one_ne hp)),
    one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sub_one_sq, norm_add_one_sq]; linarith)

theorem toDisk_back (nz : 1 - freq ≠ 0) : toDisk (toHalf freq) = freq := by
  have normer : toHalf freq + 1 = 2 / (1 - freq) := by
    unfold toHalf
    field_simp
    ring
  rw [toDisk, normer, toHalf]
  field_simp
  ring

theorem toHalf_back (hp : 0 ≤ point.re) : toHalf (toDisk point) = point := by
  have nz := plus_one_ne hp
  have normer : 1 - toDisk point = 2 / (point + 1) := by
    unfold toDisk
    field_simp
    ring
  rw [toHalf, normer, toDisk]
  field_simp
  ring

theorem toHalf_re (freq : ℂ) :
    (toHalf freq).re = (1 - ‖freq‖ ^ 2) / ‖1 - freq‖ ^ 2 := by
  rw [toHalf, Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

theorem toHalf_pos (inside : ‖freq‖ < 1) : 0 < (toHalf freq).re := by
  have nz : 1 - freq ≠ 0 := by
    intro eq
    rw [← sub_eq_zero.mp eq, norm_one] at inside
    exact lt_irrefl _ inside
  rw [toHalf_re]
  exact div_pos (by nlinarith [norm_nonneg freq]) (pow_pos (norm_pos_iff.mpr nz) _)

theorem toHalf_rim (member : freq ∈ rim) : (toHalf freq).re = 0 := by
  rw [toHalf_re, rim_norm member]
  simp

theorem folded_re (pole : ℂ) :
    (folded pole).re = (1 - ‖pole‖ ^ 2) / ‖1 + pole‖ ^ 2 := by
  simpa [toHalf, folded, sub_eq_add_neg] using toHalf_re (-pole)

theorem Soft.nonneg (good : Soft param) : 0 ≤ param.re := (sq_nonneg _).trans good

theorem Soft.small (good : Soft param) : ‖param‖ ≤ 1 := by
  have le := (show ‖param‖ ^ 2 ≤ param.re from good).trans (Complex.re_le_norm _)
  nlinarith [norm_nonneg param]

theorem soft_of_reflection (bound : ‖2 * pole - 1‖ ≤ 1) : Soft pole := by
  have sq := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [norm_sub_one_sq, norm_mul, Complex.norm_ofNat, Complex.mul_re] at sq
  norm_num at sq
  unfold Soft
  linarith

theorem Soft.fold (good : Soft pole) : Soft (folded pole) := by
  rw [Soft, folded_re, folded, norm_div, div_pow, norm_one_sub_sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold Soft at good
  linarith

theorem Soft.fold_le (good : Soft pole) : (folded pole).re ≤ 2 * (1 - pole.re) := by
  have large := norm_one_add_ge good.nonneg
  rw [folded_re]
  apply le_trans (div_le_self (show 0 ≤ 1 - ‖pole‖ ^ 2 by
    nlinarith [good.small, norm_nonneg pole]) (one_le_pow₀ large))
  linarith [norm_one_sub_sq pole, sq_nonneg ‖1 - pole‖]

theorem Soft.factor_le (good : Soft param) (hp : 0 ≤ point.re) :
    ‖param‖ ≤ ‖1 + param * point‖ := by
  by_cases eq : param = 0
  · simp [eq]
  have pos := pow_pos (norm_pos_iff.mpr eq) 2
  have le : 1 ≤ ‖param⁻¹ + point‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
    linarith [(le_div_iff₀ pos).mpr (show 1 * ‖param‖ ^ 2 ≤ param.re by
      simpa using (show ‖param‖ ^ 2 ≤ param.re from good))]
  rw [show 1 + param * point = param * (param⁻¹ + point) by
    rw [mul_add, mul_inv_cancel₀ eq], norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) le

theorem Soft.factor_ne (good : Soft param) (hp : 0 ≤ point.re) : 1 + param * point ≠ 0 := by
  by_cases eq : param = 0
  · simp [eq]
  exact norm_pos_iff.mp ((norm_pos_iff.mpr eq).trans_le (good.factor_le hp))

theorem realFactor_sq (scalar : ℝ) (point : ℂ) :
    ‖1 + (scalar : ℂ) * point‖ ^ 2 =
      1 + 2 * scalar * point.re + scalar ^ 2 * ‖point‖ ^ 2 := by
  rw [norm_one_add_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp [Complex.mul_re, mul_assoc]

theorem realFactor_ge {scalar : ℝ} (hs : 0 ≤ scalar) (hp : 0 ≤ point.re) :
    1 ≤ ‖1 + (scalar : ℂ) * point‖ :=
  norm_one_add_ge (by simp [Complex.mul_re, mul_nonneg hs hp])

theorem realFactor_ne {scalar : ℝ} (hs : 0 ≤ scalar) (hp : 0 ≤ point.re) :
    1 + (scalar : ℂ) * point ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (realFactor_ge hs hp))

theorem realFactor_mono {small large : ℝ} (hs : 0 ≤ small) (hl : small ≤ large) (hp : 0 ≤ point.re) :
    ‖1 + (small : ℂ) * point‖ ≤ ‖1 + (large : ℂ) * point‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), realFactor_sq, realFactor_sq]
  gcongr

theorem realFactor_minus {scalar : ℝ} (hs : 0 ≤ scalar) (hp : 0 ≤ point.re) :
    ‖1 - (scalar : ℂ) * point‖ ≤ ‖1 + (scalar : ℂ) * point‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_one_sub_sq, norm_one_add_sq]
  have pos : 0 ≤ ((scalar : ℂ) * point).re := by simp [Complex.mul_re, mul_nonneg hs hp]
  linarith

theorem slope_pos (large : 1 < root) : 0 < slope root := by
  unfold slope
  exact div_pos (by linarith) (by linarith)

end Excitation
