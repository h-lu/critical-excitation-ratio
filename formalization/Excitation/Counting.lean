module

public import Excitation.Harnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Real
namespace Excitation

variable {dim : ℕ} {params : Fin dim → ℂ} {rate radius : ℝ}

def logTest (params : Fin dim → ℂ) (rate : ℝ) (point : ℂ) : ℂ :=
  1 + (log 4 : ℝ) + 2 * Complex.log (1 + point) +
    (∑ idx, Complex.log (1 + params idx * point)) -
    (dim : ℂ) * Complex.log (1 + (rate : ℂ) * point)

theorem Profile.log_diff (good : Profile params rate) (positive : 0 ≤ rate) :
    DifferentiableOn ℂ (logTest params rate) rightOpen := by
  have plain : DifferentiableOn ℂ (fun point => Complex.log (1 + point)) rightOpen := by
    simpa using half_log_diff (param := 1) (by simp)
  have terms : DifferentiableOn ℂ
      (fun point => ∑ idx, Complex.log (1 + params idx * point)) rightOpen :=
    DifferentiableOn.fun_sum (fun idx _ => half_log_diff (good.soft idx).nonneg)
  have last := half_log_diff (param := rate) (by simpa using positive)
  unfold logTest
  exact (((differentiableOn_const _).add (plain.const_mul 2)).add terms).sub (last.const_mul dim)

theorem Profile.log_re (good : Profile params rate) {point : ℂ} (hp : 0 ≤ point.re) :
    (logTest params rate point).re = 1 + log 4 + 2 * log ‖point + 1‖ +
      log ‖packet params point‖ - dim * log ‖1 + (rate : ℂ) * point‖ := by
  rw [packet, norm_prod, log_prod (fun idx _ => norm_ne_zero_iff.mpr ((good.soft idx).factor_ne hp))]
  simp [logTest, Complex.log_re, Complex.mul_re, Complex.re_sum, add_comm point 1]

theorem Profile.log_pos (good : Profile params rate) (positive : 0 ≤ rate)
    (point : ℂ) (hp : point ∈ rightOpen) : 0 < (logTest params rate point).re := by
  have pos : 0 ≤ point.re := le_of_lt hp
  have step := log_le_log (pow_pos (norm_pos_iff.mpr (realFactor_ne positive pos)) dim)
    (good.weight point pos)
  have nz := norm_ne_zero_iff.mpr (plus_one_ne pos)
  rw [log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 nz))
    (norm_ne_zero_iff.mpr (packet_ne good.soft pos)), log_mul (by norm_num) (pow_ne_zero 2 nz),
    log_pow, log_pow, Nat.cast_ofNat] at step
  rw [good.log_re pos]
  linarith

theorem soft_log_le {param : ℂ} (soft : Soft param) : log ‖1 + param‖ ≤ 2 * param.re := by
  have bound := log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr (one_plus_ne soft.nonneg)) 2)
  rw [log_pow, Nat.cast_ofNat, norm_one_add_sq] at bound
  unfold Soft at soft
  linarith [sq_nonneg ‖param‖]

theorem Profile.packet_log_one (good : Profile params rate) : log ‖packet params 1‖ ≤ 12 := by
  simp only [packet, norm_prod, mul_one]
  rw [log_prod (fun idx _ => norm_ne_zero_iff.mpr (one_plus_ne (good.soft idx).nonneg))]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun idx _ => soft_log_le (good.soft idx))).trans ?_
  rw [← Finset.mul_sum]
  linarith [good.trace]

theorem Profile.log_one (good : Profile params rate) (positive : 0 ≤ rate) :
    (logTest params rate 1).re ≤ 20 := by
  have lower := mul_nonneg (Nat.cast_nonneg (α := ℝ) dim)
    (log_nonneg (realFactor_ge (point := 1) positive (by simp)))
  rw [good.log_re (by simp), one_add_one_eq_two, Complex.norm_ofNat]
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), good.packet_log_one]

theorem Profile.packet_log (good : Profile params rate) (positive : 0 ≤ rate)
    (small : (dim : ℝ) * rate ≤ 1) (large : 1 ≤ radius) :
    log ‖packet params radius‖ ≤ 21 * radius := by
  have pos : 0 ≤ radius := zero_le_one.trans large
  have radial : 0 ≤ (radius : ℂ).re := by simpa using pos
  have upper := (harnack_bound (good.log_diff positive) (good.log_pos positive) large).trans
    (mul_le_mul_of_nonneg_left (good.log_one positive) pos)
  rw [good.log_re radial] at upper
  have bound : log ‖1 + (rate : ℂ) * radius‖ ≤ rate * radius := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < 1 + rate * radius by positivity)]
  have base : 1 ≤ ‖(radius : ℂ) + 1‖ := by rw [add_comm]; exact norm_one_add_ge radial
  linarith [log_nonneg base, log_nonneg (by norm_num : (1 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) dim),
    mul_le_mul_of_nonneg_right small pos]

def bigSet (params : Fin dim → ℂ) (radius : ℝ) : Finset (Fin dim) :=
  Finset.univ.filter (fun idx => 1 ≤ ‖params idx‖ * radius)

def smallSet (params : Fin dim → ℂ) (radius : ℝ) : Finset (Fin dim) :=
  Finset.univ.filter (fun idx => ‖params idx‖ * radius < 1)

theorem count_cost {param : ℂ} (soft : Soft param) (pos : 0 ≤ radius) :
    min 1 ((‖param‖ * radius) ^ 2) ≤ 4 * log ‖1 + param * (radius : ℂ)‖ := by
  let cost := ‖1 + param * (radius : ℂ)‖
  have sq : 1 + (‖param‖ * radius) ^ 2 ≤ cost ^ 2 := by
    unfold cost
    rw [norm_one_add_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg pos,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith [mul_nonneg soft.nonneg pos]
  have cpos : 0 < cost ^ 2 := by linarith [sq_nonneg (‖param‖ * radius)]
  have le := log_le_sub_one_of_pos (inv_pos.mpr cpos)
  rw [log_inv, log_pow, Nat.cast_ofNat] at le
  let part := min 1 ((‖param‖ * radius) ^ 2)
  have first : part ≤ 1 := min_le_left _ _
  have last : 1 + part ≤ cost ^ 2 := (add_le_add_right (min_le_right _ _) _).trans sq
  have aux : (cost ^ 2)⁻¹ ≤ 1 - part / 2 := by
    rw [inv_le_iff_one_le_mul₀ cpos]
    nlinarith [mul_le_mul_of_nonneg_right last (show 0 ≤ 1 - part / 2 by linarith),
      show 0 ≤ part from le_min zero_le_one (sq_nonneg _)]
  change part ≤ 4 * log cost
  linarith

theorem Profile.count (good : Profile params rate) (positive : 0 ≤ rate)
    (small : (dim : ℝ) * rate ≤ 1) (large : 1 ≤ radius) :
    ((bigSet params radius).card : ℝ) ≤ 84 * radius ∧
      (∑ idx ∈ smallSet params radius, ‖params idx‖ ^ 2) ≤ 84 / radius := by
  have pos : 0 < radius := zero_lt_one.trans_le large
  have radial : 0 ≤ (radius : ℂ).re := by simpa using pos.le
  let cost := fun idx => min 1 ((‖params idx‖ * radius) ^ 2)
  have total : (∑ idx, cost idx) ≤ 84 * radius := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun idx _ => count_cost (good.soft idx) pos.le)).trans ?_
    rw [← Finset.mul_sum, ← log_prod (fun idx _ =>
      norm_ne_zero_iff.mpr ((good.soft idx).factor_ne radial)), ← norm_prod]
    have le := good.packet_log positive small large
    unfold packet at le
    linarith
  have subset (terms : Finset (Fin dim)) : ∑ idx ∈ terms, cost idx ≤ 84 * radius :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      le_min zero_le_one (sq_nonneg _)).trans total
  constructor
  · have le := subset (bigSet params radius)
    have eq (idx : Fin dim) (member : idx ∈ bigSet params radius) : cost idx = 1 :=
      min_eq_left (one_le_pow₀ (Finset.mem_filter.mp member).2)
    rw [Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul, mul_one] at le
    exact le
  · have le := subset (smallSet params radius)
    have eq (idx : Fin dim) (member : idx ∈ smallSet params radius) :
        cost idx = ‖params idx‖ ^ 2 * radius ^ 2 := by
      rw [← mul_pow]
      exact min_eq_right (pow_le_one₀ (mul_nonneg (norm_nonneg _) pos.le)
        ((Finset.mem_filter.mp member).2).le)
    rw [Finset.sum_congr rfl eq, ← Finset.sum_mul, sq radius, ← mul_assoc] at le
    exact (le_div_iff₀ pos).mpr (le_of_mul_le_mul_right le pos)

end Excitation
