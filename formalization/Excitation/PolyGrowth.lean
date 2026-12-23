module

public import Excitation.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Polynomial Real
open scoped ComplexConjugate
namespace Excitation

variable {dim count : ℕ} {rate eps extra base newRate : ℝ}
  {params : Fin dim → ℂ} {param : ℂ}

theorem perturb_exp_bound {main error : ℂ} {cost : ℝ}
    (bound : ‖error‖ ≤ cost) :
    ‖1 + (main + error)‖ ≤ exp (main.re + ‖main‖ ^ 2 + cost + cost ^ 2) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _), ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [norm_one_add_sq, Complex.add_re]
  have le := (norm_add_le main error).trans (add_le_add_right bound _)
  have upper := pow_le_pow_left₀ (norm_nonneg _) le 2
  linarith [sq_nonneg (‖main‖ - cost), (Complex.re_le_norm _).trans bound]

theorem changedFactor_bound (soft : Soft param) (he : eps ∈ Icc (0 : ℝ) 1)
    (point : ℂ) (count : ℕ) :
    ‖changedFactor eps count param point‖ ≤ exp ((param * point).re +
      ‖param‖ ^ 2 * ‖point‖ ^ 2 +
      if 1 ≤ ‖param‖ * (count : ℝ) then 2 * eps * (1 + ‖point‖) ^ 2 else 0) := by
  unfold changedFactor
  by_cases big : 1 ≤ ‖param‖ * (count : ℝ)
  · rw [ite_eq_left big, ite_eq_left big, show 1 + param * eps + (param + eps) * point =
      1 + (param * point + (eps : ℂ) * (param + point)) by ring]
    have cost : ‖(eps : ℂ) * (param + point)‖ ≤ eps * (1 + ‖point‖) := by
      rw [norm_mul, Complex.norm_of_nonneg he.1]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left soft.small _)) he.1
    refine (perturb_exp_bound cost).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, mul_pow]
    have linear := mul_le_mul_of_nonneg_left
      (show 1 + ‖point‖ ≤ (1 + ‖point‖) ^ 2 by nlinarith [norm_nonneg point]) he.1
    have sq := mul_le_mul_of_nonneg_right (show eps ^ 2 ≤ eps by nlinarith [he.1, he.2])
      (sq_nonneg (1 + ‖point‖))
    linarith
  · rw [ite_eq_right big, ite_eq_right big]
    simpa [norm_mul, mul_pow] using
      perturb_exp_bound (main := param * point) (error := 0) (cost := 0) (by simp)

theorem Profile.real_sum (good : Profile params rate) :
    ∑ idx, params idx = ((∑ idx, (params idx).re : ℝ) : ℂ) := by
  rw [← Complex.re_sum, eq_comm, ← Complex.conj_eq_iff_re, map_sum]
  exact good.paired.sum id

theorem Profile.linear_bound (good : Profile params rate) (point : ℂ) :
    (∑ idx, (params idx * point).re) ≤ 6 * ‖point‖ := by
  rw [← Complex.re_sum, ← Finset.sum_mul, good.real_sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (Finset.sum_nonneg fun idx _ => (good.soft idx).nonneg)]
  exact mul_le_mul_of_nonneg_right good.trace (norm_nonneg _)

theorem Profile.square_bound (good : Profile params rate) : (∑ idx, ‖params idx‖ ^ 2) ≤ 6 :=
  (Finset.sum_le_sum (s := Finset.univ) (fun idx _ =>
    (show ‖params idx‖ ^ 2 ≤ (params idx).re from good.soft idx))).trans good.trace

theorem Adjustment.growth (change : Adjustment base params rate newRate eps count extra)
    (point : ℂ) :
    ‖adjustedPacket params eps count extra point‖ ≤ exp (16 * (1 + ‖point‖) ^ 2) := by
  have fee := (change.spec.allowance change.profile).trans
    (div_le_self zero_le_one change.spec.high.one)
  have entered := change.matching.first
  have spend : (count : ℝ) * extra ≤ 1 := by
    linarith [change.spec.mass.2, change.newMass.2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (bigSet params count).card) change.spec.damp.1.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (dim + count)) change.positive.le]
  have linear := change.profile.linear_bound point
  have quadratic := mul_le_mul_of_nonneg_right change.profile.square_bound (sq_nonneg ‖point‖)
  have cost := mul_le_mul_of_nonneg_right fee (sq_nonneg (1 + ‖point‖))
  have last := mul_le_mul_of_nonneg_right spend (norm_nonneg point)
  rw [adjustedPacket, norm_mul, norm_pow, norm_prod]
  have product := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun idx _ => norm_nonneg (changedFactor eps count (params idx) point))
    (fun idx _ => changedFactor_bound (change.profile.soft idx)
      ⟨change.spec.damp.1.le, change.spec.damp.2⟩ point count)
  have bound := (realFactor_upper change.thin.le point).trans
    (show 1 + extra * ‖point‖ ≤ Real.exp (extra * ‖point‖) by
      rw [add_comm]; exact Real.add_one_le_exp _)
  refine (mul_le_mul product (pow_le_pow_left₀ (norm_nonneg _) bound count)
    (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_sum, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold bigSet at cost
  linarith [norm_nonneg point, sq_nonneg ‖point‖]

theorem Adjustment.disc_bound (change : Adjustment base params rate newRate eps count extra)
    {point : ℂ} (inside : ‖point‖ ≤ 5 * base ^ 300) :
    ‖(adjustedPoly params eps count extra).eval point‖ ≤ exp (base ^ 700) := by
  have high := change.spec.high
  have pos := high.pos
  change ‖valueOf _ point‖ ≤ _
  rw [adjusted_eval]
  refine (change.growth point).trans (Real.exp_le_exp.mpr ?_)
  have le : 1 + ‖point‖ ≤ 6 * base ^ 300 := by linarith [one_le_pow₀ (n := 300) high.one]
  refine le_trans (b := 16 * (6 * base ^ 300) ^ 2) (by gcongr) ?_
  field_simp
  linarith [high.big (expon := 100) (by decide)]

end Excitation
