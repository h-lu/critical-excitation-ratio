module

public import Excitation.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate : ℝ}
  {point : ℂ}

theorem displace_global (he : eps ∈ Ioc (0 : ℝ) 1) (hp : 0 ≤ point.re) :
    ‖displace eps point‖ ≤ 2 / eps := by
  have pos := he.1
  have large := realFactor_ge pos.le hp
  have bound := realFactor_lower pos.le hp
  rw [displace, norm_div, div_le_div_iff₀ (zero_lt_one.trans_le large) pos]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) pos.le).trans ?_
  rw [Complex.norm_of_nonneg pos.le]
  nlinarith [he.2]

theorem displace_lower {radius : ℝ} (he : 0 ≤ eps) (hp : 0 ≤ point.re)
    (pos : 0 < radius) (far : radius ≤ ‖point‖) (small : eps * radius ≤ 1) :
    eps * radius ^ 2 / 4 ≤ (displace eps point).re := by
  have bound : radius * ‖1 + (eps : ℂ) * point‖ ≤ 2 * ‖point‖ := by
    apply (mul_le_mul_of_nonneg_left (realFactor_upper he point) pos.le).trans
    linarith [mul_le_mul_of_nonneg_right small (norm_nonneg point)]
  have le := pow_le_pow_left₀ (mul_nonneg pos.le (norm_nonneg _)) bound 2
  rw [displace_re, le_div_iff₀ (pow_pos (norm_pos_iff.mpr (realFactor_ne he hp)) _)]
  linarith [mul_le_mul_of_nonneg_left le he, mul_nonneg (sq_nonneg eps) hp]

theorem rate_gap (hp : 0 ≤ point.re) (pos : 0 ≤ rate) (short : rate * ‖point‖ ≤ 1) :
    rate * point.re ≤ 1 - (‖1 - (rate : ℂ) * point‖ / ‖1 + (rate : ℂ) * point‖) ^ 2 := by
  have nz := norm_pos_iff.mpr (realFactor_ne pos hp)
  have bound := pow_le_pow_left₀ nz.le ((realFactor_upper pos point).trans
    (show 1 + rate * ‖point‖ ≤ 2 by linarith)) 2
  rw [le_sub_comm, div_pow, div_le_iff₀ (pow_pos nz _)]
  have cost := mul_le_mul_of_nonneg_left bound (mul_nonneg pos hp)
  rw [norm_one_add_sq, Complex.re_ofReal_mul] at cost
  rw [norm_one_add_sq, norm_one_sub_sq, Complex.re_ofReal_mul]
  linarith

theorem Profile.fraction_upper (good : Profile params rate) (pos : 0 ≤ rate) (hp : 0 ≤ point.re) :
    ‖fraction dim rate (packet params) point‖ ≤
      4 * ‖point + 1‖ ^ 2 * (‖1 - (rate : ℂ) * point‖ / ‖1 + (rate : ℂ) * point‖) ^ dim := by
  have nz := norm_ne_zero_iff.mpr (realFactor_ne pos hp)
  rw [fraction, norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr (packet_ne good.soft hp))]
  calc
    _ = ‖1 + (rate : ℂ) * point‖ ^ dim *
        (‖1 - (rate : ℂ) * point‖ / ‖1 + (rate : ℂ) * point‖) ^ dim := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero dim nz)]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (good.weight point hp)
      (by positivity)).trans_eq (by ring)

theorem Precision.damped_tail (spec : Precision base dim count rate eps)
    (good : Profile params rate) (hp : 0 ≤ point.re) (far : base ^ 51 ≤ ‖point‖) :
    ‖fraction dim rate (packet params) (displace eps point)‖ ≤ 1 / base ^ 290 := by
  have high := spec.high
  have pos := high.pos
  have right := displace_right spec.damp.1.le hp
  have large : ‖displace eps point‖ ≤ 2 * base ^ 100 := by
    apply (displace_global spec.damp hp).trans
    rw [spec.damping]
    field_simp
    norm_num
  have short : rate * ‖displace eps point‖ ≤ 1 := by
    refine (mul_le_mul spec.small large (norm_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith [high.big (expon := 400) (by decide)]
  have lower : base ^ 2 / 4 ≤ (displace eps point).re := by
    have small : eps * base ^ 51 ≤ 1 := by
      rw [spec.damping]
      field_simp
      exact one_le_pow₀ high.one
    apply le_trans _ (displace_lower spec.damp.1.le hp (pow_pos pos _) far small)
    rw [spec.damping]
    field_simp
    norm_num
  have cost := mul_le_mul_of_nonneg_left (rate_gap right spec.pos.le short)
    (Nat.cast_nonneg (α := ℝ) dim)
  have target := mul_le_mul spec.mass.1 lower (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) spec.pos.le)
  rw [← mul_assoc] at cost
  have enough : base / 500 ≤ (1 / base) * (base ^ 2 / 4) := by field_simp; norm_num
  have gap := (enough.trans target).trans cost
  have decay := pow_decay high gap
  have width : ‖displace eps point + 1‖ ≤ 3 * base ^ 100 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith [one_le_pow₀ (n := 100) high.one]
  refine (good.fraction_upper spec.pos.le right).trans ?_
  refine le_trans (b := 4 * (3 * base ^ 100) ^ 2 * (1 / base ^ 500))
    (by gcongr) ?_
  field_simp
  linarith [high.big (expon := 10) (by decide)]

theorem scalar_shrink_power (pos : 0 ≤ rate) (small : rate ≤ 1 / 2)
    (mass : (dim : ℝ) * rate ≤ 1) : ((1 - rate) ^ dim)⁻¹ ≤ Real.exp 2 := by
  have price : (1 - rate)⁻¹ ≤ Real.exp (2 * rate) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [← inv_pow]
  refine (pow_le_pow_left₀ (by rw [inv_nonneg]; linarith) price dim).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith

theorem Profile.normal_bound (good : Profile params rate) (pos : 0 ≤ rate)
    (small : rate ≤ 1 / 2) (mass : (dim : ℝ) * rate ≤ 1) :
    ‖fraction dim rate (packet params) 1‖⁻¹ ≤ Real.exp 14 := by
  have low := packet_one good.soft
  have upper := Real.exp_le_exp.mpr good.packet_log_one
  rw [Real.exp_log (zero_lt_one.trans_le low)] at upper
  rw [fraction, norm_div, norm_pow, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (by linarith : 0 ≤ 1 - rate), inv_div, div_eq_mul_inv,
    Complex.ofReal_one]
  exact (mul_le_mul upper (scalar_shrink_power pos small mass)
    (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; norm_num)

end Excitation
