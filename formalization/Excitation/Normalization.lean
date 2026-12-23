module

public import Excitation.DampedTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count order : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate : ℝ}
  {point : ℂ} {root ceiling factor : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)}

theorem Shrunk.normalized_profile (good : Shrunk root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) (hc : ceiling ≤ 2) (large : 1 < root)
    (size : 1 ≤ (1 - factor) * ((order + 1 : ℕ) : ℝ) ^ 2) :
    ∃ params : Fin (order + 1) → ℂ, Profile params (slope root) ∧
      ∀ point : ℂ, 0 ≤ point.re → transfer root gain (toDisk point) =
        normalized (order + 1) (slope root) (packet params) point := by
  obtain ⟨params, valid, identity⟩ := good.profile inside hc large size
  let scale := amplitude (order + 1) root params
  have eq (point : ℂ) (hp : 0 ≤ point.re) :
      transfer root gain (toDisk point) =
      scale * fraction (order + 1) (slope root) (packet params) point := by
    rw [identity point hp, fraction, ← mul_div_assoc]
  have one := eq 1 (by simp)
  rw [show toDisk 1 = 0 by simp [toDisk], transfer_zero] at one
  refine ⟨params, valid, fun point hp => ?_⟩
  have nn : fraction (order + 1) (slope root) (packet params) 1 ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at one
    exact one_ne_zero one
  rw [eq point hp, normalized, eq_div_iff nn, mul_right_comm, ← one, one_mul]

theorem Huge.old_rate_small (high : Huge base) (upper : rate ≤ 1 / base ^ 500) :
    rate ≤ 1 / 2 := by linarith [high.tiny (expon := 500) (by decide)]

theorem fraction_nonzero {poly : ℂ → ℂ} (dim : ℕ) (small : rate ≤ 1 / 2) (nz : poly 1 ≠ 0) :
    fraction dim rate poly 1 ≠ 0 := by
  rw [fraction, mul_one]
  apply div_ne_zero _ nz
  apply pow_ne_zero
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (by linarith)

variable (change : Adjustment base params rate newRate eps count extra)
include change

theorem Adjustment.adjusted_nonzero (hp : 0 ≤ point.re) :
    adjustedPacket params eps count extra point ≠ 0 :=
  adjusted_ne change.profile.soft change.spec.damp.1.le change.thin.le hp count

theorem Adjustment.old_normal :
    ‖fraction dim rate (packet params) 1‖⁻¹ ≤ Real.exp 14 :=
  change.profile.normal_bound change.spec.pos.le
    (change.spec.high.old_rate_small change.spec.small) change.spec.mass.2

theorem Adjustment.new_normal :
    ‖fraction (dim + count) newRate (adjustedPacket params eps count extra) 1‖⁻¹ ≤ base := by
  let trial := correction params rate newRate eps count extra 1
  have high := change.spec.high
  have one : ‖(1 : ℂ)‖ ≤ base ^ 51 := by rw [norm_one]; exact one_le_pow₀ high.one
  have le : ‖trial‖ ≤ 1 := by
    refine (change.error_bound (by simp) one).trans ?_
    rw [norm_one, div_le_iff₀ (pow_pos high.pos _)]
    linarith [high.big (expon := 86) (by decide)]
  have low : -trial.re ≤ 1 := by
    have bound := Complex.re_le_norm (-trial)
    rw [Complex.neg_re, norm_neg] at bound
    exact bound.trans le
  have tiny : ‖Complex.exp trial‖⁻¹ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr low
  rw [change.local_identity (by simp) one, displace_one change.spec.damp.1.le,
    norm_mul, mul_inv_rev]
  refine (mul_le_mul change.old_normal tiny (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by norm_num : (14 : ℝ) + 1 ≤ 16)).trans high.exp_small

theorem Adjustment.old_bound :
    ‖fraction dim rate (packet params) 1‖⁻¹ ≤ base :=
  change.old_normal.trans ((Real.exp_le_exp.mpr (by norm_num : (14 : ℝ) ≤ 16)).trans
    change.spec.high.exp_small)

theorem Adjustment.far_close (hp : 0 ≤ point.re) (far : base ^ 51 ≤ ‖point‖) :
    ‖normalized (dim + count) newRate (adjustedPacket params eps count extra) point -
      normalized dim rate (packet params) (displace eps point)‖ ≤ 1 / base ^ 200 := by
  have high := change.spec.high
  have pos := high.pos
  rw [normalized, normalized]
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_div, div_eq_mul_inv, div_eq_mul_inv]
  have left := mul_le_mul (change.far hp far) change.new_normal (by positivity) (by positivity)
  have right := mul_le_mul (change.spec.damped_tail change.profile hp far)
    change.old_bound (by positivity) (by positivity)
  refine (add_le_add left right).trans ?_
  have le := mul_le_mul_of_nonneg_right (high.recip (by decide : 290 ≤ 300)) pos.le
  refine (add_le_add_left le _).trans ?_
  rw [← two_mul]
  field_simp
  linarith [high.big (expon := 89) (by decide)]

end Excitation
