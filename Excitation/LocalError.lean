module

public import Excitation.Adjustment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate width : ℝ}
  {point : ℂ}

theorem linear_cost_bound (high : Huge base) (pos : 0 ≤ rate)
    (small : rate ≤ 1 / base ^ 500) (low : 0 < width) (short : width ≤ 2 * base ^ 51)
    (mass : (dim : ℝ) * rate ≤ 1) :
    dim * rate ^ 2 * width ^ 2 ≤ width / base ^ 87 := by
  have positive := high.pos
  calc
    _ = ((dim : ℝ) * rate) * rate * width * width := by ring
    _ ≤ 1 * (1 / base ^ 500) * (2 * base ^ 51) * width := by gcongr
    _ ≤ _ := by
      field_simp
      linarith [high.big (expon := 362) (by decide)]

theorem near_width (high : Huge base) (near : ‖point‖ ≤ base ^ 51) :
    1 + ‖point‖ ≤ 2 * base ^ 51 := by linarith [one_le_pow₀ (n := 51) high.one]

variable (change : Adjustment base params rate newRate eps count extra)
include change

theorem Adjustment.error_bound (hp : 0 ≤ point.re) (near : ‖point‖ ≤ base ^ 51) :
    ‖correction params rate newRate eps count extra point‖ ≤ (1 + ‖point‖) / base ^ 86 := by
  let width := 1 + ‖point‖
  have high := change.spec.high
  have pos := high.pos
  have low : 0 < width := by unfold width; positivity
  have one : 1 ≤ width := le_add_of_nonneg_right (norm_nonneg _)
  have short : width ≤ 2 * base ^ 51 := near_width high near
  have roots := change.spec.roots change.profile
  have basic := change.matching.bound change.profile change.spec.pos.le change.positive.le
    ⟨change.spec.damp.1.le, change.spec.damp.2⟩ change.thin.le hp
    ((mul_le_mul_of_nonneg_left short change.spec.pos.le).trans change.slow)
    ((mul_le_mul change.le_rate short low.le change.spec.pos.le).trans change.slow)
    ((mul_le_mul_of_nonneg_left short change.spec.damp.1.le).trans change.short)
    ((mul_le_mul_of_nonneg_left short change.thin.le).trans change.sparse)
    ((mul_le_mul_of_nonneg_left short (by norm_num : (0 : ℝ) ≤ 4)).trans change.spec.long)
  have old := linear_cost_bound high change.spec.pos.le change.spec.small low short change.spec.mass.2
  have fresh := linear_cost_bound high change.positive.le change.tiny low short change.newMass.2
  have tiny : 6 * eps * width ^ 3 * (∑ idx ∈ smallSet params count, ‖params idx‖ ^ 2) ≤
      width / base ^ 87 := by
    rw [change.spec.damping, pow_succ width 2]
    refine le_trans (b := 6 * (1 / base ^ 100) * ((2 * base ^ 51) ^ 2 * width) * (84 / base ^ 90))
      (by gcongr; exact roots.2) ?_
    field_simp
    unfold Huge at high
    linarith
  have moved : (bigSet params count).card * eps ^ 3 * width ^ 3 ≤ width / base ^ 87 := by
    rw [change.spec.damping, pow_succ width 2]
    refine le_trans (b := 84 * base ^ 90 * (1 / base ^ 100) ^ 3 * ((2 * base ^ 51) ^ 2 * width))
      (by gcongr; exact roots.1) ?_
    field_simp
    linarith [high.big (expon := 21) (by decide)]
  have added : count * extra ^ 3 * width ^ 3 ≤ width / base ^ 87 := by
    have extraPos := change.thin
    rw [change.spec.number, pow_succ width 2]
    refine le_trans (b := base ^ 90 * (4 / base ^ 95) ^ 3 * ((2 * base ^ 51) ^ 2 * width))
      (by gcongr; exact change.extraRange.2) ?_
    field_simp
    linarith [high.big (expon := 6) (by decide)]
  have bias : ((dim : ℝ) * rate + residualMass params count) * (eps + eps ^ 2 * width ^ 3) ≤
      2 * (width / base ^ 87) := by
    have fee : dim * rate + residualMass params count ≤ 7 := by
      linarith [change.spec.mass.2, (residualMass_bounds change.profile count).2]
    rw [change.spec.damping, pow_succ width 2]
    calc
      _ ≤ 7 * ((1 / base ^ 100) * width + (1 / base ^ 100) ^ 2 * ((2 * base ^ 51) ^ 2 * width)) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) one
      _ ≤ _ := by
        rw [mul_add, two_mul (width / base ^ 87)]
        apply add_le_add
        · field_simp
          linarith [high.big (expon := 13) (by decide)]
        · field_simp
          linarith [high.big (expon := 11) (by decide)]
  refine basic.trans (le_trans (b := 7 * (width / base ^ 87)) ?_ ?_)
  · linarith only [tiny, old, fresh, moved, added, bias]
  · change _ ≤ width / base ^ 86
    field_simp
    unfold Huge at high
    linarith

theorem Adjustment.local_identity (hp : 0 ≤ point.re) (near : ‖point‖ ≤ base ^ 51) :
    fraction (dim + count) newRate (adjustedPacket params eps count extra) point =
      Complex.exp (correction params rate newRate eps count extra point) *
      fraction dim rate (packet params) (displace eps point) := by
  apply correction_exp change.profile.soft change.spec.damp.1.le change.thin.le hp
  · apply one_minus_ne
    rw [norm_mul, Complex.norm_of_nonneg change.positive.le]
    exact (mul_le_mul change.le_rate ((le_add_of_nonneg_left zero_le_one).trans
      (near_width change.spec.high near)) (norm_nonneg _) change.spec.pos.le).trans change.slow
  · apply one_minus_ne
    rw [norm_mul, Complex.norm_of_nonneg change.spec.pos.le]
    have short := (displace_size ⟨change.spec.damp.1.le, change.spec.damp.2⟩ hp).trans
      (near_width change.spec.high near)
    exact (mul_le_mul_of_nonneg_left short change.spec.pos.le).trans change.slow

theorem Adjustment.local_close (hp : 0 ≤ point.re) (near : ‖point‖ ≤ base ^ 51) :
    let prior := normalized dim rate (packet params) (displace eps point)
    let next := normalized (dim + count) newRate (adjustedPacket params eps count extra) point
    ‖next - prior‖ ≤ 6 * ((1 + ‖point‖) / base ^ 86) * ‖prior‖ := by
  let ratio := correction params rate newRate eps count extra
  have high := change.spec.high
  have pos := high.pos
  have small : ‖ratio point - ratio 1‖ ≤ 3 * ((1 + ‖point‖) / base ^ 86) := by
    have first := change.error_bound hp near
    have second := change.error_bound (point := 1) (by simp) (by rw [norm_one]; exact one_le_pow₀ high.one)
    rw [norm_one] at second
    refine (norm_sub_le _ _).trans ((add_le_add first second).trans ?_)
    field_simp
    linarith [norm_nonneg point]
  have tiny : 3 * ((1 + ‖point‖) / base ^ 86) ≤ 1 := by
    apply le_trans (b := 3 * ((2 * base ^ 51) / base ^ 86))
    · gcongr
      exact near_width high near
    field_simp
    linarith [high.big (expon := 35) (by decide)]
  have eq : normalized (dim + count) newRate (adjustedPacket params eps count extra) point =
      Complex.exp (ratio point - ratio 1) * normalized dim rate (packet params) (displace eps point) := by
    rw [normalized, normalized, change.local_identity hp near,
      change.local_identity (point := 1) (by simp) (by rw [norm_one]; exact one_le_pow₀ high.one),
      displace_one change.spec.damp.1.le, Complex.exp_sub, div_mul_div_comm]
  dsimp only
  rw [eq, ← sub_one_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (Complex.norm_exp_sub_one_le (small.trans tiny)).trans
  linarith

end Excitation
