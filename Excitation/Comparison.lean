module

public import Excitation.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {base delta price : ℝ} {dim order target count : ℕ}

theorem Tall.size (tall : Tall base dim) (high : Huge base) : 1 < (dim : ℝ) := by
  have le := high.big (expon := 2000) (by decide)
  linarith [tall.long high]

theorem Tall.trial (tall : Tall base (order + 1)) (high : Huge base) :
    ∃ (gain : Readout order) (measure : Gauge (Chain order)) (root : ℝ),
      Shrunk root (trialCeiling (unitPrice (order + 1)) (1 / base)) (tighten (order + 1))
        gain measure ∧ 1 < root ∧
      ((order + 1 : ℕ) : ℝ) * slope root ∈ Icc (1 / base) 1 ∧
      4 * (1 / base) - 4 * (1 / base) ^ 2 ≤ 2 * (((order + 1 : ℕ) : ℝ) * slope root) := by
  have large := tall.size high
  have big : 1 / ((order + 1 : ℕ) : ℝ) ≤ (1 / base) ^ 2 := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (pow_pos high.pos _)
      ((high.monotone (by decide : 2 ≤ 2000)).trans (tall.long high))
  obtain ⟨_, _, smooth⟩ := trial_smooth high.stepSize order
  have range := tighten_mem large
  obtain ⟨gain, measure, trial⟩ := smooth.shrink ⟨range.1, range.2.le⟩
  have cost := trial_ceiling_mem ⟨(unitPrice_pos (Nat.succ_pos order)).le,
    unitPrice_le_one (Nat.succ_pos _)⟩ high.stepSize
  exact ⟨gain, measure, _, trial.mono (mul_le_of_le_one_left (zero_le_one.trans cost.1) range.2.le),
    trial_mass high.stepSize large big⟩

theorem price_from_ticket {other : ℝ} (hd : delta ∈ Ioc (0 : ℝ) (1 / 1000))
    (range : other ∈ Ioo (0 : ℝ) 1)
    (kept : 4 * delta - 4 * delta ^ 2 - 10 * delta ^ 5 ≤ 2 * (((target + 1 : ℕ) : ℝ) * other))
    (ticket : Ticket target (rootAt other) (trialCeiling price delta + delta ^ 3)) :
    unitPrice (target + 1) ≤ price + 110 * delta := by
  let amount := unitPrice (target + 1)
  have low : 0 < amount := unitPrice_pos (Nat.succ_pos _)
  have high : amount ≤ 1 := unitPrice_le_one (Nat.succ_pos _)
  have le : 2 * (((target + 1 : ℕ) : ℝ) * other) * amount ≤
      4 * delta * (price + 100 * delta) + delta ^ 3 := by
    have trial := ticket.bound (rootAt_large range)
    rw [trialCeiling] at trial
    have step := mul_le_mul_of_nonneg_left (rootAt_step range)
      (Nat.cast_nonneg (α := ℝ) (target + 1))
    have cost := mul_le_mul_of_nonneg_right step low.le
    unfold amount at *
    linarith
  have positive := hd.1
  have small : delta ≤ 1 := by linarith [hd.2]
  have e5 : delta ^ 5 ≤ delta ^ 2 := pow_le_pow_of_le_one positive.le small (by decide)
  have e3 : delta ^ 3 ≤ delta ^ 2 := pow_le_pow_of_le_one positive.le small (by decide)
  have step := (mul_le_mul_of_nonneg_right kept low.le).trans le
  have bound := mul_le_mul_of_nonneg_left high (show 0 ≤ 4 * delta ^ 2 + 10 * delta ^ 5 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4 * delta by positivity)
  change 4 * delta * amount ≤ _
  linarith [sq_nonneg delta]

theorem price_comparison_succ (high : Huge base) (countEq : (count : ℝ) = base ^ 90)
    (old : Tall base (order + 1)) (many : Tall base (target + 1)) :
    unitPrice (target + 1) ≤ unitPrice (order + 1) + 110 * (1 / base) := by
  obtain ⟨gain, measure, root, trial, large, mass, lower⟩ := old.trial high
  have cost := trial_ceiling_mem ⟨(unitPrice_pos (Nat.succ_pos order)).le,
    unitPrice_le_one (Nat.succ_pos _)⟩ high.stepSize
  obtain ⟨other, range, kept, ticket⟩ := trial.transplant high old many countEq
    (tighten_mem (old.size high)) cost large (tighten_eq (by positivity)).ge mass
  have same (idx : ℕ) : 1 / base ^ idx = (1 / base) ^ idx := by rw [div_pow, one_pow]
  rw [same 3] at ticket
  refine price_from_ticket high.stepSize range ?_ ticket
  rw [show 5 / base ^ 5 = 5 * (1 / base) ^ 5 by ring] at kept
  linarith

theorem price_comparison {left right scale : ℕ} (high : Huge scale)
    (old : Tall scale left) (many : Tall scale right) :
    unitPrice right ≤ unitPrice left + 110 * (1 / (scale : ℝ)) := by
  have first := old.positive high
  have last := many.positive high
  obtain ⟨order, rfl⟩ := Nat.exists_eq_succ_of_ne_zero first.ne'
  obtain ⟨target, rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.ne'
  exact price_comparison_succ (count := scale ^ 90) high (by push_cast; rfl) old many

theorem loss_sub_le {left right : ℕ} (hl : 0 < left) (hr : 0 < right) (pos : 0 ≤ delta)
    (cost : unitPrice right ≤ unitPrice left + delta) :
    lossValue left - lossValue right ≤ 64 * delta := by
  have first := lossValue_pos hl
  have last := lossValue_pos hr
  have identity : lossValue left - lossValue right =
      (unitPrice right - unitPrice left) * (lossValue left * lossValue right) := by
    unfold unitPrice
    field_simp
  have bound := mul_le_mul (lossValue_le_eight hl) (lossValue_le_eight hr) last.le
    (by norm_num : (0 : ℝ) ≤ 8)
  rw [identity]
  refine (mul_le_mul (by linarith : unitPrice right - unitPrice left ≤ delta) bound
    (mul_nonneg first.le last.le) pos).trans_eq ?_
  ring

theorem loss_comparison {left right scale : ℕ} (high : Huge scale)
    (old : Tall scale left) (many : Tall scale right) :
    dist (lossValue left) (lossValue right) ≤ 7040 / (scale : ℝ) := by
  have first := old.positive high
  have last := many.positive high
  have le := loss_sub_le first last (by positivity) (price_comparison high old many)
  have ge := loss_sub_le last first (by positivity) (price_comparison high many old)
  rw [Real.dist_eq, abs_le, show (7040 : ℝ) / scale = 64 * (110 * (1 / scale)) by ring]
  exact ⟨by linarith, le⟩

end Excitation
