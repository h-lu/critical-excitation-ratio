module

public import Excitation.PriceCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter
namespace Excitation

variable {dim order index scale : ℕ}

theorem candidate_index (high : Huge scale) (pos : 0 < dim) :
    ∃ index : ℕ, scale ≤ 10 * index ∧ index ≤ scale ∧
      index / (scale : ℝ) < unitPrice dim ∧ unitPrice dim ≤ ((index : ℝ) + 1) / scale := by
  let amount := unitPrice dim * scale
  have positive : 0 < amount := mul_pos (unitPrice_pos pos) high.pos
  have le : ⌈amount⌉₊ ≤ scale :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left high.pos.le (unitPrice_le_one pos))
  have nz := Nat.ceil_pos.mpr positive
  let index := ⌈amount⌉₊ - 1
  have eq : index + 1 = ⌈amount⌉₊ := Nat.sub_add_cancel nz
  have above : amount ≤ (index : ℝ) + 1 := by
    rw [← Nat.cast_add_one, eq]
    exact Nat.le_ceil _
  refine ⟨index, ?_, by omega, (div_lt_iff₀ high.pos).mpr ?_,
    (le_div_iff₀ high.pos).mpr above⟩
  · have small : 1 / 8 * (scale : ℝ) ≤ amount :=
      mul_le_mul_of_nonneg_right (unitPrice_floor pos) high.pos.le
    have claim : (scale : ℝ) ≤ 10 * index := by
      unfold Huge at high
      linarith
    exact_mod_cast claim
  · exact Nat.lt_ceil.mp (show index < ⌈amount⌉₊ by omega)

theorem enlarged_cost {price delta : ℝ} (cap : price ≤ 1)
    (step : delta ∈ Ioc (0 : ℝ) (1 / 1000)) :
    (1 + delta) * (price + 100 * (delta * (1 + delta))) ≤ price + 150 * delta := by
  have pos := step.1
  have sq : (1 + delta) ^ 2 ≤ 11 / 10 := by
    have le : 1 + delta ≤ 1001 / 1000 := by linarith [step.2]
    linarith [pow_le_pow_left₀ (by positivity) le 2]
  linarith only [mul_le_mul_of_nonneg_left cap pos.le, mul_le_mul_of_nonneg_left sq pos.le, pos]

theorem enlarged_ticket (high : Huge scale)
    (above : unitPrice (order + 1) ≤ ((index : ℝ) + 1) / scale) :
    ∃ larger : ℝ, (rootCode (order + 1) scale).value < larger ∧
      Ticket order larger (roofCode scale (index + 200)).value := by
  let delta := 1 / (scale : ℝ)
  let next := delta * (1 + delta)
  have step : delta ∈ Ioc (0 : ℝ) (1 / 1000) := high.stepSize
  have pos := step.1
  have gap : delta < next := by unfold next; nlinarith
  have small : next ∈ Ioc (0 : ℝ) (1 / 1000) := by
    have tiny : delta ≤ 1 / 1000000000000 := by simpa [delta] using high.tiny (expon := 1) (by decide)
    refine ⟨pos.trans gap, ?_⟩
    unfold next
    have le := mul_le_of_le_one_right pos.le (show delta ≤ 1 by linarith)
    linarith
  obtain ⟨gain, measure, good⟩ := trial_smooth small order
  have ticket : Ticket order (trialRoot (order + 1) next)
      (trialCeiling (unitPrice (order + 1)) next) := ⟨gain, measure, good.1⟩
  refine ⟨trialRoot (order + 1) next, ?_, ?_⟩
  · rw [rootCode_eq high (Nat.succ_pos _), trialRoot, trialRoot]
    exact add_lt_add_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left gap (by norm_num : (0 : ℝ) < 4)) (by positivity)) _
  apply ticket.mono
  rw [roofCode_eq high, Nat.cast_add, Nat.cast_ofNat]
  have low : unitPrice (order + 1) + 150 * delta ≤ ((index : ℝ) + 200) / scale := by
    rw [add_div] at above ⊢
    rw [show (200 : ℝ) / scale = 200 * delta by unfold delta; rw [mul_one_div]]
    change unitPrice (order + 1) ≤ (index : ℝ) / scale + delta at above
    linarith
  have inner := (enlarged_cost (unitPrice_le_one (Nat.succ_pos order)) step).trans low
  calc
    _ = 1 + 4 * delta * ((1 + delta) * (unitPrice (order + 1) + 100 * next)) := by
      unfold trialCeiling next
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left inner (by positivity)) _

theorem validate_exists (high : Huge scale) (pos : 0 < dim) :
    ∃ index length, validate dim scale index length = true := by
  cases dim with
  | zero => omega
  | succ order =>
    obtain ⟨index, first, last, below, above⟩ := candidate_index high pos
    have no : ¬ Ticket order (rootCode (order + 1) scale).value (roofCode scale index).value :=
      fun ticket => below.not_ge (sampled_bound high ticket)
    have root := rootCode_mem high pos
    have upper := roofCode_mem high (show index + 200 ≤ scale + 200 by omega)
    have lower := roofCode_mem high (show index ≤ scale + 200 by omega)
    obtain ⟨larger, gap, ticket⟩ := enlarged_ticket high above
    have yes := blockFound_eventually root upper gap ticket
    have excluded := allExcluded_eventually root.1 lower.1 no
    obtain ⟨length, accepted, rejected⟩ := (yes.and excluded).exists
    exact ⟨index, length, by simp [validate, first, last, accepted, rejected]⟩

end Excitation
