module

public import Excitation.FullModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

def lossValue (dim : ℕ) : ℝ := (dim : ℝ) * (1 - gamma dim)

def unitPrice (dim : ℕ) : ℝ := (lossValue dim)⁻¹

theorem lossValue_pos {dim : ℕ} (positive : 0 < dim) : 0 < lossValue dim :=
  mul_pos (by exact_mod_cast positive) (sub_pos.mpr (gamma_lt_one _))

theorem unitPrice_pos {dim : ℕ} (positive : 0 < dim) : 0 < unitPrice dim :=
  inv_pos.mpr (lossValue_pos positive)

theorem critical_gamma : Critical gamma :=
  ⟨gamma_one, fun dim positive =>
    ⟨(gamma_spec dim).1, (gamma_spec dim).2, fun _ _ controlled _ hw =>
      ⟨fun _ allowed => threshold_iff positive controlled hw allowed,
        threshold_ceiling positive controlled hw⟩⟩⟩

variable {order : ℕ} {price base : ℝ}

def Priced (order : ℕ) (base price : ℝ) : Prop :=
  ∃ (gain : Readout order) (measure : Gauge (Chain order)),
    ∀ point row, Supports measure.size point row →
      row (shift order point + base • point) ≤ price * measure.size point ∧
      row (shift order point + base • point - gain point • actuator order) ≤ 0

theorem Priced.lower (paid : Priced order base price) : base ≤ price := by
  obtain ⟨gain, measure, bound⟩ := paid
  let point : Chain order := Pi.single 0 1
  have nonzero : point ≠ 0 := by
    intro eq
    have value := congrFun eq 0
    simp [point] at value
  have fixed : shift order point = 0 := by
    funext idx
    cases idx using Fin.lastCases with
    | last => simp
    | cast idx => simp [point]
  obtain ⟨row, support⟩ := measure.support point
  have fact := (bound point row support).1
  rw [fixed, zero_add, map_smul, smul_eq_mul, support.1] at fact
  exact le_of_mul_le_mul_right fact (measure.positive nonzero)

theorem Priced.bound (paid : Priced order base price) (pos : 0 < base) :
    ((order + 1 : ℕ) : ℝ) * base * unitPrice (order + 1) ≤ price := by
  have price_pos := pos.trans_le paid.lower
  have comparison : base ≤ price * (1 - gamma (order + 1)) := by
    by_contra! strict
    apply lt_irrefl (gamma (order + 1))
    apply weighted_iff.mp
    obtain ⟨gain, measure, bound⟩ := paid
    refine ⟨gain, measure, price, base - price * (1 - gamma (order + 1)),
      price_pos, sub_pos.mpr strict, ?_⟩
    intro point row support
    obtain ⟨first, last⟩ := bound point row support
    rw [map_add, map_smul, smul_eq_mul, support.1] at first
    rw [map_sub, map_add, map_smul, smul_eq_mul, support.1] at last
    rw [map_sub]
    constructor <;> linarith
  rw [unitPrice, ← div_eq_mul_inv, div_le_iff₀ (lossValue_pos (Nat.succ_pos _)), lossValue]
  rw [mul_left_comm price]
  exact mul_le_mul_of_nonneg_left comparison (by positivity)

theorem priced_of_gt (pos : 0 < base)
    (high : ((order + 1 : ℕ) : ℝ) * base * unitPrice (order + 1) < price) :
    Priced order base price := by
  have price_pos : 0 < price := lt_trans (mul_pos (by positivity) (unitPrice_pos (Nat.succ_pos _))) high
  rw [unitPrice, ← div_eq_mul_inv, div_lt_iff₀ (lossValue_pos (Nat.succ_pos _)),
    lossValue, mul_left_comm price] at high
  have strict := lt_of_mul_lt_mul_left high (by positivity)
  have above : gamma (order + 1) < 1 - base / price := by
    rw [lt_sub_comm, div_lt_iff₀ price_pos, mul_comm]
    exact strict
  obtain ⟨gain, measure, cost, margin, hc, hm, budget⟩ := weighted_iff.mpr above
  let speed := price / cost
  have positive : 0 < speed := div_pos price_pos hc
  let change := dilate order speed positive
  let adjusted := speed ^ (order + 1) • gain.comp change.toContinuousLinearMap
  refine ⟨adjusted, measure.pull change, ?_⟩
  intro point row support
  let pushed := row.comp change.symm.toContinuousLinearMap
  have pushed_apply (other : Chain order) : pushed (change other) = row other := by
    simp [pushed]
  have supports : Supports measure.size (change point) pushed := by
    refine ⟨(pushed_apply point).trans support.1, fun other => ?_⟩
    simpa [Gauge.pull, pushed] using support.2 (change.symm other)
  obtain ⟨off, active⟩ := budget _ _ supports
  have step : change (shift order point) = speed • shift order (change point) :=
    dilate_shift positive _
  have action : change (adjusted point • actuator order) =
      speed • (gain (change point) • actuator order) := by
    rw [map_smul]
    change (speed ^ (order + 1) * gain (change point)) •
      dilate order speed positive (actuator order) = _
    rw [dilate_actuator, ← mul_smul, ← mul_smul, pow_succ]
    congr 1
    field_simp
  have reform : price = speed * cost := (div_mul_cancel₀ _ hc.ne').symm
  have expense : speed * (cost * (1 - base / price) - margin) =
      price - base - speed * margin := by
    rw [mul_sub, ← mul_assoc, ← reform, mul_sub, mul_one, mul_div_cancel₀ _ price_pos.ne']
  have move : row (shift order point) = speed * pushed (shift order (change point)) := by
    rw [← pushed_apply, step, map_smul, smul_eq_mul]
  have run : row (adjusted point • actuator order) =
      speed * pushed (gain (change point) • actuator order) := by
    rw [← pushed_apply, action, map_smul, smul_eq_mul]
  rw [map_sub, map_add, map_smul, smul_eq_mul, support.1, move, run]
  change _ + base * measure.size (change point) ≤ price * measure.size (change point) ∧
    _ + base * measure.size (change point) - _ ≤ 0
  have first := mul_le_mul_of_nonneg_left off positive.le
  have last := mul_le_mul_of_nonneg_left active positive.le
  rw [← mul_assoc, expense] at first
  rw [map_sub, ← mul_assoc, mul_sub speed _ cost, expense, ← reform] at last
  have saved := mul_nonneg (mul_pos positive hm).le (measure.nonneg (change point))
  constructor <;> linarith

end Excitation
