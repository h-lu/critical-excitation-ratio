module

public import Excitation.LargeRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

variable {order : ℕ} {ratio : ℝ}

theorem Gauge.norming_point (measure : Gauge (Chain order)) (readout : Readout order)
    {test : Chain order} (nontrivial : 0 < readout test) :
    ∃ point, measure.size point = 1 ∧ 0 < readout point ∧
      Supports measure.size point ((readout point)⁻¹ • readout) ∧
      ∀ other, readout other ≤ readout point * measure.size other := by
  let surface := {point | measure.size point = 1}
  have compact : IsCompact surface := by
    refine (isCompact_closedBall (0 : Chain order) measure.inverse).of_isClosed_subset
      (isClosed_eq measure.lipschitz.continuous continuous_const) ?_
    intro point member
    apply mem_closedBall_zero_iff.mpr
    exact (measure.norm_le point).trans_eq (by rw [show measure.size point = 1 from member, mul_one])
  have normalize {point : Chain order} (nonzero : point ≠ 0) :
      (measure.size point)⁻¹ • point ∈ surface := by
    have pos := measure.positive nonzero
    exact (measure.scale _ (inv_pos.mpr pos).le).trans (inv_mul_cancel₀ pos.ne')
  have ht : test ≠ 0 := by intro eq; simp [eq] at nontrivial
  obtain ⟨point, unit, maximizes⟩ := compact.exists_isMaxOn ⟨_, normalize ht⟩ readout.continuous.continuousOn
  have hp : 0 < readout point := by
    apply lt_of_lt_of_le _ (maximizes (normalize ht))
    rw [map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (measure.positive ht)) nontrivial
  have inequality (other : Chain order) : readout other ≤ readout point * measure.size other := by
    by_cases zero : other = 0
    · rw [zero, map_zero]
      exact mul_nonneg hp.le (measure.nonneg _)
    have bound : readout ((measure.size other)⁻¹ • other) ≤ readout point := maximizes (normalize zero)
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (measure.positive zero), mul_comm] at bound
    exact bound
  refine ⟨point, unit, ⟨hp, ⟨?_, ?_⟩, inequality⟩⟩
  · rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.ne']
    exact Eq.symm unit
  · intro other
    rw [smul_apply, smul_eq_mul, inv_mul_le_iff₀ hp]
    exact inequality _

theorem Weighted.positive (paid : Weighted order ratio) : 0 < ratio := by
  obtain ⟨gain, measure, price, margin, hp, hm, growth⟩ := paid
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
  have inequality := (growth _ _ support).1
  rw [fixed, map_zero] at inequality
  exact pos_of_mul_pos_right (hm.trans_le (sub_nonneg.mp
    (nonneg_of_mul_nonneg_left inequality (measure.positive nonzero)))) hp.le

private theorem obstruction_arithmetic {price margin height velocity peak base speed : ℝ}
    (hp : 0 < price) (hm : 0 < margin) (hh : 0 < height) (hn : 0 < peak)
    (active : velocity ≤ (price * ratio - margin - price) * height)
    (compare : -(price * height + 4 * velocity) ≤ peak)
    (definition : -(price * base + 4 * speed) = peak)
    (off : -(price * speed) ≤ (price * ratio - margin) * peak)
    (symmetry : -base ≤ height) : 1 / 8 < ratio := by
  by_contra! small
  have proportion := mul_le_mul_of_nonneg_left small hp.le
  have slope : price * ratio - margin - price ≤ -(7 / 8) * price := by linarith
  have cost : price * ratio - margin ≤ price / 8 := by linarith
  have large : 5 / 2 * (price * height) ≤ peak := by
    linarith [mul_le_mul_of_nonneg_right slope hh.le]
  have limited : price * peak ≤ 2 * (price * (price * height)) := by
    have pre : price * peak ≤ price * (price * height) + (price * peak) / 2 := by
      have first := mul_le_mul_of_nonneg_left symmetry hp.le
      have step : peak ≤ price * height - 4 * speed := by linarith
      linarith [mul_le_mul_of_nonneg_right cost hn.le, mul_le_mul_of_nonneg_left step hp.le]
    linarith
  linarith [mul_le_mul_of_nonneg_left large hp.le, mul_pos hp (mul_pos hp hh)]

theorem Weighted.separated (paid : Weighted (order + 1) ratio) : 1 / 8 < ratio := by
  obtain ⟨gain, measure, price, margin, hp, hm, growth⟩ := paid
  let pen : Readout (order + 1) := coordinate (Fin.last order).castSucc
  let last : Readout (order + 1) := coordinate (Fin.last (order + 1))
  let test : Chain (order + 1) := Pi.single (Fin.last order).castSucc 1
  have htest : 0 < pen test := by simp [pen, test]
  obtain ⟨point, unit, height, support, bound⟩ := measure.norming_point pen htest
  have active := (growth _ _ support).2
  have derivative (state : Chain (order + 1)) : pen (shift _ state) = last state := by
    simp [pen, last]
  have independent : pen (actuator _) = 0 := actuator_early _
  rw [smul_apply, smul_eq_mul, inv_mul_le_iff₀ height, unit, mul_one, map_sub, derivative,
    map_smul, independent, smul_eq_mul, mul_zero, sub_zero, mul_comm] at active
  let tilted : Readout (order + 1) := -(price • pen + (4 : ℝ) • last)
  have eval (state : Chain (order + 1)) : tilted state = -(price * pen state + 4 * last state) := by
    simp [tilted]
  have htilt : 0 < tilted (-actuator _) := by
    rw [eval, map_neg, independent]
    norm_num [last]
  obtain ⟨other, normalized, peak, support', bound'⟩ := measure.norming_point tilted htilt
  have off := (growth _ _ support').1
  rw [smul_apply, smul_eq_mul, inv_mul_le_iff₀ peak, normalized, mul_one, mul_comm (tilted other),
    eval (shift _ other), derivative, show last (shift _ other) = 0 from shift_last _,
    mul_zero, add_zero] at off
  have compare := bound' point
  rw [unit, mul_one, eval point] at compare
  have symmetry := bound (-other)
  rw [map_neg, measure.symmetric, normalized, mul_one] at symmetry
  exact obstruction_arithmetic hp hm height peak active compare (eval other).symm off symmetry

end Excitation
