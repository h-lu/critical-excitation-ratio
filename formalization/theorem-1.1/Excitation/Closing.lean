module

public import Excitation.Pattern
public import Excitation.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {off full mat : EndChain order} {template : Control}
  {ratio price rate tax duration mass length cost penalty extra : ℝ}

inductive Runs (off full : EndChain order) : Control → ℝ → EndChain order → Prop where
  | empty : Runs off full Control.active 0 1
  | atom {duration level : ℝ} (nonneg : 0 ≤ duration) (allowed : level ∈ Icc (0 : ℝ) 1) :
      Runs off full (Control.fixed level allowed) duration (evolve (mix off full level) duration)
  | append {early late : ℝ} {front tail : Control} {first last : EndChain order}
      (left : Runs off full front early first) (right : Runs off full tail late last) :
      Runs off full (Control.join early front tail) (early + late) (last * first)

theorem Runs.nonneg {control : Control} (runs : Runs off full control duration mat) :
    0 ≤ duration := by
  induction runs with
  | empty => exact le_rfl
  | atom nonneg _ => exact nonneg
  | append _ _ first second => exact add_nonneg first second

theorem Walk.runs (motion : Walk off full duration mass mat) :
    ∃ control, Runs off full control duration mat ∧ control.area duration = mass := by
  induction motion with
  | atom nonneg allowed => exact ⟨_, .atom nonneg allowed, Control.area_fixed _ _ _⟩
  | append left right ihLeft ihRight =>
    obtain ⟨_, first, rfl⟩ := ihLeft
    obtain ⟨_, last, rfl⟩ := ihRight
    exact ⟨_, first.append last, Control.area_join left.nonneg right.nonneg⟩

def Boost (off full : EndChain order) (template : Control) (length cost : ℝ) : Prop :=
  ∀ tail : EndChain order, ∃ control mat, Runs off full control length mat ∧
    control.Covers template length ∧ exp cost * ‖tail‖ ≤ ‖tail * mat‖

theorem Walk.boost (motion : Walk off full duration mass mat) (connections : Connects off full tax)
    (high : exp cost ≤ ‖mat‖) :
    ∃ pattern, Boost off full pattern (duration + 1) (-tax + cost) ∧
      pattern.area (duration + 1) = mass := by
  obtain ⟨control, run, transmitted⟩ := motion.runs
  refine ⟨Control.join duration control .blank, fun tail => ?_, ?_⟩
  · obtain ⟨_, bridge, path, grows⟩ := connections mat tail
    obtain ⟨filler, segment, _⟩ := path.runs
    refine ⟨_, _, run.append segment,
      (control.self_covers _).join (filler.covers_blank _), ?_⟩
    rw [exp_add, ← mul_assoc tail]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high (exp_pos _).le)
      (norm_nonneg _)).trans grows
  · rw [Control.area_join motion.nonneg zero_le_one, transmitted]
    simp [Control.blank]

theorem Boost.append {other : Control} {late gain : ℝ} (left : Boost off full template length cost)
    (right : Boost off full other late gain) :
    Boost off full (Control.join length template other) (length + late) (cost + gain) := by
  intro tail
  obtain ⟨_, last, later, after, bound⟩ := right tail
  obtain ⟨_, first, earlier, before, estimate⟩ := left (tail * last)
  refine ⟨_, _, earlier.append later, before.join after, ?_⟩
  rw [exp_add, mul_assoc, ← mul_assoc tail]
  exact (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans estimate

theorem Boost.iterate (boost : Boost off full template length cost)
    (positive : 0 ≤ length) (count : ℕ) :
    ∃ control mat, Runs off full control (count * length) mat ∧ control.Cycle template length ∧
      exp (count * cost) ≤ ‖mat‖ := by
  induction count with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact ⟨_, _, .empty, Control.active_cycle template positive, by simp⟩
  | succ count ih =>
    obtain ⟨_, tail, run, cycle, lower⟩ := ih
    obtain ⟨_, first, earlier, covers, high⟩ := boost tail
    rw [Nat.cast_succ, add_comm (count : ℝ), add_mul, one_mul, add_mul, one_mul, exp_add]
    exact ⟨_, _, earlier.append run, cycle.prepend covers positive,
      (mul_le_mul_of_nonneg_left lower (exp_pos _).le).trans high⟩

def TestDecay (off full : EndChain order) (length ratio decay : ℝ) : Prop :=
  ∃ constant, ∀ count : ℕ, ∀ control mat, Runs off full control (count * length) mat →
    ∀ template, control.Cycle template length → ratio * length ≤ template.area length →
      ‖mat‖ ≤ exp (constant - count * decay)

theorem Boost.compare {decay : ℝ} (boost : Boost off full template length cost)
    (positive : 0 ≤ length) (budget : ratio * length ≤ template.area length)
    (upper : TestDecay off full length ratio decay) : cost ≤ -decay := by
  obtain ⟨constant, upper⟩ := upper
  by_contra! high
  obtain ⟨count, large⟩ := exists_nat_gt (constant / (cost + decay))
  obtain ⟨control, mat, run, cycle, lower⟩ := boost.iterate positive count
  have result := exp_le_exp.mp (lower.trans (upper count control mat run template cycle budget))
  linarith [(div_lt_iff₀ (show 0 < cost + decay by linarith)).mp large]

theorem Balanced.close {decay : ℝ} (balance : Balanced off full ratio price rate penalty length)
    (slow : Slow full) (connections : Connects off full tax) (positive : 0 ≤ extra)
    (oversupply : 3 * ratio + 1 ≤ (1 - ratio) * extra)
    (upper : TestDecay off full (length + 3 + extra) ratio decay) :
    rate * length - price - 1 - 2 * penalty - extra - 3 * tax ≤ -decay := by
  obtain ⟨early, late, leftMass, rightMass, first, last, left, right, rfl, floor, ceiling⟩ := balance
  have firstPos := left.1.nonneg
  have lastPos := right.1.nonneg
  obtain ⟨leftRef, front, leftArea⟩ := left.1.boost connections left.2
  obtain ⟨rightRef, back, rightArea⟩ := right.1.boost connections right.2
  obtain ⟨fillRef, fill, fillArea⟩ := (Walk.active off full positive).boost connections
    (slow extra positive)
  rw [show early + late + 3 + extra = early + 1 + (late + 1) + (extra + 1) by ring] at upper
  have budget : ratio * (early + 1 + (late + 1) + (extra + 1)) ≤
      (Control.join (early + 1 + (late + 1)) (Control.join (early + 1) leftRef rightRef)
        fillRef).area (early + 1 + (late + 1) + (extra + 1)) := by
    rw [Control.area_join (by linarith) (by linarith), Control.area_join (by linarith)
      (by linarith), leftArea, rightArea, fillArea]
    linarith
  have main := ((front.append back).append fill).compare (by linarith) budget upper
  unfold charge at main
  linarith

end Excitation
