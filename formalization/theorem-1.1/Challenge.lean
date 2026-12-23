module

public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The critical excitation ratio for arbitrarily fast stabilization

Theorem 1.1 of Haibo Lu, version 1.0.0, 2026-12-23. A single sequence
classifies arbitrarily fast decay for every controllable real single-input
pair. The scaled loss converges to a number strictly above one. A total
algorithm encloses both the limit and an entire tail at each rational precision.
The final declaration records the independently specified statement. The theorem is proved in Solution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Excitation

/-- The real Euclidean state space in the specified dimension. -/
abbrev State (dim : ℕ) := EuclideanSpace ℝ (Fin dim)

/-- A constant real square matrix acting on the state space. -/
abbrev Plant (dim : ℕ) := State dim →L[ℝ] State dim

/-- A constant real feedback row. -/
abbrev Row (dim : ℕ) := State dim →L[ℝ] ℝ

variable {dim : ℕ}

/-- Kalman controllability of a single input. The first dim iterates of the
input column are linearly independent, hence form a basis. -/
def Controllable (plant : Plant dim) (input : State dim) : Prop :=
  LinearIndependent ℝ (fun idx : Fin dim => (plant ^ idx.val) input)

/-- A Lebesgue measurable signal on the nonnegative half-line with values
in the unit interval at every nonnegative time. Negative times are unused. -/
def Signal (signal : ℝ → ℝ) : Prop :=
  AEMeasurable signal (volume.restrict (Ici 0)) ∧
    ∀ time ≥ 0, signal time ∈ Icc (0 : ℝ) 1

/-- Persistent excitation (1.1) tests every sliding window of the given length. -/
def PE (window ratio : ℝ) (signal : ℝ → ℝ) : Prop :=
  Signal signal ∧ ∀ start ≥ 0,
    ratio * window ≤ ∫ time in start..start + window, signal time

/-- Integral form of (1.2) with a prescribed initial state. The identity on
all subintervals specifies the absolutely continuous solution. -/
def Trajectory (plant : Plant dim) (input : State dim) (gain : Row dim)
    (signal : ℝ → ℝ) (start stop : ℝ) (initial : State dim) (path : ℝ → State dim) : Prop :=
  ContinuousOn path (Icc start stop) ∧ path start = initial ∧
    ∀ left right, start ≤ left → left ≤ right → right ≤ stop →
      path right - path left = ∫ time in left..right,
        plant (path time) - (signal time * gain (path time)) • input

/-- Uniform bound (1.3) in Euclidean norm, tested on every initial vector.
The gain and finite prefactor precede the signal and both time quantifiers.
Existence of the solution is required alongside the estimate. -/
def Attainable (plant : Plant dim) (input : State dim) (window ratio rate : ℝ) : Prop :=
  ∃ (gain : Row dim) (prefactor : ℝ), 0 ≤ prefactor ∧
    ∀ signal, PE window ratio signal → ∀ start stop, 0 ≤ start → start ≤ stop →
      ∀ initial : State dim,
        (∃ path, Trajectory plant input gain signal start stop initial path) ∧
        ∀ path, Trajectory plant input gain signal start stop initial path →
          ‖path stop‖ ≤ prefactor * Real.exp (-rate * (stop - start)) * ‖initial‖

/-- Every real target rate is attainable, with new feedback allowed at each rate.
This is equivalent to the supremum of attainable rates being positive infinity. -/
def ArbitrarilyFast (plant : Plant dim) (input : State dim) (window ratio : ℝ) : Prop :=
  ∀ rate : ℝ, Attainable plant input window ratio rate

/-- Equation (1.4), including the dimension-one endpoint, positivity from
dimension two onwards and the finite upper bound at equality. -/
def Critical (gamma : ℕ → ℝ) : Prop :=
  gamma 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      gamma dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < gamma dim) ∧
      ∀ (plant : Plant dim) (input : State dim), Controllable plant input →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            ArbitrarilyFast plant input window ratio ↔ gamma dim < ratio) ∧
          ∃ bound : ℝ, ∀ rate : ℝ,
            Attainable plant input window (gamma dim) rate → rate ≤ bound

/-- Lower and upper numerators, common denominator and first dimension. -/
abbrev BracketCode := ℕ × ℕ × ℕ × ℕ

/-- A closed rational interval of strictly smaller length than the requested
precision containing the limit and every scaled loss from its first index on. -/
def Encloses (gamma : ℕ → ℝ) (limit : ℝ) (tolerance : ℚ) (output : BracketCode) : Prop :=
  let (leftNum, rightNum, denom, first) := output
  let lower : ℚ := leftNum / (denom : ℚ)
  let upper : ℚ := rightNum / (denom : ℚ)
  0 < denom ∧ 0 < first ∧ lower ≤ upper ∧ upper - lower < tolerance ∧
    limit ∈ Icc (lower : ℝ) (upper : ℝ) ∧
    ∀ dim : ℕ, first ≤ dim →
      (dim : ℝ) * (1 - gamma dim) ∈ Icc (lower : ℝ) (upper : ℝ)

/-- One total computable function works on every representation of a positive
rational as the quotient of two positive natural numbers. -/
def Effective (gamma : ℕ → ℝ) (limit : ℝ) : Prop :=
  ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
    ∀ numerator denominator : ℕ, 0 < numerator → 0 < denominator →
      Encloses gamma limit (numerator / (denominator : ℚ)) (algorithm (numerator, denominator))

/-- The whole of Theorem 1.1. The thresholds, limit in (1.5), and effective
enclosures all refer to the same sequence and the same real limit. -/
def MainResult : Prop :=
  ∃ (gamma : ℕ → ℝ) (limit : ℝ), Critical gamma ∧ 1 < limit ∧
    Filter.Tendsto (fun dim : ℕ => (dim : ℝ) * (1 - gamma dim))
      Filter.atTop (nhds limit) ∧
    Effective gamma limit

end Excitation

theorem Excitation.theorem_1_1 : Excitation.MainResult := by sorry
