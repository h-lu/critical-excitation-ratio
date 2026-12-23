module

public import Excitation.Semantics
public import Mathlib.Computability.Partrec

@[expose] public section
noncomputable section
open Set
namespace Excitation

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

abbrev BracketCode := ℕ × ℕ × ℕ × ℕ

def Encloses (gamma : ℕ → ℝ) (limit : ℝ) (tolerance : ℚ) (output : BracketCode) : Prop :=
  let (leftNum, rightNum, denom, first) := output
  let lower : ℚ := leftNum / (denom : ℚ)
  let upper : ℚ := rightNum / (denom : ℚ)
  0 < denom ∧ 0 < first ∧ lower ≤ upper ∧ upper - lower < tolerance ∧
    limit ∈ Icc (lower : ℝ) (upper : ℝ) ∧
    ∀ dim : ℕ, first ≤ dim →
      (dim : ℝ) * (1 - gamma dim) ∈ Icc (lower : ℝ) (upper : ℝ)

def Effective (gamma : ℕ → ℝ) (limit : ℝ) : Prop :=
  ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
    ∀ numerator denominator : ℕ, 0 < numerator → 0 < denominator →
      Encloses gamma limit (numerator / (denominator : ℚ)) (algorithm (numerator, denominator))

def MainResult : Prop :=
  ∃ (gamma : ℕ → ℝ) (limit : ℝ), Critical gamma ∧ 1 < limit ∧
    Filter.Tendsto (fun dim : ℕ => (dim : ℝ) * (1 - gamma dim))
      Filter.atTop (nhds limit) ∧
    Effective gamma limit

end Excitation
