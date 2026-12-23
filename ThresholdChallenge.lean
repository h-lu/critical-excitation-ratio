module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Excitation

abbrev State (dim : ℕ) := EuclideanSpace ℝ (Fin dim)
abbrev Plant (dim : ℕ) := State dim →L[ℝ] State dim
abbrev Row (dim : ℕ) := State dim →L[ℝ] ℝ

variable {dim : ℕ}

def Controllable (plant : Plant dim) (input : State dim) : Prop :=
  LinearIndependent ℝ (fun idx : Fin dim => (plant ^ idx.val) input)

def Signal (signal : ℝ → ℝ) : Prop :=
  AEMeasurable signal (volume.restrict (Ici 0)) ∧
    ∀ time ≥ 0, signal time ∈ Icc (0 : ℝ) 1

def PE (window ratio : ℝ) (signal : ℝ → ℝ) : Prop :=
  Signal signal ∧ ∀ start ≥ 0,
    ratio * window ≤ ∫ time in start..start + window, signal time

def Trajectory (plant : Plant dim) (input : State dim) (gain : Row dim)
    (signal : ℝ → ℝ) (start stop : ℝ) (initial : State dim) (path : ℝ → State dim) : Prop :=
  ContinuousOn path (Icc start stop) ∧ path start = initial ∧
    ∀ left right, start ≤ left → left ≤ right → right ≤ stop →
      path right - path left = ∫ time in left..right,
        plant (path time) - (signal time * gain (path time)) • input

def Attainable (plant : Plant dim) (input : State dim) (window ratio rate : ℝ) : Prop :=
  ∃ (gain : Row dim) (prefactor : ℝ), 0 ≤ prefactor ∧
    ∀ signal, PE window ratio signal → ∀ start stop, 0 ≤ start → start ≤ stop →
      ∀ initial : State dim,
        (∃ path, Trajectory plant input gain signal start stop initial path) ∧
        ∀ path, Trajectory plant input gain signal start stop initial path →
          ‖path stop‖ ≤ prefactor * Real.exp (-rate * (stop - start)) * ‖initial‖

def ArbitrarilyFast (plant : Plant dim) (input : State dim) (window ratio : ℝ) : Prop :=
  ∀ rate : ℝ, Attainable plant input window ratio rate

def Threshold : Prop :=
  ∃ gamma : ℕ → ℝ, gamma 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      gamma dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < gamma dim) ∧
      ∀ (plant : Plant dim) (input : State dim), Controllable plant input →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            ArbitrarilyFast plant input window ratio ↔ gamma dim < ratio) ∧
          ∃ bound : ℝ, ∀ rate : ℝ,
            Attainable plant input window (gamma dim) rate → rate ≤ bound

end Excitation

theorem_wanted Excitation.theorem_1_1_threshold : Excitation.Threshold
