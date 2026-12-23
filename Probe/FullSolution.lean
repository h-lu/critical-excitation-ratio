module

public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.ODE.ExistUnique

public section

theorem Excitation.computation_probe :
    ∃ choose : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ, Computable choose ∧
      ∀ input, (choose input).2.2.1 = input.2 ∧ (choose input).2.2.2 = input.1 := by
  refine ⟨fun input => (input.1, input.2, input.2, input.1), ?_, fun _ => ⟨rfl, rfl⟩⟩
  exact Computable.fst.pair (Computable.snd.pair (Computable.snd.pair Computable.fst))

#print axioms Excitation.computation_probe
