module

public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

theorem Excitation.computation_probe :
    ∃ choose : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ, Computable choose ∧
      ∀ input, (choose input).2.2.1 = input.2 ∧ (choose input).2.2.2 = input.1 := by
  exact ⟨fun input => (1, 2, input.2, input.1), (Computable.const 1).pair
    ((Computable.const 2).pair (Computable.snd.pair Computable.fst)), fun _ => ⟨rfl, rfl⟩⟩
