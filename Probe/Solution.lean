module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

theorem Excitation.probe {dim : ℕ} (initial : EuclideanSpace ℝ (Fin dim))
    (start stop : ℝ) (ordered : start ≤ stop) :
    ‖initial‖ ≤ Real.exp (∫ _time in start..stop, (1 : ℝ)) * ‖initial‖ := by
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.exp_le_exp.mpr
    (sub_nonneg.mpr ordered) |>.trans' Real.exp_zero.ge)

#print axioms Excitation.probe
