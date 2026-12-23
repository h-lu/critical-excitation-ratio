module

public import Analysis46.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Matrix Polynomial
variable {m n : ℕ} {k : Gain m} {s c : ℝ} {p : Fin (m+1) → ℂ}

theorem delta_deriv (D : Op m) : HasDerivAt (delta D) (-(mat D).trace) 0 := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℂ[X] := 1 + (Polynomial.X : ℂ[X]) • (-mat D).map C
  have eq : (fun z => M.det.eval z) = delta D := by
    funext z
    change evalRingHom z M.det = _
    rw [RingHom.map_det,delta]
    apply congrArg Matrix.det
    ext i j
    change eval z (M i j) = _
    simp [M,Matrix.one_apply,pencil,apply_ite,sub_eq_add_neg]
    exact mul_comm ..
  have h := M.det.hasDerivAt (0:ℂ)
  rw [eq] at h
  unfold M at h
  rw [Matrix.derivative_det_one_add_X_smul,Matrix.trace_neg] at h
  exact h

theorem trace_row (k : Gain m) (b : X m) : (mat (k.smulRight b)).trace = k b := by
  rw [← row_vec]
  simp [Matrix.trace,Matrix.diag_apply,mat_apply,dotProduct,row,vec]

theorem packet_deriv (p : Fin n → ℂ) :
    HasDerivAt (packet p) (∑ i, p i) 0 := by
  have h (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun z => 1+p i*z) (p i) (0:ℂ) := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (p i)).const_add 1
  simpa [packet] using! HasDerivAt.fun_finsetProd h

theorem advance_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (advance m s) (-(((m+1:ℕ):ℂ)/(reach m s:ℂ))) 0 := by
  have h := (((hasDerivAt_id' (0:ℂ)).div_const (reach m s:ℂ)).const_sub 1).pow (m+1)
  simpa [advance,Pi.pow_def,div_eq_mul_inv] using! h

theorem Frame.trace (f : Frame k s c) (sp : Spectrum k p) :
    ((m+1:ℕ):ℝ) / reach m s + ∑ j, (moved s p j).re = f.out f.col := by
  have ha := delta_deriv f.drive
  have hb := delta_deriv f.brake
  rw [f.det_drive] at ha
  rw [f.det_brake sp] at hb
  have eq := ha.unique (advance_deriv m s)
  have e := hb.unique (packet_deriv _)
  rw [f.rank,mat_add,trace_add,trace_row] at eq
  have id : ((m+1:ℕ):ℂ) / (reach m s:ℂ) + ∑ j, moved s p j = f.out f.col := by
    rw [← e,← neg_inj,neg_add,eq.symm]
    ring
  have val := congrArg Complex.re id
  rw [Complex.add_re,Complex.re_sum,Complex.ofReal_re,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,Complex.ofReal_re] at val
  exact val

theorem Frame.sum_upper (f : Frame k s c) (sp : Spectrum k p) :
    ∑ j, (moved s p j).re ≤ shiftBound s c - 1 := by
  have one : 1 ≤ ((m+1:ℕ):ℝ) / reach m s := by
    rw [le_div_iff₀ (f.small.reach_pos m),one_mul,reach]
    exact sub_le_self _ f.small.1.le
  linarith [f.trace sp,f.trace_upper]

end Pricing
