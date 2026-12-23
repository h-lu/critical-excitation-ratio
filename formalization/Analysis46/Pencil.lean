module

public import Analysis46.Readback
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Matrix
variable {m : ℕ}

abbrev CV (m : ℕ) := Fin (m+1) → ℂ
abbrev CM (m : ℕ) := Matrix (Fin (m+1)) (Fin (m+1)) ℂ

def vec (x : X m) : CV m := fun i => x i
def row (k : Gain m) : CV m := fun i => k (axis i)
def mat (D : Op m) : CM m := Matrix.of fun i j => (D (axis j) i : ℂ)
def pencil (D : Op m) (z : ℂ) := 1 - z • mat D
def delta (D : Op m) (z : ℂ) := (pencil D z).det

theorem mat_apply (D : Op m) (i j : Fin (m+1)) : mat D i j = D (axis j) i := rfl

theorem row_vec (k : Gain m) (x : X m) : row k ⬝ᵥ vec x = k x := by
  rw [readout_sum k x]
  simp [row,vec,dotProduct]

theorem mat_vec (D : Op m) (x : X m) : mat D *ᵥ vec x = vec (D x) := by
  funext i
  exact row_vec ((coordinate i).comp D) x

@[simp] theorem mat_mul (F D : Op m) : mat (F * D) = mat F * mat D := by
  ext i j
  exact (congrFun (mat_vec F (D (axis j))) i).symm

@[simp] theorem mat_one : mat (1 : Op m) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [mat_apply,axis,Matrix.one_apply,h]

@[simp] theorem mat_add (F D : Op m) : mat (F + D) = mat F + mat D := by
  ext i j
  simp [mat_apply]

@[simp] theorem mat_sub (F D : Op m) : mat (F - D) = mat F - mat D := by
  ext i j
  simp [mat_apply]

@[simp] theorem mat_smul (a : ℝ) (D : Op m) : mat (a • D) = (a:ℂ) • mat D := by
  ext i j
  simp [mat_apply]

theorem delta_cont (D : Op m) : Continuous (delta D) := by
  unfold delta pencil
  exact Continuous.matrix_det (by fun_prop)

theorem pencil_rank (D : Op m) (b : X m) (k : Gain m) (z : ℂ)
    (y : CV m) (sol : pencil D z *ᵥ y = z • vec b) :
    delta (D + k.smulRight b) z = delta D z * (1 - row k ⬝ᵥ y) := by
  have col : pencil D z * replicateCol Unit (-y) = replicateCol Unit (-(z • vec b)) := by
    ext i j
    change (pencil D z *ᵥ (-y)) i = _
    rw [mulVec_neg,sol]
    rfl
  have eq : pencil (D + k.smulRight b) z =
      pencil D z * (1 + replicateCol Unit (-y) * replicateRow Unit (row k)) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,col]
    ext i j
    simp [pencil,mat_apply,replicateCol,replicateRow, Matrix.mul_apply,vec,row]
    ring
  unfold delta
  rw [eq, Matrix.det_mul, det_one_add_replicateCol_mul_replicateRow, dotProduct_neg,sub_eq_add_neg]

theorem shift_entry (i j : Fin (m+1)) :
    mat (shift m) i j = if j.val = i.val + 1 then 1 else 0 := by
  cases i using Fin.lastCases with
  | last =>
    have ne : j.val ≠ m + 1 := by omega
    simp [mat_apply,ne]
  | cast i =>
    simp [mat_apply,axis,Pi.single_apply,Fin.ext_iff,eq_comm]
    split <;> simp

theorem free_entry (a : ℝ) (i j : Fin (m+1)) :
    mat (free m a) i j = (if j.val = i.val + 1 then 1 else 0) +
      if i = j then (a:ℂ) else 0 := by
  rw [free,mat_add,mat_smul,mat_one,Matrix.add_apply,shift_entry]
  simp [Matrix.one_apply,mul_ite]

theorem delta_free (m : ℕ) (a : ℝ) (z : ℂ) :
    delta (free m a) z = (1 - (a:ℂ)*z)^(m+1) := by
  have tri : (pencil (free m a) z).IsUpperTriangular := by
    intro i j h
    change j < i at h
    have ne : j.val ≠ i.val + 1 := by omega
    simp [pencil,free_entry,h.ne',ne]
  rw [delta,det_of_isUpperTriangular tri]
  have diag (i : Fin (m+1)) : pencil (free m a) z i i = 1 - (a:ℂ)*z := by
    simp [pencil,free_entry,mul_comm]
  simp [diag]

end Pricing
