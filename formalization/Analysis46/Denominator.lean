module

public import Analysis46.Pencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Matrix
variable {m : ℕ} {a : ℝ} {k : Gain m} {z : ℂ}

theorem shift_mul (v : CV m) (i : Fin m) : (mat (shift m) *ᵥ v) i.castSucc = v i.succ := by
  simp [mulVec,dotProduct,shift_entry,ite_mul,← Fin.val_succ,← Fin.ext_iff]

theorem shift_tail (v : CV m) : (mat (shift m) *ᵥ v) (Fin.last m) = 0 := by
  simp [mulVec,dotProduct,mat_apply]

theorem free_column (m : ℕ) (nz : 1 - (a : ℂ) * z ≠ 0) :
    pencil (free m a) z *ᵥ
        (fun i => (z / (1 - (a:ℂ)*z)) ^ (m-i.val+1)) = z • vec (actuator m) := by
  rw [pencil,free,mat_add,mat_smul,mat_one,sub_mulVec,one_mulVec,smul_mulVec,add_mulVec,
    smul_mulVec,one_mulVec]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec]
  cases i using Fin.lastCases with
  | last =>
    rw [shift_tail,actuator_last]
    simp only [Fin.val_last,tsub_self,zero_add,pow_one,Complex.ofReal_one]
    linear_combination div_mul_cancel₀ z nz
  | cast i =>
    rw [shift_mul,actuator_early]
    simp only [Fin.val_castSucc,Fin.val_succ,Complex.ofReal_zero,mul_zero]
    rw [show m - (i.val+1) + 1 = m-i.val by omega,pow_succ]
    linear_combination (z / (1 - (a:ℂ)*z)) ^ (m-i.val) * div_mul_cancel₀ z nz

theorem delta_fixed_aux (k : Gain m) (nz : 1 - (a : ℂ) * z ≠ 0) :
    delta (fixed a k) z = denom a k z := by
  rw [show fixed a k = free m a + (-k).smulRight (actuator m) by
    ext x : 1; simp [fixed,sub_eq_add_neg],pencil_rank _ _ _ _ _ (free_column m nz),
    delta_free,denom,liftRow, dotProduct, mul_sub,mul_one,Finset.mul_sum,Finset.mul_sum,
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [row,neg_apply,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,div_pow]
  have eq : (1 - (a:ℂ)*z)^(m+1) =
      (1 - (a:ℂ)*z)^(m-i.val+1) * (1 - (a:ℂ)*z)^i.val := by
    rw [← pow_add,show m-i.val+1+i.val=m+1 by omega]
  rw [eq,pow_succ z]
  field_simp

theorem delta_fixed (a : ℝ) (k : Gain m) (z : ℂ) :
    delta (fixed a k) z = denom a k z := by
  by_cases hz : 1 - (a:ℂ)*z = 0
  · refine tendsto_nhds_unique_of_eventuallyEq
      ((delta_cont (fixed a k)).continuousWithinAt (s := {z}ᶜ) (x := z)).tendsto
      ((diff_denom a k).continuous.continuousWithinAt (s := {z}ᶜ) (x := z)).tendsto ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    apply delta_fixed_aux
    intro eq
    have an : (a:ℂ) ≠ 0 := by intro ze; simp [ze] at hz
    exact hy (mul_left_cancel₀ an ((sub_eq_zero.mp eq).symm.trans (sub_eq_zero.mp hz)))
  exact delta_fixed_aux k hz

def openPower (m : ℕ) (z : ℂ) := (1 - (d m:ℂ) * z) ^ (m+1)

theorem quotient_eq (k : Gain m) (z : ℂ) : quotient k z = denom (d m) k z / openPower m z := by
  change delta (fixed (d m) k) z / _ = _
  rw [delta_fixed,openPower]
  simp [d,div_eq_mul_inv,mul_comm]

theorem visible_of_hurwitz (ha : 0 < a)
    (good : ∀ z : ℂ, 0 ≤ z.re → denom a k z ≠ 0) :
    k (axis 0) ≠ 0 := by
  intro hz
  have ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := good (a:ℂ)⁻¹ (by rw [← Complex.ofReal_inv,Complex.ofReal_re]; positivity)
  apply h
  rw [denom,mul_inv_cancel₀ ne,sub_self,zero_pow (by omega : m+1 ≠ 0)]
  rw [zero_add,liftRow,Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases zero : i = 0
  · simp [zero,hz]
  simp [mul_inv_cancel₀ ne,zero_pow (show i.val ≠ 0 from fun e => zero (Fin.ext e))]

end Pricing
