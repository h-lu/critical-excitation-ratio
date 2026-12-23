module

public import Excitation.Discount
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial
namespace Excitation

theorem outer_coeff (poly : ℂ[X]) (outside : ∀ root, poly.IsRoot root → 1 ≤ ‖root‖) (index : ℕ) :
    ‖poly.coeff index‖ ≤ 2 ^ poly.natDegree * ‖poly.coeff 0‖ := by
  induction degreeEq : poly.natDegree using Nat.strong_induction_on generalizing poly index with
  | ind degree ih =>
    by_cases constant : degree = 0
    · rw [constant, pow_zero, one_mul]
      cases index with
      | zero => exact le_rfl
      | succ index => rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; positivity
    have positive : 0 < poly.natDegree := by omega
    obtain ⟨root, vanishes⟩ := IsAlgClosed.exists_root poly
      (natDegree_pos_iff_degree_pos.mp positive).ne'
    have large := outside root vanishes
    obtain ⟨rest, rfl⟩ := dvd_iff_isRoot.mpr vanishes
    have nonzero : rest ≠ 0 := by intro eq; simp [eq] at positive
    rw [natDegree_mul (X_sub_C_ne_zero _) nonzero, natDegree_X_sub_C, add_comm] at degreeEq
    have inherited (other : ℂ) (zero : rest.IsRoot other) : 1 ≤ ‖other‖ := by
      apply outside other
      rw [IsRoot.def, eval_mul, IsRoot.def.mp zero, mul_zero]
    have estimate (idx : ℕ) := ih rest.natDegree (by omega) rest inherited idx rfl
    rw [← degreeEq, pow_succ, sub_mul, coeff_sub, coeff_sub, coeff_X_mul_zero, coeff_C_mul,
      coeff_C_mul, zero_sub, norm_neg, norm_mul]
    cases index with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      exact le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num))
    | succ index =>
      rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have first := (estimate index).trans (le_mul_of_one_le_left (by positivity) large)
      have second := mul_le_mul_of_nonneg_left (estimate (index + 1)) (norm_nonneg root)
      linarith

variable {order : ℕ} {row : Readout order} {root : ℂ}

def axis (idx : Fin (order + 1)) : Chain order := Pi.single idx 1

theorem expand_chain (point : Chain order) : point = ∑ idx, point idx • axis idx := by
  funext idx
  simp [Finset.sum_apply, Pi.smul_apply, axis, Pi.single_apply]

theorem readout_sum (row : Readout order) (point : Chain order) :
    row point = ∑ idx, row (axis idx) * point idx := by
  conv => lhs; rw [expand_chain point, map_sum]
  simp [mul_comm]

def lowerPoly (row : Readout order) : ℂ[X] :=
  ∑ idx : Fin (order + 1), C (row (axis idx) : ℂ) * X ^ idx.val

def characteristic (row : Readout order) : ℂ[X] := X ^ (order + 1) - lowerPoly row

theorem lower_degree (row : Readout order) : (lowerPoly row).natDegree ≤ order :=
  natDegree_sum_le_of_forall_le _ _ fun idx _ =>
    (natDegree_C_mul_X_pow_le _ idx.val).trans (Nat.le_of_lt_succ idx.isLt)

theorem characteristic_degree (row : Readout order) :
    (characteristic row).natDegree = order + 1 := by
  rw [characteristic, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact Nat.lt_succ_of_le (lower_degree _)

theorem characteristic_top (row : Readout order) :
    (characteristic row).coeff (order + 1) = 1 := by
  rw [characteristic, coeff_sub, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (lower_degree row)),
    coeff_X_pow, ite_eq_left rfl, sub_zero]

theorem characteristic_low (row : Readout order) (idx : Fin (order + 1)) :
    (characteristic row).coeff idx.val = -(row (axis idx) : ℂ) := by
  simp [characteristic, lowerPoly, coeff_C_mul, coeff_X_pow,
    idx.isLt.ne, Fin.val_inj]

theorem pole_iff : (characteristic row).IsRoot root ↔
    root ^ (order + 1) = ∑ idx : Fin (order + 1), (row (axis idx) : ℂ) * root ^ idx.val := by
  simp only [IsRoot.def, characteristic, lowerPoly, eval_sub, eval_pow, eval_X, eval_finsetSum,
    eval_mul, eval_C, sub_eq_zero]

theorem minimum_pole (row : Readout order) : ∃ root, (characteristic row).IsRoot root ∧
    ∀ other, (characteristic row).IsRoot other → ‖root‖ ≤ ‖other‖ := by
  classical
  have positive : 0 < (characteristic row).natDegree := by rw [characteristic_degree]; omega
  have nonzero : characteristic row ≠ 0 := by intro eq; simp [eq] at positive
  obtain ⟨root, vanishes⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp positive).ne'
  have membership (point : ℂ) : point ∈ (characteristic row).roots.toFinset ↔
      (characteristic row).IsRoot point := by rw [Multiset.mem_toFinset, mem_roots nonzero]
  obtain ⟨small, member, lower⟩ := Finset.exists_min_image (characteristic row).roots.toFinset
    (fun point => ‖point‖) ⟨root, (membership _).mpr vanishes⟩
  exact ⟨small, (membership _).mp member, fun other zero => lower _ ((membership _).mpr zero)⟩

theorem pole_bound (outside : ∀ root, (characteristic row).IsRoot root → 1 ≤ ‖root‖) :
    (2 ^ (order + 1) : ℝ)⁻¹ ≤ ‖row (axis 0)‖ ∧
    ∀ idx, ‖row (axis idx)‖ ≤ 2 ^ (order + 1) * ‖row (axis 0)‖ := by
  have estimate (index : ℕ) := outer_coeff _ outside index
  have constant := characteristic_low row 0
  rw [Fin.val_zero] at constant
  constructor
  · have top := estimate (order + 1)
    rw [characteristic_degree, characteristic_top, norm_one, constant, norm_neg,
      Complex.norm_real] at top
    rwa [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
  · intro idx
    simpa only [characteristic_degree, characteristic_low row idx, constant, norm_neg,
      Complex.norm_real] using estimate idx.val

end Excitation
