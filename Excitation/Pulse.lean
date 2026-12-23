module

public import Excitation.Reach
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {first last off full : EndChain order} {row : Readout order}
  {time width level : ℝ}

def pulse (off onState : EndChain order) (time width : ℝ) : EndChain order :=
  evolve off (1 - time - width) * evolve onState width * evolve off time

theorem pulse_runs (off full : EndChain order) (allowed : level ∈ Icc (0 : ℝ) 1)
    (inside : time ∈ Ioo (0 : ℝ) 1) (fits : width ∈ Icc 0 (1 - time)) :
    Walk off full 1 (level * width) (pulse off (mix off full level) time width) := by
  have joined := ((Walk.idle off full inside.1.le).append (Walk.atom fits.1 allowed)).append
    (Walk.idle off full (sub_nonneg.mpr fits.2))
  rw [show time + width + (1 - time - width) = 1 by linarith, zero_add, add_zero,
    ← mul_assoc] at joined
  exact joined

theorem pulse_deriv (off onState first last : EndChain order) (time : ℝ) :
    HasDerivAt (fun width => last * pulse off onState time width * first)
      (last * (evolve off (1 - time) * (onState - off) * evolve off time) * first) 0 := by
  have derivative : HasDerivAt (evolve off) (evolve off (1 - time) * off) (1 - time) :=
    hasDerivAt_exp_smul_const off _
  have after : HasDerivAt (fun width => evolve off (1 - time - width))
      (-(evolve off (1 - time) * off)) 0 := by
    simpa only [Function.comp_def, neg_smul, one_smul] using derivative.scomp_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_sub (1 - time)) (sub_zero _).symm
  have product := (((after.fun_mul (evolve_deriv onState 0)).mul_const
    (evolve off time)).const_mul last).mul_const first
  rw [mul_sub, sub_eq_neg_add (evolve _ _ * onState)]
  simpa only [pulse, sub_zero, evolve_zero, mul_one] using product

theorem pulse_nonzero (visible : row (axis 0) ≠ 0) (initialMap : first ≠ 0) (finalMap : last ≠ 0) :
    ∃ time ∈ Ioo (0 : ℝ) 1, ∃ width ∈ Icc 0 (1 - time),
      last * pulse (shift order) (drift row) time width * first ≠ 0 := by
  obtain ⟨point, nonzero⟩ := ContinuousLinearMap.exists_ne_zero initialMap
  obtain ⟨time, inside, detect, observed⟩ := pulse_position visible nonzero finalMap
  refine ⟨time, inside, ?_⟩
  by_contra! zero
  have positive := sub_pos.mpr inside.2
  have unique := uniqueDiffOn_Icc positive 0 (left_mem_Icc.mpr positive.le)
  have vanish := ((hasDerivAt_const (0 : ℝ) (0 : EndChain order)).hasDerivWithinAt.congr
    (f₁ := fun width => last * pulse (shift order) (drift row) time width * first)
    zero (zero _ (left_mem_Icc.mpr positive.le))).derivWithin unique
  rw [(pulse_deriv _ _ _ _ _).hasDerivWithinAt.derivWithin unique] at vanish
  have product := DFunLike.congr_fun vanish point
  simp only [mul_apply_eq_comp, sub_apply, drift_apply, add_sub_cancel_left, map_smul,
    zero_apply] at product
  exact smul_ne_zero detect observed product

theorem connects_normalize {tax : ℝ} (unit : ∀ first last : EndChain order,
    ‖first‖ = 1 → ‖last‖ = 1 → ∃ mass mat, Walk off full 1 mass mat ∧
      exp (-tax) ≤ ‖last * mat * first‖) : Connects off full tax := by
  intro first last
  by_cases left : first = 0
  · exact ⟨_, _, Walk.idle off full zero_le_one, by simp [left]⟩
  by_cases right : last = 0
  · exact ⟨_, _, Walk.idle off full zero_le_one, by simp [right]⟩
  obtain ⟨mass, mat, path, lower⟩ := unit (‖first‖⁻¹ • first) (‖last‖⁻¹ • last)
    (by simp [norm_smul, norm_ne_zero_iff.mpr left]) (by simp [norm_smul, norm_ne_zero_iff.mpr right])
  refine ⟨mass, mat, path, ?_⟩
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ (norm_pos_iff.mpr right), le_inv_mul_iff₀ (norm_pos_iff.mpr left)] at lower
  linarith

end Excitation
