module

public import Excitation.Normalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Metric Real
namespace Excitation

variable {base radius bound : ℝ} {freq : ℂ}

def windowKernel (radius : ℝ) := kernelAt (1 - 1 / radius)

theorem window_mem (large : 1 ≤ radius) : 1 - 1 / radius ∈ Ico (0 : ℝ) 1 := by
  have pos := zero_lt_one.trans_le large
  exact ⟨sub_nonneg.mpr (div_le_self zero_le_one large), sub_lt_self _ (by positivity)⟩

theorem window_cont (large : 1 ≤ radius) : ContinuousOn (windowKernel radius) rim :=
  on_rim (kernel_diff (window_mem large))

theorem window_energy (large : 1 ≤ radius) : energy (windowKernel radius) ≤ radius := by
  have pos := zero_lt_one.trans_le large
  have range := window_mem large
  rw [windowKernel, kernel_energy range]
  have cost : 1 / radius ≤ 1 - (1 - 1 / radius) ^ 2 := by nlinarith [range.1, range.2]
  exact (one_div_le_one_div_of_le (by positivity) cost).trans_eq (one_div_one_div _)

theorem window_lower (large : 1 ≤ radius) (member : freq ∈ rim) (nz : 1 - freq ≠ 0) :
    1 + min radius ‖toHalf freq‖ ≤ 6 * ‖windowKernel radius freq‖ := by
  let size := min radius ‖toHalf freq‖
  have pos := zero_lt_one.trans_le large
  have low : 0 ≤ size := le_min pos.le (norm_nonneg _)
  have le : size * ‖1 - freq‖ ≤ 2 := by
    have bound : size ≤ ‖1 + freq‖ / ‖1 - freq‖ := by
      rw [← norm_div]
      exact min_le_right _ _
    refine ((le_div_iff₀ (norm_pos_iff.mpr nz)).mp bound).trans ((norm_add_le _ _).trans ?_)
    rw [rim_norm member, norm_one]
    norm_num
  have hi : size / radius ≤ 1 := by rw [div_le_iff₀ pos, one_mul]; exact min_le_left _ _
  have gap := scaled_inside (window_mem large) (sphere_subset_closedBall member)
  have nonzero : 1 - ((1 - 1 / radius : ℝ) : ℂ) * freq ≠ 0 := by
    intro zero
    rw [← sub_eq_zero.mp zero, norm_one] at gap
    exact lt_irrefl _ gap
  have up : ‖1 - ((1 - 1 / radius : ℝ) : ℂ) * freq‖ ≤ ‖1 - freq‖ + 1 / radius := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, sub_sub_eq_add_sub,
      add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, rim_norm member, mul_one, Complex.norm_of_nonneg (by positivity : 0 ≤ 1 / radius)]
  rw [windowKernel, kernelAt, norm_inv, le_mul_inv_iff₀ (norm_pos_iff.mpr nonzero)]
  change (1 + size) * _ ≤ _
  refine (mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 1 + size)).trans ?_
  have small := norm_sub_le (1 : ℂ) freq
  rw [norm_one, rim_norm member] at small
  rw [div_eq_mul_one_div size radius] at hi
  linarith [div_le_self zero_le_one large]

def Charge (error : ℂ → ℝ) (bound : ℝ) : Prop :=
  ∃ cover : ℂ → ℝ, ContinuousOn cover rim ∧ circleAverage cover 0 1 ≤ bound ∧
    ∀ freq ∈ rim, 1 - freq ≠ 0 → error (toHalf freq) ≤ cover freq

theorem Charge.weaken {error other : ℂ → ℝ} {cap : ℝ} (good : Charge error bound)
    (smaller : ∀ point : ℂ, point.re = 0 → other point ≤ error point)
    (le : bound ≤ cap) : Charge other cap := by
  obtain ⟨cover, cont, cost, edge⟩ := good
  exact ⟨cover, cont, cost.trans le, fun freq member nz =>
    (smaller _ (toHalf_rim member)).trans (edge freq member nz)⟩

theorem Charge.add {left right : ℂ → ℝ} {cap : ℝ} (first : Charge left bound)
    (second : Charge right cap) : Charge (fun point => left point + right point) (bound + cap) := by
  obtain ⟨cover, cont, cost, edge⟩ := first
  obtain ⟨cover', cont', cost', edge'⟩ := second
  exact ⟨cover + cover', cont.add cont', (circleAverage_add (cont.circleIntegrable zero_le_one)
    (cont'.circleIntegrable zero_le_one)).le.trans (add_le_add cost cost'),
    fun freq member nz => add_le_add (edge freq member nz) (edge' freq member nz)⟩

theorem Charge.mean {error response : ℂ → ℝ} (good : Charge error bound)
    (cont : ContinuousOn response rim)
    (agree : ∀ freq ∈ rim, 1 - freq ≠ 0 → response freq ≤ error (toHalf freq)) :
    circleAverage response 0 1 ≤ bound := by
  obtain ⟨cover, coverCont, cost, edge⟩ := good
  have same : response =ᶠ[codiscreteWithin (sphere (0 : ℂ) |(1 : ℝ)|)]
      (fun freq => min (response freq) (cover freq)) := by
    rw [abs_one]
    filter_upwards [Filter.self_mem_codiscreteWithin rim, compl_singleton_mem_codiscreteWithin (1 : ℂ)]
      with freq member avoid
    have nz : 1 - freq ≠ 0 := sub_ne_zero.mpr (Ne.symm avoid)
    exact (min_eq_left ((agree freq member nz).trans (edge freq member nz))).symm
  rw [circleAverage_congr_codiscreteWithin same one_ne_zero]
  exact (circleAverage_mono ((cont.inf coverCont).circleIntegrable zero_le_one)
    (coverCont.circleIntegrable zero_le_one) (fun _ _ => min_le_right _ _)).trans cost

theorem Charge.square {response : ℂ → ℂ} {factor : ℝ} {error : ℂ → ℝ}
    (cont : ContinuousOn response rim) (pos : 0 ≤ factor)
    (energyBound : energy response ≤ bound)
    (le : ∀ freq ∈ rim, 1 - freq ≠ 0 → error (toHalf freq) ≤ factor * ‖response freq‖ ^ 2) :
    Charge error (factor * bound) := by
  refine ⟨fun freq => factor • ‖response freq‖ ^ 2, (cont.norm.pow 2).const_smul factor, ?_, le⟩
  rw [circleAverage_fun_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left energyBound pos

theorem Charge.const (bound : ℝ) : Charge (fun _ => bound) bound :=
  ⟨fun _ => bound, continuousOn_const, (circleAverage_const _ _ _).le, fun _ _ _ => le_rfl⟩

end Excitation
