module

public import Excitation.Shrink
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling factor : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)}

def mirror (root : ℝ) (gain : Readout order) (freq : ℂ) :=
  ((root : ℂ) - freq) ^ (order + 1) / denom root gain freq

theorem mirror_rim (root : ℝ) (gain : Readout order) {freq : ℂ} (member : freq ∈ rim) :
    ‖mirror root gain freq‖ = ‖transfer root gain freq‖ := by
  have unit : Complex.normSq freq = 1 := by rw [Complex.normSq_eq_norm_sq, rim_norm member, one_pow]
  have identity : ‖(root : ℂ) - freq‖ = ‖1 - (root : ℂ) * freq‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_sub, unit, Complex.mul_re]
    ring
  rw [mirror, transfer, norm_div, norm_div, norm_pow, norm_pow, identity]

theorem rim_gap {freq : ℂ} (member : freq ∈ rim) :
    ‖1 - freq‖ ^ 2 ≤ 2 * (‖2 - freq‖ - 1) := by
  have unit : Complex.normSq freq = 1 := by rw [Complex.normSq_eq_norm_sq, rim_norm member, one_pow]
  have identity : ‖2 - freq‖ ^ 2 = 1 + 2 * ‖1 - freq‖ ^ 2 := by
    norm_num [Complex.sq_norm, Complex.normSq_sub, unit, Complex.mul_re]
    ring
  have small := norm_sub_le (2 : ℂ) freq
  rw [Complex.norm_ofNat, rim_norm member] at small
  have nonneg : 1 ≤ ‖2 - freq‖ := by nlinarith [norm_nonneg (2 - freq), sq_nonneg ‖1 - freq‖]
  nlinarith

theorem Smoothed.edge (good : Smoothed root ceiling gain measure) (hc : ceiling ≤ 2)
    {freq : ℂ} (member : freq ∈ rim) :
    ‖1 - freq‖ ^ 2 * ‖mirror root gain freq‖ ≤ 16 := by
  by_cases eq : 1 - freq = 0
  · norm_num [eq]
  have gap : ‖freq‖ < ‖2 - freq‖ := by
    rw [rim_norm member]
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr eq), rim_gap member]
  have bound := good.output_le hc gap
  rw [le_div_iff₀ (sub_pos.mpr gap), rim_norm member] at bound
  have estimate := norm_sub_le (1 : ℂ) (freq * outputAt root gain gain freq)
  rw [norm_one, norm_mul, rim_norm member, one_mul] at estimate
  rw [mirror_rim root gain member, transfer_eq (good.den_ne gap)]
  have small := norm_sub_le (1 : ℂ) freq
  rw [norm_one, rim_norm member] at small
  refine (mul_le_mul_of_nonneg_left estimate (sq_nonneg _)).trans ?_
  nlinarith [norm_nonneg (1 - freq), mul_le_mul_of_nonneg_right (rim_gap member)
    (norm_nonneg (outputAt root gain gain freq))]

theorem disk_max {response : ℂ → ℂ} {bound : ℝ} (diff : DifferentiableOn ℂ response disk)
    (edge : ∀ freq ∈ rim, ‖response freq‖ ≤ bound) {freq : ℂ} (member : freq ∈ disk) :
    ‖response freq‖ ≤ bound := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (diff.diffContOnCl_ball (c := 0) (R := 1) subset_rfl)
  · rwa [frontier_ball _ one_ne_zero]
  · rwa [closure_ball _ one_ne_zero]

theorem StrictStep.mirror_diff (good : StrictStep root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) : DifferentiableOn ℂ (mirror root gain) disk := by
  have num : Differentiable ℂ (fun freq : ℂ => ((root : ℂ) - freq) ^ (order + 1)) := by fun_prop
  exact num.differentiableOn.div (diff_denom root gain).differentiableOn
    (fun _ member => good.den_ne inside member)

theorem Shrunk.mirror_weight (good : Shrunk root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) (hc : ceiling ≤ 2) {freq : ℂ} (member : freq ∈ disk) :
    ‖1 - freq‖ ^ 2 * ‖mirror root gain freq‖ ≤ 16 := by
  rw [← norm_pow, ← norm_mul]
  refine disk_max (response := fun freq => (1 - freq) ^ 2 * mirror root gain freq)
    (DifferentiableOn.mul (by fun_prop) (good.2.mirror_diff inside)) ?_ member
  intro point edge
  rw [norm_mul, norm_pow]
  exact good.1.edge hc edge

theorem Shrunk.mirror_flat (good : Shrunk root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) (hc : ceiling ≤ 2) {freq : ℂ} (member : freq ∈ disk) :
    ‖mirror root gain freq‖ ≤ 1 + 3 / (1 - factor) := by
  refine disk_max (good.2.mirror_diff inside) ?_ member
  intro point edge
  have mem := sphere_subset_closedBall edge
  rw [mirror_rim root gain edge, transfer_eq (good.2.den_ne inside mem)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, rim_norm edge, one_mul]
  exact add_le_add_right (good.output_le inside hc mem) _

end Excitation
