module

public import Analysis46.HalfBound
public import Analysis46.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric Excitation

variable {m n : ℕ} {k : Gain m} {s c K : ℝ} {p : Fin (m+1) → ℂ} {z : ℂ}

theorem interior (hz : 0 < z.re) : toDisk z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,toDisk,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (plus_one_ne hz.le)),
    one_mul,← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_one_sq,norm_add_one_sq]
  linarith

theorem half_map : MapsTo toHalf (ball (0:ℂ) 1) rightOpen :=
  fun _ hw => toHalf_pos (mem_ball_zero_iff.mp hw)

theorem half_diff : DifferentiableOn ℂ toHalf (ball (0:ℂ) 1) := by
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) ?_
  intro w hw nz
  have inside := mem_ball_zero_iff.mp hw
  rw [← sub_eq_zero.mp nz,norm_one] at inside
  exact lt_irrefl _ inside

theorem peel {g : ℂ → ℂ} (diff : DifferentiableOn ℂ g (ball 0 1))
    (b : ∀ w ∈ ball (0:ℂ) 1, ‖w‖^n * ‖g w‖ ≤ K) (hz : z ∈ ball (0:ℂ) 1) :
    ‖g z‖ ≤ K := by
  have lim : Tendsto (fun r : ℝ => r^n * ‖g z‖) (𝓝[<] 1) (𝓝 ‖g z‖) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1)).pow n).mul_const ‖g z‖)
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r hr
  have rp := lt_of_le_of_lt (norm_nonneg _) hr.1
  have sub := closedBall_subset_ball (x := (0:ℂ)) hr.2
  rw [mul_comm,← le_div_iff₀ (pow_pos rp n)]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (diff.diffContOnCl_ball sub)
  · rw [frontier_ball _ rp.ne']
    intro w hw
    have eq := mem_sphere_zero_iff_norm.mp hw
    rw [le_div_iff₀ (pow_pos rp n),mul_comm,← eq]
    exact b w (sub (sphere_subset_closedBall hw))
  rw [closure_ball _ rp.ne']
  exact mem_closedBall_zero_iff.mpr hr.1.le

/-- Cancellation on circles of radius approaching one retains the whole order. -/
theorem reflect {f : ℂ → ℂ} (diff : DifferentiableOn ℂ f rightOpen)
    (b : ∀ w ∈ rightOpen, ‖1-w‖^n * ‖f w‖ ≤ K) (hz : 0 < z.re) :
    ‖1+z‖^n * ‖f z‖ ≤ K := by
  let g (w : ℂ) := (1+toHalf w)^n * f (toHalf w)
  have gd : DifferentiableOn ℂ g (ball 0 1) :=
    ((half_diff.const_add 1).pow _).mul (diff.comp half_diff half_map)
  have gb (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : ‖w‖^n * ‖g w‖ ≤ K := by
    have ne : 1-w ≠ 0 := by
      intro e
      have inside := mem_ball_zero_iff.mp hw
      rw [← sub_eq_zero.mp e,norm_one] at inside
      exact lt_irrefl _ inside
    have eq : w * (1+toHalf w) = -(1-toHalf w) := by
      unfold toHalf
      field_simp
      ring
    unfold g
    rw [norm_mul,norm_pow,← mul_assoc,← mul_pow,← norm_mul,eq,norm_neg]
    exact b _ (half_map hw)
  have r := peel gd gb (interior hz)
  unfold g at r
  rwa [toHalf_back hz.le,norm_mul,norm_pow] at r

end Pricing
