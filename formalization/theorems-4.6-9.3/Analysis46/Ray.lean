module

public import Analysis46.PositiveReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Metric Real
variable {U : ℂ → ℝ} {x D : ℝ} {z : ℂ}

theorem Bright.type (h : Bright U) :
    ∃ d : ℝ, Tendsto (fun x : ℝ => U x / x) atTop (𝓝 d) := by
  let v (x : ℝ) := U (max x 1 : ℝ) / max x 1
  have pos (x : ℝ) := zero_lt_one.trans_le (le_max_right x (1:ℝ))
  have anti : Antitone v := fun x y e => h.antitone (pos x) (pos y) (max_le_max e le_rfl)
  have bd : BddBelow (range v) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact div_nonneg (h.1 _ (show 0 < ((max x 1:ℝ):ℂ).re from pos x)).le (pos x).le
  refine ⟨_,(tendsto_atTop_ciInf anti bd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [v,max_eq_left hx]

theorem Bright.lower (h : Bright U) (hz : 0 < z.re) :
    z.re * U 1 ≤ ‖1+z‖^2 * U z := by
  obtain ⟨p,F,dF,e⟩ := h
  have hd := dF.comp half_diff half_map
  have pos (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : 0 < ((F ∘ toHalf) w).re := by
    rw [Function.comp_apply,e _ (half_map hw)]
    exact p _ (half_map hw)
  have u := bright_disk hd pos (mem_ball_zero_iff.mp (interior hz))
  have eq : 1 - ‖toDisk z‖ ^ 2 = 4 * z.re / ‖1+z‖^2 := by
    rw [toDisk,norm_div,div_pow,add_comm z 1]
    have ne := norm_ne_zero_iff.mpr (one_plus_ne hz.le)
    field_simp
    rw [norm_one_add_sq,norm_sub_one_sq]
    ring
  have back : toHalf 0 = 1 := by simp [toHalf]
  rw [Function.comp_apply,Function.comp_apply,toHalf_back hz.le,back,e 1 (by simp [rightOpen]),
    e z hz,eq,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (one_plus_ne hz.le)) _)] at u
  linarith

theorem Bright.density (h : Bright U)
    (lim : Tendsto (fun x : ℝ => U x / x) atTop (𝓝 D)) (hz : 0 < z.re) : D*z.re ≤ U z := by
  have small : Tendsto (fun x : ℝ => z / (x:ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul z
  have bound : Tendsto (fun x : ℝ => ‖1+z/(x:ℂ)‖^2 * U z) atTop (𝓝 (U z)) := by
    simpa using (((small.const_add 1).norm.pow 2).mul_const (U z))
  apply le_of_tendsto_of_tendsto (lim.mul_const z.re) bound
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have l := (h.scale hx).lower (re_div_pos hz hx)
  rw [Complex.div_ofReal_re,mul_one,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')] at l
  exact le_trans (le_of_eq (by ring)) l

end Pricing
