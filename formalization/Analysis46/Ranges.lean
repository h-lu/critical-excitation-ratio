module

public import Analysis46.Frequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {U V : ℂ → ℂ} {h : ℝ → ℝ} {t y C : ℝ}

structure Ranges (C t : ℝ) (h : ℝ → ℝ) (U V : ℂ → ℂ) : Prop where
  first : Regular U
  second : Regular V
  value : ∀ y : ℝ, y ≠ 0 → V (line 0 y)⁻¹ = 1 - laplace h (line (t^100) y)
  near : ∀ z ∈ half, ‖z‖ ≤ (t^51)⁻¹ → ‖U z - V z‖ ≤ C*t^190 * ‖z‖^3 * ‖V z‖
  far : ∀ z ∈ half, (t^51)⁻¹ ≤ ‖z‖ → ‖U z‖ ≤ 1 ∧ ‖V z‖ ≤ 1

def freqMajor (C t : ℝ) (h : ℝ → ℝ) (y : ℝ) :=
  4*(C+1)*(t^39)⁻¹ * bell t y + C*t^113 * ‖laplace h (line (t^100) y)‖^2

theorem Ranges.major (b : Ranges C t h U V) (hc : 0 < C) (ht : 0 < t) (ts : t ≤ 1)
    (hy : y ≠ 0) : ‖rem U (line 0 y) - rem V (line 0 y)‖ ≤ freqMajor C t h y := by
  have slope := same_slope b.first b.second ht b.near
  have hp := in_half_inv (line_half (le_refl (0:ℝ)) y)
  have ny : ‖(line 0 y)⁻¹‖ = |y|⁻¹ := by rw [norm_inv,line_zero_norm]
  have pos := abs_pos.mpr hy
  have jp : 0 < bell t y := chart_pos _
  rw [rem,rem,slope,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,freqMajor]
  rcases le_total |y| (t^51) with s|s
  · have p := b.far _ hp (by rw [ny]; exact (inv_le_inv₀ (by positivity) pos).mpr s)
    have inv : 1 ≤ (t^39)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ ht.le ts)
    refine (norm_sub_le _ _).trans ((add_le_add p.1 p.2).trans
      (le_add_of_le_of_nonneg ?_ (by positivity)))
    have le : 4 ≤ 4*(C+1)*(t^39)⁻¹ :=
      (show 4 ≤ 4*(C+1) by linarith).trans (le_mul_of_one_le_right (by positivity) inv)
    exact (by norm_num : (1:ℝ)+1 ≤ 4*(1/2)).trans
      (mul_le_mul le (bell_small ht s) (by norm_num) (by positivity))
  have le := b.near _ hp (by rw [ny]; exact (inv_le_inv₀ pos (by positivity)).mpr s)
  rw [ny,b.value y hy,mul_assoc C] at le
  rw [b.value y hy]
  have leV := norm_sub_le (1:ℂ) (laplace h (line (t^100) y))
  rw [norm_one] at leV
  refine le.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (bell_large ht s) hc.le) leV
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_assoc C]
  apply (mul_le_mul_of_nonneg_left (young_weight ht ts _ _) hc.le).trans
  rw [mul_add,← mul_assoc C (3*_),← mul_assoc C (3:ℝ),← mul_assoc C (t^113)]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) jp.le) le_rfl

theorem range_limit (hh : Kernel h) (hc : 0 < C) {F G : ℝ → ℂ → ℂ}
    (hfg : ∀ᶠ t in rightZero, Ranges C t h (F t) (G t)) :
    Tendsto (fun t => tube (F t) (G t)) rightZero (𝓝 0) := by
  obtain ⟨K,kp,bd⟩ := hh.energy
  let B := ∫ y, chart y
  have lim : Tendsto (fun t => (2*π)⁻¹ * (4*(C+1)*t^12 * B + C*K*t^13))
      rightZero (𝓝 0) := by
    simpa using ((((right_zero.pow 12).const_mul (4*(C+1))).mul_const B).add
      ((right_zero.pow 13).const_mul (C*K))).const_mul (2*π)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ => tube_nonneg _ _) ?_ lim
  filter_upwards [hfg,right_small] with t b ss
  obtain ⟨ht,ts⟩ := ss
  obtain ⟨i,e⟩ := bd (t^100) (by positivity)
  obtain ⟨j,l⟩ := bell_int ht
  rw [tube,same_slope b.first b.second ht b.near,sub_self,norm_zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have major := (j.const_mul (4*(C+1)*(t^39)⁻¹)).add (i.const_mul (C*t^113))
  have le : errorMass (F t) (G t) 0 ≤ ∫ y, freqMajor C t h y :=
    integral_mono_ae ((b.first.integrable le_rfl).sub (b.second.integrable le_rfl)).norm
      major ((show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]).mono fun _ hy => b.major hc ht ts hy)
  refine le.trans ?_
  unfold freqMajor
  rw [integral_add (j.const_mul _) (i.const_mul _),integral_const_mul,integral_const_mul,l]
  apply add_le_add
  · unfold B
    apply le_of_eq
    field_simp
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by field_simp)

end Pricing
