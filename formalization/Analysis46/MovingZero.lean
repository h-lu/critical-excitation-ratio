module

public import Analysis46.Reflect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric Excitation
variable {m n : ℕ} {k : Gain m} {s c r K : ℝ} {p : Fin (m+1) → ℂ} {z : ℂ}

theorem re_div_pos (hz : 0 < z.re) (hr : 0 < r) : 0 < (z/r).re := by
  rw [Complex.div_ofReal_re]
  exact div_pos hz hr

theorem scale_half (hr : 0 < r) : MapsTo (fun z => (r:ℂ)*z) rightOpen rightOpen := by
  intro z hz
  change 0 < ((r:ℂ)*z).re
  rw [Complex.re_ofReal_mul]
  exact mul_pos hr hz

theorem reflect_scaled {f : ℂ → ℂ} (hr : 0 < r) (diff : DifferentiableOn ℂ f rightOpen)
    (b : ∀ w ∈ rightOpen, ‖1-w/r‖^n * ‖f w‖ ≤ K) (hz : 0 < z.re) :
    ‖1+z/r‖^n * ‖f z‖ ≤ K := by
  have gd := diff.comp (g := f) (f := fun w => (r:ℂ)*w) (by fun_prop) (scale_half hr)
  have rn := Complex.ofReal_ne_zero.mpr hr.ne'
  have gb (w : ℂ) (hw : w ∈ rightOpen) : ‖1-w‖^n * ‖f (r*w)‖ ≤ K := by
    simpa only [mul_div_cancel_left₀ _ rn] using b _ (scale_half hr hw)
  have h := reflect gd gb (re_div_pos hz hr)
  simpa only [Function.comp_apply,mul_div_cancel₀ _ rn] using h

theorem packet_diff (p : Fin n → ℂ) : Differentiable ℂ (packet p) := by
  unfold packet
  fun_prop

/-- The weighted estimate with the entire moving zero reflected across the axis. -/
theorem Frame.moving (f : Frame k s c) (grow : Growth k c 0) (sp : Spectrum k p) (hz : 0 < z.re) :
    ‖1+z/(reach m s:ℂ)‖^(m+1) ≤ envelope s * ‖1+z‖^2 * ‖packet (moved s p) z‖ := by
  let P := packet (moved s p)
  let F (w : ℂ) := ((1+w)^2 * P w)⁻¹
  have nz (w : ℂ) (hw : w ∈ rightOpen) : (1+w)^2 * P w ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (one_plus_ne ((show 0 < w.re from hw).le))) (sp.nozero f.small.1 ((show 0 < w.re from hw).le))
  have diff : DifferentiableOn ℂ F rightOpen :=
    ((show DifferentiableOn ℂ (fun w : ℂ => (1+w)^2) rightOpen by fun_prop).mul
      (packet_diff _).differentiableOn).inv nz
  have normF (w : ℂ) : ‖F w‖ = (‖1+w‖^2 * ‖P w‖)⁻¹ := by
    unfold F
    rw [norm_inv,norm_mul,norm_pow]
  have b (w : ℂ) (hw : w ∈ rightOpen) :
      ‖1-w/(reach m s:ℂ)‖^(m+1) * ‖F w‖ ≤ envelope s := by
    have est := grow.half_bound f.small f.hi (show w ∈ half from (show 0 < w.re from hw).le)
    rw [f.shifted_eq sp,advance,norm_div,norm_pow] at est
    rw [normF,mul_comm (‖1+w‖^2),← div_eq_mul_inv,← div_div,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr (one_plus_ne ((show 0 < w.re from hw).le))) _)]
    exact est
  have est := reflect_scaled (f.small.reach_pos m) diff b hz
  rw [normF,← div_eq_mul_inv,div_le_iff₀ (mul_pos
    (pow_pos (norm_pos_iff.mpr (one_plus_ne hz.le)) _) (norm_pos_iff.mpr (sp.nozero f.small.1 hz.le))),
    ← mul_assoc] at est
  exact est

end Pricing
