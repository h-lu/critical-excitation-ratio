module

public import Analysis46.MovingZero
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Excitation.Harnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Metric Real InnerProductSpace

variable {U : ℂ → ℝ} {x y : ℝ} {z : ℂ}

def Bright (U : ℂ → ℝ) : Prop :=
  (∀ z ∈ rightOpen, 0 < U z) ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F rightOpen ∧
    ∀ z ∈ rightOpen, (F z).re = U z

theorem bright_log {g : ℂ → ℂ} (d : DifferentiableOn ℂ g rightOpen)
    (h : ∀ z ∈ rightOpen, 1 < ‖g z‖) : Bright (fun z => log ‖g z‖) := by
  have diff := d.comp half_diff half_map
  have harm : HarmonicOnNhd (fun w => log ‖g (toHalf w)‖) (ball (0:ℂ) 1) := fun w hw =>
    (diff.analyticOnNhd isOpen_ball w hw).harmonicAt_log_norm
      (norm_pos_iff.mp (zero_lt_one.trans (h _ (half_map hw))))
  obtain ⟨F,dF,e⟩ := harm.exists_analyticOnNhd_ball_re_eq
  have dd : DifferentiableOn ℂ toDisk rightOpen :=
    DifferentiableOn.div (by fun_prop) (by fun_prop)
      (fun w hw => plus_one_ne (show 0 < w.re from hw).le)
  refine ⟨fun w hw => log_pos (h w hw),F ∘ toDisk,
    dF.differentiableOn.comp dd (fun _ hw => interior hw),?_⟩
  intro w hw
  simpa only [Function.comp_apply,toHalf_back (show 0 < w.re from hw).le] using e (interior hw)

theorem Bright.scale (h : Bright U) (hx : 0 < x) : Bright (fun z => U (x*z)) := by
  obtain ⟨p,F,dF,e⟩ := h
  exact ⟨fun _ hz => p _ (scale_half hx hz), F ∘ (fun z => x*z),
    dF.comp (by fun_prop) (scale_half hx), fun _ hz => e _ (scale_half hx hz)⟩

theorem Bright.ray (h : Bright U) (large : 1 ≤ x) : U x ≤ x * U 1 := by
  obtain ⟨p,F,dF,e⟩ := h
  have pos (w : ℂ) (hw : w ∈ rightOpen) : 0 < (F w).re := (e w hw).symm ▸ p w hw
  have q := harnack_bound dF pos large
  rwa [e _ (show 0 < (x:ℂ).re from zero_lt_one.trans_le large),e 1 (by simp [rightOpen])] at q

theorem Bright.antitone (h : Bright U) : AntitoneOn (fun x : ℝ => U x / x) (Ioi 0) := by
  intro x hx y hy le
  have xp : 0 < x := hx
  have yp : 0 < y := hy
  have b := (h.scale xp).ray ((one_le_div xp).mpr le)
  rw [← Complex.ofReal_mul,mul_div_cancel₀ _ xp.ne', mul_one] at b
  change U y / y ≤ U x / x
  rw [div_le_div_iff₀ yp xp]
  exact (mul_le_mul_of_nonneg_right b xp.le).trans_eq (by field_simp)

theorem bright_disk {F : ℂ → ℂ} (df : DifferentiableOn ℂ F (ball 0 1))
    (p : ∀ w ∈ ball (0:ℂ) 1, 0 < (F w).re) (hz : ‖z‖ < 1) :
    (1 - ‖z‖^2) * (F 0).re ≤ 4 * (F z).re := by
  let H := fun w => (F w - F 0) / (F w + conj (F 0))
  have a := p 0 (mem_ball_self zero_lt_one)
  have b := p z (mem_ball_zero_iff.mpr hz)
  have d : DifferentiableOn ℂ H (ball 0 1) :=
    (df.sub (differentiableOn_const _)).div (df.add (differentiableOn_const _))
      (fun _ hw => half_sum_ne (p _ hw) a)
  have maps : MapsTo H (ball 0 1) (closedBall 0 1) :=
    fun _ hw => mem_closedBall_zero_iff.mpr (half_sum_le (p _ hw) a)
  have sm := Complex.norm_le_norm_of_mapsTo_ball d maps (by simp [H]) hz
  unfold H at sm
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (half_sum_ne b a))] at sm
  have eq : F z + conj (F 0) = (2*(F z).re:ℝ) - conj (F z - F 0) := by
    apply Complex.ext <;> simp <;> ring
  have bd := norm_sub_le (((2*(F z).re:ℝ)):ℂ) (conj (F z - F 0))
  rw [← eq,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_conj] at bd
  have low := Complex.re_le_norm (F z + conj (F 0))
  rw [Complex.add_re,Complex.conj_re] at low
  have u : (1-‖z‖) * (F 0).re ≤ (1+‖z‖) * (F z).re := by
    nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hz.le)]
  nlinarith [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+‖z‖),
    mul_le_mul_of_nonneg_right (show (1+‖z‖)^2 ≤ 4 by nlinarith [norm_nonneg z]) b.le]

end Pricing
