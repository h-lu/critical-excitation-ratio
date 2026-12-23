module

public import Excitation.Profile
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
open scoped ComplexConjugate
namespace Excitation

abbrev rightOpen := {point : ℂ | 0 < point.re}

theorem half_sum_ne {left right : ℂ} (hl : 0 < left.re) (hr : 0 < right.re) :
    left + conj right ≠ 0 := by
  intro zero
  have eq := congrArg Complex.re zero
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at eq
  linarith

theorem half_sum_le {left right : ℂ} (hl : 0 < left.re) (hr : 0 < right.re) :
    ‖(left - right) / (left + conj right)‖ ≤ 1 := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (half_sum_ne hl hr)), one_mul,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add, Complex.normSq_conj,
    starRingEnd_self_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem harnack_bound {test : ℂ → ℂ} (diff : DifferentiableOn ℂ test rightOpen)
    (pos : ∀ point ∈ rightOpen, 0 < (test point).re) {radius : ℝ} (large : 1 ≤ radius) :
    (test radius).re ≤ radius * (test 1).re := by
  have rad : 0 ≤ (radius : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have diskNorm : ‖toDisk radius‖ = (radius - 1) / (radius + 1) := by
    rw [toDisk, norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr large),
      Real.norm_of_nonneg (by linarith)]
  have inside : ‖toDisk radius‖ < 1 := by
    rw [diskNorm, div_lt_iff₀ (by linarith : 0 < radius + 1)]
    linarith
  let value := test 1
  let trial := fun freq => (test (toHalf freq) - value) / (test (toHalf freq) + conj value)
  have base : 0 < value.re := pos 1 (by simp [rightOpen])
  have map : MapsTo toHalf (ball 0 1) rightOpen :=
    fun _ member => toHalf_pos (mem_ball_zero_iff.mp member)
  have unit (freq : ℂ) (member : freq ∈ ball 0 1) : 1 - freq ≠ 0 := by
    intro eq
    have small := mem_ball_zero_iff.mp member
    rw [← sub_eq_zero.mp eq, norm_one] at small
    exact lt_irrefl _ small
  have half : DifferentiableOn ℂ toHalf (ball 0 1) :=
    DifferentiableOn.div (by fun_prop) (by fun_prop) unit
  have composed := diff.comp half map
  have analytic : DifferentiableOn ℂ trial (ball 0 1) :=
    (composed.sub (differentiableOn_const value)).div
      (composed.add (differentiableOn_const (conj value)))
      (fun _ member => half_sum_ne (pos _ (map member)) base)
  have maps : MapsTo trial (ball 0 1) disk :=
    fun _ member => mem_closedBall_zero_iff.mpr (half_sum_le (pos _ (map member)) base)
  have small := Complex.norm_le_norm_of_mapsTo_ball analytic maps
    (by simp [trial, toHalf, value]) inside
  simp only [trial, toHalf_back rad, diskNorm] at small
  have realpos := pos radius (show 0 < (radius : ℂ).re by rw [Complex.ofReal_re]; linarith)
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (half_sum_ne realpos base))
    (show 0 < radius + 1 by linarith)] at small
  have ident : test radius + conj value = test radius - value + (2 * value.re : ℝ) := by
    apply Complex.ext <;> simp <;> ring
  have le := norm_add_le (test radius - value) ((2 * value.re : ℝ) : ℂ)
  rw [← ident, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at le
  have lower := Complex.re_le_norm (test radius - value)
  rw [Complex.sub_re] at lower
  change (test radius).re ≤ radius * value.re
  nlinarith [small.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr large))]

theorem half_factor_slit {param point : ℂ} (hp : 0 < point.re) (hs : 0 ≤ param.re) :
    1 + param * point ∈ Complex.slitPlane := by
  have pos : 0 < ((1 + param * point) * conj point).re := by
    rw [add_mul, one_mul, mul_assoc, Complex.mul_conj, Complex.add_re, Complex.conj_re,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hs (Complex.normSq_nonneg _))
  rw [Complex.mem_slitPlane_iff]
  by_cases eq : (1 + param * point).im = 0
  · left
    rw [Complex.mul_re, eq, zero_mul, sub_zero, Complex.conj_re] at pos
    exact pos_of_mul_pos_left pos hp.le
  · exact Or.inr eq

theorem half_log_diff {param : ℂ} (hs : 0 ≤ param.re) :
    DifferentiableOn ℂ (fun point => Complex.log (1 + param * point)) rightOpen :=
  DifferentiableOn.clog (by fun_prop) (fun _ hp => half_factor_slit hp hs)

end Excitation
