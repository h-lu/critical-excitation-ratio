module

public import Excitation.Poles
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {row : Readout order} {root : ℂ}

def mode (order : ℕ) (root : ℂ) (time : ℝ) : Chain order :=
  fun idx => (root ^ idx.val * Complex.exp (time * root)).re

theorem mode_deriv (pole : (characteristic row).IsRoot root) (time : ℝ) :
    HasDerivAt (mode order root) (drift row (mode order root time)) time := by
  have scalar (index : ℕ) : HasDerivAt
      (fun moment : ℝ => (root ^ index * Complex.exp (moment * root)).re)
      (root ^ (index + 1) * Complex.exp (time * root)).re time := by
    have derivative := ((((hasDerivAt_id' (time : ℂ)).mul_const root).cexp).const_mul
      (root ^ index)).real_of_complex
    rw [show root ^ (index + 1) * Complex.exp (time * root) =
      root ^ index * (Complex.exp (time * root) * (1 * root)) by ring]
    exact derivative
  rw [hasDerivAt_pi]
  intro idx
  cases idx using Fin.lastCases with
  | cast idx =>
    simp only [drift_apply, Pi.add_apply, shift_early, Pi.smul_apply, actuator_early,
      smul_zero, add_zero]
    exact scalar idx.val
  | last =>
    simp only [drift_apply, Pi.add_apply, shift_last, Pi.smul_apply, actuator_last,
      smul_eq_mul, mul_one, zero_add]
    have eq : row (mode order root time) =
        (root ^ (order + 1) * Complex.exp (time * root)).re := by
      rw [readout_sum, pole_iff.mp pole, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro idx _
      rw [mul_assoc]
      simp [mode, Complex.mul_re]
    rw [eq]
    exact scalar order

theorem mode_endpoint (pole : (characteristic row).IsRoot root) (time : ℝ) :
    evolve (drift row) time (mode order root (-time)) = mode order root 0 := by
  let path (moment : ℝ) := mode order root (moment - time)
  have motion (moment : ℝ) : HasDerivAt path (drift row (path moment)) moment := by
    simpa [path, Function.comp_def] using (mode_deriv pole (moment - time)).scomp moment
      ((hasDerivAt_id' moment).sub_const time)
  have same : (fun moment => evolve (drift row) moment (mode order root (-time))) = path :=
    ODE_solution_unique_univ (v := fun _ => drift row) (s := fun _ => univ) (t₀ := 0)
      (fun _ => (drift row).lipschitzWith.lipschitzOnWith)
      (fun moment => ⟨evolve_point _ _ _, mem_univ _⟩)
      (fun moment => ⟨motion _, mem_univ _⟩) (by simp [path])
  simpa only [path, sub_self] using congrFun same time

theorem pole_growth (pole : (characteristic row).IsRoot root) {time : ℝ} (nonneg : 0 ≤ time) :
    exp (-‖root‖ * time) ≤ ‖evolve (drift row) time‖ * max 1 ‖root‖ ^ order := by
  have initial : ‖mode order root (-time)‖ ≤ max 1 ‖root‖ ^ order * exp (‖root‖ * time) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro idx
    rw [mode, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_exp]
    refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right (1 : ℝ) _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (show idx.val ≤ order by omega)))
      (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs root.re |>.trans (Complex.abs_re_le_norm _)) nonneg]
  have endpoint : 1 ≤ ‖mode order root 0‖ := by
    simpa [mode] using norm_le_pi_norm (mode order root 0) 0
  rw [← mode_endpoint pole time] at endpoint
  have estimate := endpoint.trans (((evolve (drift row) time).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left initial (norm_nonneg _)))
  rw [← mul_assoc] at estimate
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact estimate

theorem pole_slow (pole : (characteristic row).IsRoot root) (unit : ‖root‖ = 1) :
    Slow (drift row) := fun time ht => by simpa [unit] using pole_growth pole ht

theorem TestDecay.pole {off : EndChain order} {window ratio rate : ℝ}
    (decay : TestDecay off (drift row) window ratio (rate * window)) (hw : 0 < window)
    (hr : ratio ≤ 1) (zero : (characteristic row).IsRoot root) : rate ≤ ‖root‖ := by
  obtain ⟨constant, bound⟩ := decay
  by_contra! high
  let scale := max 1 ‖root‖ ^ order
  have pos := mul_pos (sub_pos.mpr high) hw
  obtain ⟨count, long⟩ := exists_nat_gt ((constant + scale) / ((rate - ‖root‖) * window))
  have nonneg : 0 ≤ (count : ℝ) * window := by positivity
  have runs : Runs off (drift row) Control.active (count * window)
      (evolve (drift row) (count * window)) := by
    simpa only [mix_one, Control.active] using (Runs.atom (off := off) (full := drift row) nonneg
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))
  have upper := bound count _ _ runs Control.active (Control.active_cycle _ hw.le)
    (by simpa [Control.active] using mul_le_of_le_one_left hw.le hr)
  have scaleBound : scale ≤ exp scale := by linarith [add_one_le_exp scale]
  have inequality := (pole_growth zero nonneg).trans (mul_le_mul upper scaleBound
    (by positivity) (exp_pos _).le)
  rw [← exp_add, exp_le_exp] at inequality
  linarith [(div_lt_iff₀ pos).mp long]

end Excitation
