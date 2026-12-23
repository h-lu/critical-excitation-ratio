module

public import Analysis46.Ray
public import Analysis46.Tests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real
variable {m n : ℕ} {k : Gain m} {s c x : ℝ} {p : Fin (m+1) → ℂ} {z : ℂ}

theorem round_size (hs : 0 < s) (h : Round s z) : ‖z‖ ≤ 1/s := by
  by_cases ne : z = 0
  · rw [ne,norm_zero]; positivity
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  rw [one_mul,mul_comm _ s,mul_assoc,← sq]
  exact h.trans (Complex.re_le_norm z)

theorem log_factor_one (hs : 0 < s) (h : Round s z) :
    log ‖1+z‖ ≤ (2+s⁻¹)*z.re := by
  have hp := round_nonneg hs.le h
  have b := norm_one_add_ge hp
  have l := log_le_sub_one_of_pos (zero_lt_one.trans_le b)
  have u : ‖z‖^2 ≤ s⁻¹*z.re := (le_inv_mul_iff₀ hs).mpr h
  nlinarith [norm_one_add_sq z]

theorem log_packet (p : Fin n → ℂ) (hx : 0 ≤ x) (hp : ∀ j, p j ∈ half) :
    log ‖packet p x‖ = ∑ j, log ‖1+p j*x‖ := by
  rw [packet,norm_prod,log_prod]
  exact fun j _ => norm_ne_zero_iff.mpr (one_plus_ne (by rw [Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]; exact mul_nonneg (hp j) hx))

def ceilingLog (s : ℝ) := log (4*(1+envelope s)) + (2+s⁻¹)*(3/s)

theorem Small.ceil_pos (hs : Small s) : 0 < ceilingLog s := by
  have sp := hs.1
  have ep := hs.env_pos
  exact add_pos (log_pos (by linarith)) (by positivity)

theorem Frame.log_one (f : Frame k s c) (sp : Spectrum k p) :
    log ‖packet (moved s p) 1‖ ≤ (2+s⁻¹)*(3/s) := by
  have pos := f.small.1
  have lp := log_packet (moved s p) zero_le_one
    (fun j => round_nonneg pos.le (sp.round pos.le j))
  rw [Complex.ofReal_one] at lp
  rw [lp]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((f.sum_upper sp).trans ((sub_le_self _ zero_le_one).trans (f.small.bound f.hi)))
    (by positivity : 0 ≤ 2+s⁻¹))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [mul_one]; exact log_factor_one pos (sp.round pos.le j)

def weightedLog (s : ℝ) (P : ℂ → ℂ) (z : ℂ) := log ((1+envelope s)*‖1+z‖^2 * ‖P z‖)

theorem Frame.bright (f : Frame k s c) (g : Growth k c 0) (sp : Spectrum k p) :
    Bright (weightedLog s (packet (moved s p))) := by
  let F (w : ℂ) := ((1+envelope s:ℝ):ℂ) * (1+w)^2 * packet (moved s p) w
  have ep := f.small.env_pos
  have eq (w : ℂ) : ‖F w‖ = (1+envelope s)*‖1+w‖^2 * ‖packet (moved s p) w‖ := by
    unfold F
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have diff : DifferentiableOn ℂ F rightOpen :=
    (Differentiable.mul (by fun_prop) (packet_diff _)).differentiableOn
  suffices h : ∀ w ∈ rightOpen, 1 < ‖F w‖ by
    have e : weightedLog s (packet (moved s p)) = (fun z => log ‖F z‖) := by
      funext w; rw [weightedLog,eq]
    rw [e]
    exact bright_log diff h
  intro w hw
  have pos : 0 < w.re := hw
  have one := norm_one_add_ge (re_div_pos pos (f.small.reach_pos m)).le
  rw [eq]
  refine ((one_le_pow₀ one).trans (f.moving g sp pos)).trans_lt ?_
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith)
    (pow_pos (norm_pos_iff.mpr (one_plus_ne pos.le)) _))
    (norm_pos_iff.mpr (sp.nozero f.small.1 pos.le))

theorem Frame.ray (f : Frame k s c) (g : Growth k c 0) (sp : Spectrum k p)
    (hx : 1 ≤ x) : log ‖packet (moved s p) x‖ ≤ ceilingLog s * x := by
  let P := packet (moved s p)
  have ep := f.small.env_pos
  have ge : 1 ≤ (1+envelope s)*‖1+(x:ℂ)‖^2 := one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (norm_one_add_ge (by simpa using (zero_le_one.trans hx))))
  have up : weightedLog s P 1 ≤ ceilingLog s := by
    have eq : ‖(1:ℂ)+1‖^2 = 4 := by norm_num
    rw [weightedLog,eq,mul_comm (1+envelope s),log_mul (by positivity)
      (norm_ne_zero_iff.mpr (sp.nozero f.small.1 one_half))]
    exact add_le_add le_rfl (f.log_one sp)
  apply le_trans _ ((f.bright g sp).ray hx |>.trans
    ((mul_le_mul_of_nonneg_left up (zero_le_one.trans hx)).trans_eq (mul_comm ..)))
  exact log_le_log (norm_pos_iff.mpr (sp.nozero f.small.1 (show 0 ≤ (x:ℂ).re from zero_le_one.trans hx)))
    (le_mul_of_one_le_left (norm_nonneg _) ge)

end Pricing
