module

public import Analysis46.TwoPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real

def phase (j : ℕ) : ℂ := -2 * (1 - Complex.I * π * ((j:ℂ)+1/2))
def rootRatio (l j : ℕ) := Complex.exp (phase j * (l:ℂ)⁻¹)
def location (a b : ℝ) (D m j : ℕ) : ℂ :=
  d m * ((upper a b:ℂ) - lower a b * rootRatio (width D m) j) /
    (1 - rootRatio (width D m) j)

theorem phase_re (j : ℕ) : (phase j).re = -2 := by
  simp [phase,Complex.mul_re]

theorem phase_ne (j : ℕ) : phase j ≠ 0 := by
  intro h
  have := phase_re j
  simp [h] at this

theorem exp_phase (j : ℕ) : Complex.exp (phase j) = -(q:ℂ) := by
  have h : phase j = -2 + (π * Complex.I + j * (2 * π * Complex.I)) := by
    unfold phase
    ring
  rw [h,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,
    Complex.exp_two_pi_mul_I,one_pow,mul_one,mul_neg_one]
  simp [q]

theorem rootRatio_pow {l : ℕ} (hl : 0 < l) (j : ℕ) : (rootRatio l j)^l = -(q:ℂ) := by
  unfold rootRatio
  rw [← Complex.exp_nat_mul,mul_comm (phase j),← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'),one_mul,exp_phase]

theorem rootRatio_ne {l : ℕ} (hl : 0 < l) (j : ℕ) : 1 - rootRatio l j ≠ 0 := by
  intro h
  have eq := rootRatio_pow hl j
  rw [← sub_eq_zero.mp h,one_pow] at eq
  exact q_ne (add_eq_zero_iff_eq_neg.mpr eq)

theorem rootRatio_limit (D j : ℕ) :
    Tendsto (fun m => rootRatio (width D m) j) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (width_large D)
  simpa [rootRatio,Function.comp_def] using (h.const_mul (phase j)).cexp

theorem rootRatio_linear (D j : ℕ) :
    Tendsto (fun m => (width D m:ℂ) * (1 - rootRatio (width D m) j)) atTop (𝓝 (-phase j)) := by
  have der : HasDerivAt (fun z => Complex.exp (phase j * z)) (phase j) (0:ℂ) := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (phase j)).cexp
  have t : Tendsto (fun m => (width D m:ℂ)⁻¹) atTop (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp
      (width_large D), ?_⟩
    filter_upwards [width_pos D] with m hm
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  simpa [Function.comp_def,smul_eq_mul,rootRatio,← mul_neg] using
    ((hasDerivAt_iff_tendsto_slope_zero.mp der).comp t).neg

theorem location_limit (a b : ℝ) (D j : ℕ) :
    Tendsto (fun m => location a b D m j) atTop (𝓝 (mu b j)) := by
  have num := (width_mul D).ofReal.mul
    (((rootRatio_limit D j).const_mul (lower a b:ℂ)).const_sub (upper a b:ℂ))
  have lim := num.div (rootRatio_linear D j) (neg_ne_zero.mpr (phase_ne j))
  have eq : ((1:ℝ):ℂ) * ((upper a b:ℂ) - lower a b * (1:ℂ)) / (-phase j) = mu b j := by
    have e : (upper a b:ℂ) - lower a b * (1:ℂ) = 2*b := by
      unfold upper lower
      push_cast
      ring
    rw [e,Complex.ofReal_one,one_mul,phase,neg_mul,neg_neg,mul_div_mul_left _ _ (by norm_num)]
    rfl
  rw [eq] at lim
  apply lim.congr'
  filter_upwards [width_pos D] with m hm
  simp only [Pi.div_apply,Complex.ofReal_mul,Complex.ofReal_natCast,location]
  rw [mul_assoc,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]

end Pricing
