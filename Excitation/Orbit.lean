module

public import Excitation.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)} {step : EndChain order}

def runners (gain : Readout order) (step : EndChain order) (delay : ℕ) : Readout order :=
  gain.comp (step ^ delay)

@[simp] theorem runners_zero (gain : Readout order) (step : EndChain order) :
    runners gain step 0 = gain := by ext point; simp [runners]

theorem runners_succ (gain : Readout order) (step : EndChain order) (delay : ℕ) :
    runners gain step (delay + 1) = (runners gain step delay).comp step := by
  ext point
  simp [runners, pow_succ, mul_apply_eq_comp]

theorem Accepts.runners_le (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) (contract : ∀ point, measure.size (step point) ≤ measure.size point)
    (delay : ℕ) (point : Chain order) :
    |runners gain step delay point| ≤ 3 * measure.size point / measure.size (actuator order) := by
  have control : measure.size ((step ^ delay) point) ≤ measure.size point := by
    induction delay with
    | zero => simp
    | succ delay ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (contract _).trans ih
  apply (le_div_iff₀ (measure.positive (actuator_ne _))).mpr
  exact (good.gain_bound _).trans (mul_le_mul (by linarith) control
    (measure.nonneg _) (by norm_num))

theorem Accepts.runners_last (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) (contract : ∀ point, measure.size (step point) ≤ measure.size point)
    (delay : ℕ) :
    ‖(runners gain step delay (actuator order) : ℂ)‖ ≤ 3 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (good.runners_le hc contract delay _).trans_eq
    (mul_div_cancel_right₀ _ (measure.positive (actuator_ne _)).ne')

theorem Accepts.orbit_bdd (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) (contract : ∀ point, measure.size (step point) ≤ measure.size point)
    (freq : ℂ) :
    BddAbove (range fun delay => ‖outputAt root gain (runners gain step delay) freq‖) := by
  refine ⟨(∑ idx : Fin (order + 1), 3 * measure.size (axis idx) /
      measure.size (actuator order) * ‖freq ^ (order - idx.val)‖ *
      ‖(1 - (root : ℂ) * freq) ^ idx.val‖) / ‖denom root gain freq‖, ?_⟩
  rintro _ ⟨delay, rfl⟩
  simp only [outputAt, liftRow, norm_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  apply Finset.sum_le_sum
  intro idx _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (good.runners_le hc contract _ _) (norm_nonneg _)) (norm_nonneg _)

theorem tail_bound {values : ℕ → ℝ} {coeff cost scale : ℝ}
    (bounded : BddAbove (range values)) (hc : 0 ≤ coeff) (gap : coeff < scale)
    (step : ∀ delay, scale * values delay ≤ cost + coeff * values (delay + 1)) (delay : ℕ) :
    values delay ≤ cost / (scale - coeff) := by
  have pos : 0 < scale := hc.trans_lt gap
  let top := ⨆ idx, values idx
  have est : top ≤ (cost + coeff * top) / scale := by
    apply ciSup_le
    intro idx
    rw [le_div_iff₀ pos, mul_comm]
    exact (step idx).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_ciSup bounded _) hc) _)
  rw [le_div_iff₀ pos] at est
  exact (le_ciSup bounded delay).trans ((le_div_iff₀ (sub_pos.mpr gap)).mpr (by
    change top * _ ≤ _
    linarith))

theorem Accepts.orbit_le (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) {freq : ℂ} (inside : ‖freq‖ < 1) (delay : ℕ) :
    ‖outputAt root gain (runners gain (fixed root gain) delay) freq‖ ≤ 3 / (1 - ‖freq‖) := by
  have contract := fun point => (good point).2
  refine tail_bound (good.orbit_bdd hc contract freq) (norm_nonneg _) inside ?_ delay
  intro idx
  rw [one_mul, outputAt_rec _ (good.den_ne inside), runners_succ]
  refine (norm_add_le _ _).trans (add_le_add (good.runners_last hc contract _) ?_)
  rw [norm_mul]

def reflected (root : ℝ) (gain : Readout order) : EndChain order :=
  (2 : ℝ) • fixed root gain - 1

theorem outputAt_reflected (root : ℝ) (gain row : Readout order) (freq : ℂ) :
    outputAt root gain (row.comp (reflected root gain)) freq =
      2 * outputAt root gain (row.comp (fixed root gain)) freq - outputAt root gain row freq := by
  simp only [outputAt, liftRow, ← mul_div_assoc, ← sub_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro idx _
  simp only [reflected, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, one_apply_eq_self, map_sub, map_smul, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem Smoothed.den_ne (good : Smoothed root ceiling gain measure) {freq : ℂ}
    (gap : ‖freq‖ < ‖2 - freq‖) : denom root gain freq ≠ 0 := by
  obtain ⟨poles, hit, product, _⟩ := gain_spectrum gain
  rw [denom_product root gain poles product, Finset.prod_ne_zero_iff]
  intro idx _
  apply sub_ne_zero.mpr
  intro eq
  have small := mul_le_of_le_one_left (norm_nonneg freq) (good.pole (hit idx))
  rw [← norm_mul, sub_mul, one_mul, mul_assoc, ← eq, mul_one] at small
  exact gap.not_ge small

theorem Smoothed.output_le (good : Smoothed root ceiling gain measure)
    (hc : ceiling ≤ 2) {freq : ℂ} (gap : ‖freq‖ < ‖2 - freq‖) :
    ‖outputAt root gain gain freq‖ ≤ 6 / (‖2 - freq‖ - ‖freq‖) := by
  have contract : ∀ point, measure.size (reflected root gain point) ≤ measure.size point := good.2
  have step (idx : ℕ) :
      ‖2 - freq‖ * ‖outputAt root gain (runners gain (reflected root gain) idx) freq‖ ≤
      6 + ‖freq‖ * ‖outputAt root gain (runners gain (reflected root gain) (idx + 1)) freq‖ := by
    let row := runners gain (reflected root gain) idx
    have recu : (2 - freq) * outputAt root gain row freq =
        2 * (row (actuator order) : ℂ) +
        freq * outputAt root gain (runners gain (reflected root gain) (idx + 1)) freq := by
      rw [runners_succ, outputAt_reflected]
      change _ = 2 * (row (actuator order) : ℂ) + freq *
        (2 * outputAt root gain (row.comp (fixed root gain)) freq - outputAt root gain row freq)
      linear_combination 2 * outputAt_rec row (good.den_ne gap)
    rw [← norm_mul, recu]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul _ _).le)
    rw [norm_mul, Complex.norm_ofNat]
    linarith [show ‖(row (actuator order) : ℂ)‖ ≤ 3 from good.1.runners_last hc contract idx]
  simpa using tail_bound (good.1.orbit_bdd hc contract freq) (norm_nonneg _) gap step 0

end Excitation
