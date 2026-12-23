module

public import Excitation.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ} {root ceiling : ℝ} {gain : Readout order} {measure : Gauge (Chain order)}

theorem actuator_ne (order : ℕ) : actuator order ≠ 0 := by
  intro zero
  have last := actuator_last (order := order)
  rw [zero, Pi.zero_apply] at last
  exact zero_ne_one last

theorem Accepts.trace_bounds (good : Accepts root ceiling gain measure) :
    ((order + 1 : ℕ) : ℝ) * (root - 1) ≤ gain (actuator order) ∧
      gain (actuator order) ≤ ceiling + 1 := by
  constructor
  · obtain ⟨poles, hit, _, total⟩ := gain_spectrum gain
    have le (idx : Fin (order + 1)) : (poles idx).re ≤ 1 - root := by
      have small := (Complex.re_le_norm _).trans (good.pole (hit idx))
      rw [Complex.add_re, Complex.ofReal_re] at small
      linarith
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun idx _ => le idx)
    rw [← Complex.re_sum, total, Complex.neg_re, Complex.ofReal_re, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
    linarith
  · exact (le_abs_self _).trans (le_of_mul_le_mul_right (good.gain_bound _)
      (measure.positive (actuator_ne _)))

theorem Accepts.visible (good : Accepts root ceiling gain measure) (large : 1 < root) :
    (root - 1) ^ (order + 1) ≤ |gain (axis 0)| := by
  obtain ⟨poles, hit, product, _⟩ := gain_spectrum gain
  have bound (idx : Fin (order + 1)) : root - 1 ≤ ‖0 - poles idx‖ := by
    have small := (Complex.re_le_norm _).trans (good.pole (hit idx))
    rw [Complex.add_re, Complex.ofReal_re] at small
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.zero_re]
    linarith
  have term := characteristic_low (-gain) 0
  rw [Fin.val_zero, neg_apply, Complex.ofReal_neg, neg_neg,
    Polynomial.coeff_zero_eq_eval_zero, product] at term
  have identity := congrArg norm term
  rw [norm_prod, Complex.norm_real, Real.norm_eq_abs] at identity
  rw [← identity]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (sub_pos.mpr large).le)
    (fun idx _ => bound idx)

theorem unitPrice_floor {dim : ℕ} (positive : 0 < dim) : 1 / 8 ≤ unitPrice dim := by
  cases dim with
  | zero => omega
  | succ order =>
    by_contra! low
    let size := ((order + 1 : ℕ) : ℝ)
    have pos : 0 < size := by unfold size; positivity
    let root := 1 + 4 / size
    have large : 1 < root := lt_add_of_pos_right _ (by positivity)
    have exact_step : size * (root - 1) = 4 := by
      unfold root
      rw [add_sub_cancel_left, mul_div_cancel₀ _ pos.ne']
    have step : size * (root - 1) * (1 / 8) < 1 := by rw [exact_step]; norm_num
    have trial := ticket_of_high large low step
    change Ticket order root (1 - size * (root - 1) * (1 / 8))⁻¹ at trial
    rw [exact_step] at trial
    obtain ⟨_, _, paid⟩ := trial
    have impossible := paid.trace_bounds.1.trans paid.trace_bounds.2
    change size * (root - 1) ≤ _ at impossible
    rw [exact_step] at impossible
    norm_num at impossible

theorem lossValue_le_eight {dim : ℕ} (positive : 0 < dim) : lossValue dim ≤ 8 := by
  have paid := unitPrice_floor positive
  rw [unitPrice, le_inv_comm₀ (by norm_num) (lossValue_pos positive)] at paid
  norm_num at paid
  exact paid

end Excitation
