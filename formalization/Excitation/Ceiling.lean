module

public import Excitation.Quartic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {level duration mass : ℝ}

theorem potential_bounds (positive : 1 ≤ order) (point : Chain order) :
    ‖point‖ ^ 4 ≤ width order ^ 2 * potential point ∧
      potential point ≤ 2048 * ‖point‖ ^ 4 := by
  have estimates := fourth_bounds (energy := dot point point) (mean := average order point)
    (projection_bounds positive point).1
  have energy : dot point point ≤ ‖point‖ ^ 2 := by
    rw [dot_sq, div_le_iff₀ (width_pos order)]
    have term (idx) : point idx ^ 2 ≤ ‖point‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm point idx) 2
    exact (Finset.sum_le_card_nsmul _ _ _ (fun idx _ => term idx)).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]; rfl)
  have lower : ‖point‖ ^ 2 ≤ width order * dot point point := by
    rw [dot_sq, mul_div_cancel₀ _ (width_pos order).ne']
    have nonneg : 0 ≤ ∑ idx, point idx ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.le_sqrt (norm_nonneg _) nonneg, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro idx
    rw [Real.le_sqrt (norm_nonneg _) nonneg, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun pos => point pos ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
  rw [show ‖point‖ ^ 4 = (‖point‖ ^ 2) ^ 2 by ring, potential]
  refine ⟨?_, estimates.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (dot_nonneg _) energy 2) (by norm_num))⟩
  have bound := pow_le_pow_left₀ (sq_nonneg _) lower 2
  rw [mul_pow] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left estimates.1 (sq_nonneg _))

theorem potential_time (positive : 1 ≤ order) (within : level ∈ Icc (0 : ℝ) 1)
    (path : ℝ → Chain order)
    (motion : ∀ time, HasDerivAt path (triangle order (path time) -
      (2 * level * average order (path time)) • ones order) time)
    (nonneg : 0 ≤ duration) :
    potential (path duration) ≤ exp (4 * (priceCap * (1 - level)) * duration) * potential (path 0) := by
  let rate := 4 * (priceCap * (1 - level))
  let profile := fun time => exp (-rate * time) * potential (path time)
  have decay (time : ℝ) : ∃ slope ≤ 0, HasDerivAt profile slope time := by
    have diff := (((hasDerivAt_id' time).const_mul (-rate)).exp).fun_mul
      (potential_deriv (motion time))
    obtain ⟨spread, bend⟩ := projection_bounds positive (path time)
    have growth := fourth_rate_le (energy := dot (path time) (path time))
      (mean := average order (path time)) spread (skew_energy positive).1 bend within
    refine ⟨_, ?_, diff⟩
    unfold rate potential
    linarith only [mul_le_mul_of_nonneg_left growth
      (exp_pos (-(4 * (priceCap * (1 - level))) * time)).le]
  have decreasing : Antitone profile := by
    apply antitone_of_deriv_nonpos
    · exact fun time => (decay time).choose_spec.2.differentiableAt
    intro time
    rw [(decay time).choose_spec.2.deriv]
    exact (decay time).choose_spec.1
  have result := decreasing nonneg
  unfold profile at result
  rw [mul_zero, exp_zero, one_mul, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at result
  exact result

theorem quartic_price (positive : 1 ≤ order) : Priced order (width order)⁻¹ priceCap := by
  obtain ⟨change, col, transform⟩ := triangle_coordinates order
  let gain : Readout order := (2 : ℝ) • (average order).comp change.toContinuousLinearMap
  let off := free order (width order)⁻¹
  let full := fixed (width order)⁻¹ gain
  have action (point : Chain order) (level : ℝ) :
      change (mix off full level point) =
      triangle order (change point) - (2 * level * average order (change point)) • ones order := by
    change change (off point - level • (off point - (off point - gain point • actuator order))) = _
    rw [sub_sub_cancel, map_sub, map_smul, map_smul, col, transform, ← mul_smul]
    change _ - (level * (2 * average order (change point))) • _ = _
    rw [mul_left_comm, ← mul_assoc]
  have uniform (duration mass : ℝ) (mat : EndChain order) (path : Walk off full duration mass mat)
      (initial : Chain order) : potential (change (mat initial)) ≤
      exp (4 * charge 1 priceCap 0 duration mass) * potential (change initial) := by
    induction path generalizing initial with
    | @atom duration level nonneg within =>
      let curve := fun time => change (evolve (mix off full level) time initial)
      have motion (time : ℝ) : HasDerivAt curve (triangle order (curve time) -
          (2 * level * average order (curve time)) • ones order) time := by
        have diff := change.hasFDerivAt.comp_hasDerivAt time
          (evolve_point (mix off full level) initial time)
        rw [ContinuousLinearEquiv.coe_coe, action] at diff
        exact diff
      have compare := potential_time positive within curve motion nonneg
      rw [show 4 * charge 1 priceCap 0 duration (level * duration) =
        4 * (priceCap * (1 - level)) * duration by unfold charge; ring]
      simpa [curve] using compare
    | append _ _ early late =>
      rw [mul_apply_eq_comp, charge_add, mul_add, exp_add, mul_comm (exp _), mul_assoc]
      exact (late _).trans (mul_le_mul_of_nonneg_left (early _) (exp_pos _).le)
  let norm := (euclidean (Chain order)).pull change
  let factor := (width order ^ 2 * 2048) * (norm.inverse * norm.upper) ^ 4
  have fac_pos : 0 < factor := mul_pos (by have := width_pos order; positivity)
    (pow_pos (mul_pos norm.inverse_pos norm.upper_pos) _)
  have envelope : Envelope off full 1 priceCap 0 (log factor / 4) := by
    intro duration mass mat path
    apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
    intro point
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, ← exp_nat_mul, Nat.cast_ofNat, show 4 * (log factor / 4 +
      charge 1 priceCap 0 duration mass) = log factor + 4 * charge 1 priceCap 0 duration mass by ring,
      exp_add, exp_log fac_pos]
    have lower : ‖mat point‖ ≤ norm.inverse * ‖change (mat point)‖ := norm.norm_le _
    have upper : ‖change point‖ ≤ norm.upper * ‖point‖ := norm.le_norm _
    have last := (uniform _ _ _ path point).trans (mul_le_mul_of_nonneg_left
      ((potential_bounds positive _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) upper 4) (by norm_num))) (exp_pos _).le)
    have mid := (potential_bounds positive _).1.trans
      (mul_le_mul_of_nonneg_left last (sq_nonneg _))
    have first := pow_le_pow_left₀ (norm_nonneg _) lower 4
    rw [mul_pow] at first
    refine first.trans ((mul_le_mul_of_nonneg_left mid (show 0 ≤ norm.inverse ^ 4 by positivity)).trans_eq ?_)
    unfold factor
    ring
  obtain ⟨measure, _, _, invariant⟩ := envelope.invariant
  refine ⟨gain, measure, fun point row support => ?_⟩
  simpa [off, full, free_apply, fixed_apply] using invariant.support support

theorem unitPrice_cap {dim : ℕ} (two : 2 ≤ dim) : unitPrice dim ≤ priceCap := by
  cases dim with
  | zero => omega
  | succ order =>
    have bound := (quartic_price (show 1 ≤ order by omega)).bound (inv_pos.mpr (width_pos order))
    change width order * (width order)⁻¹ * unitPrice (order + 1) ≤ _ at bound
    rwa [mul_inv_cancel₀ (width_pos order).ne', one_mul] at bound

end Excitation
