module

public import Analysis46.Rewards
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {w : Block} {r R c α : ℝ} {z : ℂ}

def tax (c : ℝ) := 2/(1-c^2)^2

theorem tax_pos (pc : 0 < c) (cl : c < 1) : 0 < tax c := by
  have p : 0 < 1-c^2 := sub_pos.mpr (pow_lt_one₀ pc.le cl (by decide))
  unfold tax
  positivity

theorem outer_upper (h : 0 ≤ w.1.re) (pc : 0 < c) (cl : c < 1) (_hr : 0 < r)
    (sm : ‖w.1‖ ≤ r) (p : 0 < R) (le : r*R ≤ 1) (nz : 0 < axisPair w R) :
    log (axisPair w R) + reward w (c*R) ≤ tax c*r*R^2*w.1.re := by
  let d := 1-(‖w.1‖*(c*R))^2
  have t : 0 < 1-c^2 := sub_pos.mpr (pow_lt_one₀ pc.le cl (by decide))
  have small : ‖w.1‖*R ≤ 1 := (mul_le_mul_of_nonneg_right sm p.le).trans le
  have high : 1-c^2 ≤ d := by
    apply sub_le_sub_left (pow_le_pow_left₀ (by positivity) _ 2)
    rw [mul_left_comm]
    exact mul_le_of_le_one_right pc.le small
  have dp := t.trans_le high
  have low : (1-(‖w.1‖*R)^2)^2 ≤ d^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by positivity) small))
    apply sub_le_sub_left
    rw [mul_left_comm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) cl.le) _
  have ld := log_le_sub_one_of_pos (div_pos (pow_pos nz 2) (pow_pos dp 2))
  rw [log_div (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat] at ld
  have add : axisPair w R ^ 2 / d^2 - 1 ≤ 4*(w.1.re*R)^2 / d^2 := by
    rw [axis_sq,div_sub' (by positivity),div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have le' : 4*(w.1.re*R)^2 / d^2 ≤ 2*(tax c*r*R^2*w.1.re) := by
    refine (div_le_div_of_nonneg_left (by positivity)
      (pow_pos t 2) (pow_le_pow_left₀ t.le high 2)).trans ?_
    rw [tax]
    field_simp
    nlinarith [(Complex.re_le_norm w.1).trans sm]
  change log (axisPair w R) + -log d ≤ _
  linarith

theorem outer_lower (sm : ‖w.1‖*R < 1) (p : 0 < R) :
    -reward w R ≤ log (axisPair w R) := by
  rw [reward,neg_neg]
  exact log_le_log (sub_pos.mpr (pow_lt_one₀ (by positivity) sm (by decide)))
    ((le_abs_self _).trans (axis_lower w R))

theorem log_rest_le (v : Valid true L) (pc : 0 < c) (cl : c < 1) (hr : 0 < r)
    (hz : z.re = 0) (p : 0 < ‖z‖) (le : r*‖z‖ ≤ 1) :
    2*log ‖blockProd (rest L r) z‖ + rewardSum (rest L r) (c*‖z‖) ≤
      tax c*r*‖z‖^2*totalMass (rest L r) := by
  have h := v.rest hr
  have sw := weights_sum h (mul_pos pc p) (fun j => by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right pc.le
      ((mul_le_mul_of_nonneg_right (rest_lt L hr j).le p.le).trans le)) cl
  refine hasSum_le (fun j => ?_) ((log_blocks h hz).add sw.hasSum)
    (h.mass.hasSum.mul_left (tax c*r*‖z‖^2))
  have t := outer_upper (h.re j) pc cl hr (rest_lt L hr _).le p le
    (axis_pos (h.exact j) hz (h.ne_factor hz.ge j))
  rw [weights,← mul_add,mass,mul_left_comm]
  exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)

theorem log_rest_ge (v : Valid true L) (hr : 0 < r) (hz : z.re = 0) (p : 0 < ‖z‖)
    (le : r*‖z‖ < 1) :
    -rewardSum (rest L r) ‖z‖ ≤ 2*log ‖blockProd (rest L r) z‖ := by
  have h := v.rest hr
  have ok (j : ℕ) := mul_le_mul_of_nonneg_right (rest_lt L hr j).le p.le
  have sw := weights_sum h p ok le
  refine hasSum_le (fun j => ?_) sw.hasSum.neg (log_blocks h hz)
  rw [weights,← mul_neg]
  exact mul_le_mul_of_nonneg_left (outer_lower ((ok j).trans_lt le) p) (Nat.cast_nonneg _)

end Pricing
