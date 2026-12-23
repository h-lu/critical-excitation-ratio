module

public import Excitation.Connect
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order dim : ℕ} {window ratio : ℝ}

theorem ArbitrarilyFast.weighted {plant : Plant (order + 1)} {input : State (order + 1)}
    (fast : ArbitrarilyFast plant input window ratio) (controlled : Controllable plant input)
    (hw : 0 < window) (allowed : ratio ∈ Ico (0 : ℝ) 1) : Weighted order ratio := by
  obtain ⟨change, tail, column, transform⟩ := controlled.companion
  obtain ⟨tax, uniform⟩ := uniform_connections order
  let radius := min 1 (exp (-tax))
  have radiusPos : 0 < radius := lt_min zero_lt_one (exp_pos _)
  let cost := loss ratio tax + exp (tax + 1 / (1 - ratio)) * ‖tail‖ * window
  let rate := max (max 1 (‖tail‖ / radius)) (max (overhead ratio / window) (cost / window)) + 1
  have left : max 1 (‖tail‖ / radius) < rate := lt_of_le_of_lt (le_max_left _ _)
    (lt_add_one _)
  have right : max (overhead ratio / window) (cost / window) < rate :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have high := (le_max_left _ _).trans left.le
  obtain ⟨gain, decay⟩ := attainable_iff_operator.mp (fast rate)
  have coordinates := unscaled_simulation column transform gain
  obtain ⟨speed, larger, perturb, closed, error, slow, outside, tests⟩ :=
    choose_scale coordinates hw allowed.2.le high decay
  have positive := zero_lt_one.trans_le (high.trans larger)
  have limit := (div_le_iff₀ radiusPos).mp (((le_max_right _ _).trans left.le).trans larger)
  have small : ‖perturb‖ ≤ radius := le_of_mul_le_mul_right
    (error.trans (limit.trans_eq (mul_comm _ _))) positive
  exact test_weighted allowed slow (uniform perturb closed small outside) hw positive error
    ((div_lt_iff₀ hw).mp (((le_max_left _ _).trans_lt right).trans_le larger))
    ((div_lt_iff₀ hw).mp ((le_max_right _ _).trans_lt right)) tests

theorem weighted_equivalence {plant : Plant (order + 1)} {input : State (order + 1)}
    (controlled : Controllable plant input) (hw : 0 < window) (allowed : ratio ∈ Icc (0 : ℝ) 1) :
    ArbitrarilyFast plant input window ratio ↔ Weighted order ratio := by
  refine ⟨fun fast => ?_, fun paid => paid.fast controlled hw allowed.1⟩
  rcases allowed.2.eq_or_lt with eq | strict
  · rw [eq]; exact weighted_one _
  · exact fast.weighted controlled hw ⟨allowed.1, strict⟩

theorem threshold_iff (positive : 0 < dim) {plant : Plant dim} {input : State dim}
    (controlled : Controllable plant input) (hw : 0 < window) (allowed : ratio ∈ Icc (0 : ℝ) 1) :
    ArbitrarilyFast plant input window ratio ↔ gamma dim < ratio := by
  cases dim with
  | zero => exact False.elim (Nat.lt_irrefl _ positive)
  | succ order => exact (weighted_equivalence controlled hw allowed).trans weighted_iff

theorem threshold_ceiling (positive : 0 < dim) {plant : Plant dim} {input : State dim}
    (controlled : Controllable plant input) (hw : 0 < window) :
    ∃ bound : ℝ, ∀ rate, Attainable plant input window (gamma dim) rate → rate ≤ bound := by
  rw [finite_ceiling_iff, threshold_iff positive controlled hw
    ⟨gamma_nonneg dim, (gamma_lt_one dim).le⟩]
  exact lt_irrefl _

end Excitation
