module

public import Excitation.PowerError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric
namespace Excitation

variable {dim width : ℕ} {poly : ℂ[X]} {point : ℂ} {rate radius bound : ℝ}

theorem polynomial_step (poly : ℂ[X]) (point : ℂ) {other : ℂ} (small : ‖other - point‖ < 1)
    (bounded : ∀ test : ℂ, ‖test - point‖ ≤ 1 → ‖poly.eval test‖ ≤ bound) :
    ‖poly.eval other - poly.eval point‖ ≤ 2 * bound * ‖other - point‖ := by
  have maps : MapsTo (valueOf poly) (ball point 1) (closedBall (poly.eval point) (2 * bound)) := by
    intro test inside
    rw [mem_closedBall, dist_eq_norm, valueOf, two_mul]
    rw [mem_ball, dist_eq_norm] at inside
    exact (norm_sub_le _ _).trans (add_le_add (bounded test inside.le) (bounded point (by simp)))
  have estimate := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := valueOf poly) (z := other)
    poly.differentiable.differentiableOn maps (by rwa [mem_ball, dist_eq_norm])
  rwa [dist_eq_norm, dist_eq_norm, div_one] at estimate

theorem inflation_scale (pos : 0 < rate) (mass : (dim : ℝ) * rate ≤ 1)
    (rad : 1 ≤ radius) (small : rate * radius ^ 2 ≤ 1 / 128)
    (positive : 0 < dim) (many : 0 < width) (near : ‖point‖ ≤ radius) :
    let den := (evenPoly width rate).eval point
    let num := (oddPoly width rate).eval point
    den ≠ 0 ∧ ‖den ^ dim - 1‖ ≤ 12 * rate * radius ^ 2 ∧
      ‖num / den - point‖ ≤ 16 * rate * radius ^ 2 := by
  let den := (evenPoly width rate).eval point
  let num := (oddPoly width rate).eval point
  have low := zero_lt_one.trans_le rad
  have notLarge : rate * radius ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left (show radius ≤ radius ^ 2 by nlinarith) pos.le]
  have tiny : rate * ‖point‖ ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left (show ‖point‖ ≤ radius ^ 2 by nlinarith) pos.le]
  obtain ⟨left, right⟩ := pulse_errors many pos tiny
  have le : ‖den - 1‖ ≤ 4 * rate ^ 2 * radius ^ 2 :=
    left.trans (by gcongr)
  have count : (dim : ℝ) * ‖den - 1‖ ≤ 4 * rate * radius ^ 2 := by
    refine (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_right mass (show 0 ≤ 4 * rate * radius ^ 2 by positivity)]
  have cap := (le_mul_of_one_le_left (norm_nonneg _) (show (1 : ℝ) ≤ dim by
    exact_mod_cast positive)).trans count
  have lower : 1 / 2 ≤ ‖den‖ := by
    have one := norm_sub_norm_le (1 : ℂ) den
    rw [norm_one, norm_sub_rev] at one
    linarith
  have nonzero := norm_pos_iff.mp (show 0 < ‖den‖ by linarith)
  refine ⟨nonzero, ?_, ?_⟩
  · have power := power_linear positive (count.trans (show 4 * rate * radius ^ 2 ≤ 1 / 2 by linarith))
    rw [add_sub_cancel] at power
    change ‖den ^ dim - 1‖ ≤ _
    linarith
  · have step : ‖point * (den - 1)‖ ≤ 4 * rate * radius ^ 2 := by
      rw [norm_mul]
      refine (mul_le_mul near le (norm_nonneg _) low.le).trans ?_
      linarith [mul_le_mul_of_nonneg_right notLarge (show 0 ≤ 4 * rate * radius ^ 2 by positivity)]
    have base : ‖num - point‖ ≤ 4 * rate * radius ^ 2 := right.trans (by gcongr)
    change ‖num / den - point‖ ≤ _
    rw [show num / den - point = (num - point - point * (den - 1)) / den by field_simp; ring,
      norm_div, div_le_iff₀ (norm_pos_iff.mpr nonzero)]
    refine ((norm_sub_le _ _).trans (add_le_add base step)).trans ?_
    linarith [mul_le_mul_of_nonneg_left lower (show 0 ≤ rate * radius ^ 2 by positivity)]

theorem inflation_error (degree : poly.natDegree ≤ dim) (pos : 0 < rate)
    (mass : (dim : ℝ) * rate ≤ 1) (rad : 1 ≤ radius) (small : rate * radius ^ 2 ≤ 1 / 128)
    (nonneg : 0 ≤ bound)
    (bounded : ∀ test : ℂ, ‖test‖ ≤ radius + 1 → ‖poly.eval test‖ ≤ bound)
    (positive : 0 < dim) (many : 0 < width) (near : ‖point‖ ≤ radius) :
    ‖(inflate dim width rate poly).eval point - poly.eval point‖ ≤
      44 * rate * radius ^ 2 * bound := by
  let den := (evenPoly width rate).eval point
  let other := (oddPoly width rate).eval point / den
  obtain ⟨nz, scale, move⟩ := inflation_scale pos mass rad small positive many near
  have short : ‖other - point‖ < 1 := move.trans_lt (by linarith)
  have localBound (test : ℂ) (le : ‖test - point‖ ≤ 1) : ‖poly.eval test‖ ≤ bound := by
    apply bounded
    linarith [norm_sub_norm_le test point]
  have left := polynomial_step poly point short localBound
  have right := localBound other short.le
  rw [inflate, polar_eval degree _ nz]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (poly.eval other) _).trans ?_
  change ‖den ^ dim * poly.eval other - poly.eval other‖ + _ ≤ _
  rw [← sub_one_mul, norm_mul]
  have first := mul_le_mul scale right (norm_nonneg _) (by positivity)
  have second := left.trans (mul_le_mul_of_nonneg_left move (by positivity))
  change ‖den ^ dim - 1‖ * ‖poly.eval other‖ + ‖poly.eval other - poly.eval point‖ ≤ _
  exact (add_le_add first second).trans_eq (by ring)

end Excitation
