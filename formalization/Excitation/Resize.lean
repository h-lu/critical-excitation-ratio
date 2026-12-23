module

public import Excitation.InflationError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set
namespace Excitation

def Tall (base : ℝ) (dim : ℕ) : Prop := base ^ 2000 * Real.exp (base ^ 700) ≤ (dim : ℝ)

variable {dim width target count : ℕ} {poly : ℂ[X]} {point : ℂ} {base total rate cap : ℝ}

theorem Tall.mono (tall : Tall base dim) (ge : dim ≤ target) : Tall base target :=
  le_trans tall (by exact_mod_cast ge)

theorem Tall.long (tall : Tall base dim) (high : Huge base) : base ^ 2000 ≤ (dim : ℝ) :=
  le_trans (le_mul_of_one_le_right (pow_nonneg high.pos.le _)
    (Real.one_le_exp (pow_nonneg high.pos.le _))) tall

theorem Tall.positive (tall : Tall base dim) (high : Huge base) : 0 < dim := by
  exact_mod_cast (pow_pos high.pos 2000).trans_le (tall.long high)

theorem Tall.inverse (tall : Tall base dim) (high : Huge base) :
    Real.exp (base ^ 700) / dim ≤ 1 / base ^ 2000 := by
  have pos : 0 < (dim : ℝ) := by exact_mod_cast tall.positive high
  rw [div_le_div_iff₀ pos (pow_pos high.pos _), one_mul, mul_comm]
  exact tall

theorem Tall.short (tall : Tall base dim) (high : Huge base) (small : (dim : ℝ) * rate ≤ 1) :
    rate ≤ 1 / base ^ 2000 := by
  have pos : 0 < (dim : ℝ) := by exact_mod_cast tall.positive high
  rw [mul_comm, ← le_div_iff₀ pos] at small
  exact small.trans (one_div_le_one_div_of_le (pow_pos high.pos _) (tall.long high))

theorem Tall.cost (tall : Tall base dim) (high : Huge base) (mass : (dim : ℝ) * rate ≤ 1) :
    rate * (4 * base ^ 300) ^ 2 ≤ 1 / 128 := by
  have pos := high.pos
  refine (mul_le_mul_of_nonneg_right (tall.short high mass)
    (sq_nonneg (4 * base ^ 300))).trans ?_
  field_simp
  linarith [high.big (expon := 1400) (by decide)]

theorem Tall.tame (tall : Tall base dim) (high : Huge base) (mass : (dim : ℝ) * rate ≤ 1) :
    44 * rate * (4 * base ^ 300) ^ 2 * Real.exp (base ^ 700) ≤ 1 / base ^ 1100 := by
  have pos := high.pos
  have positive : 0 < (dim : ℝ) := by exact_mod_cast tall.positive high
  have bound : rate * Real.exp (base ^ 700) ≤ 1 / base ^ 2000 := by
    rw [mul_comm, ← le_div_iff₀ positive] at mass
    refine le_trans ?_ (tall.inverse high)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using mass) (Real.exp_pos _).le
  calc
    _ = 44 * (4 * base ^ 300) ^ 2 * (rate * Real.exp (base ^ 700)) := by ring
    _ ≤ 44 * (4 * base ^ 300) ^ 2 * (1 / base ^ 2000) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ _ := by
      field_simp
      linarith [high.big (expon := 300) (by decide)]

theorem Tall.shrink_cost (tall : Tall base dim) (high : Huge base) :
    8 * (2 * Real.exp (base ^ 700)) / dim ≤ 1 / base ^ 1100 := by
  have pos := high.pos
  rw [mul_div_assoc, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tall.inverse high)
    (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  field_simp
  linarith [high.big (expon := 900) (by decide)]

theorem resize_poly (high : Huge base) (old : Tall base dim) (many : Tall base target)
    (pos : 0 < rate) (mass : (dim : ℝ) * rate ≤ 1) (valid : Shield dim rate cap poly)
    (bounded : ∀ test : ℂ, ‖test‖ ≤ 5 * base ^ 300 → ‖poly.eval test‖ ≤ Real.exp (base ^ 700)) :
    ∃ next : ℂ[X], Shield target (dim * rate / target) cap next ∧
      ∀ point : ℂ, ‖point‖ ≤ base ^ 300 → ‖next.eval point - poly.eval point‖ ≤ 1 / base ^ 1000 := by
  have positive := high.pos
  have dimPos := old.positive high
  have targetPos := many.positive high
  let expanded := inflate dim target rate poly
  have wide : 1 ≤ base ^ 300 := one_le_pow₀ high.one
  have error (point : ℂ) (near : ‖point‖ ≤ 4 * base ^ 300) :
      ‖expanded.eval point - poly.eval point‖ ≤ 1 / base ^ 1100 :=
    (inflation_error valid.degree pos mass (by linarith : 1 ≤ 4 * base ^ 300) (old.cost high mass)
      (Real.exp_pos _).le (fun test inside => bounded test (by linarith))
        dimPos targetPos near).trans (old.tame high mass)
  have window : CoeffWindow (base ^ 300) (2 * Real.exp (base ^ 700)) expanded := by
    apply coeff_window (by positivity)
    intro point inside
    have le := norm_sub_norm_le (expanded.eval point) (poly.eval point)
    have large : 1 ≤ Real.exp (base ^ 700) := Real.one_le_exp (by positivity)
    linarith [error point inside, bounded point (by linarith), high.tiny (expon := 1100) (by decide)]
  have shield : Shield (dim * target) (dim * rate / ((dim * target : ℕ) : ℝ)) cap expanded := by
    have eq : dim * rate / ((dim * target : ℕ) : ℝ) = rate / target := by
      rw [Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (dim : ℝ) ≠ 0)]
    rw [eq]
    exact valid.inflate targetPos pos
  obtain ⟨next, final, close⟩ := reduce_to targetPos
    (Nat.le_mul_of_pos_left target dimPos) (by positivity) (by positivity) (by positivity) shield window
  refine ⟨next, final, fun point inside => ?_⟩
  have trim := (close point inside).trans (sub_le_self _ (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expanded.eval point) _).trans
    ((add_le_add (trim.trans (many.shrink_cost high)) (error point (by linarith))).trans ?_)
  rw [← two_mul]
  field_simp
  linarith [high.big (expon := 100) (by decide)]

end Excitation
