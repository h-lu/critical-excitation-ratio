module

public import Excitation.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate : ℝ}

structure Adjustment (base : ℝ) (params : Fin dim → ℂ) (rate newRate eps : ℝ)
    (count : ℕ) (extra : ℝ) : Prop where
  spec : Precision base dim count rate eps
  profile : Profile params rate
  matching : MatchedRates params rate newRate eps count extra
  extraRange : extra ∈ Icc (1 / base ^ 96) (4 / base ^ 95)
  quadratic : 1 / base ^ 101 ≤ (count : ℝ) * extra ^ 2
  retained : (dim : ℝ) * rate - 5 / base ^ 5 ≤ ((dim + count : ℕ) : ℝ) * newRate

theorem Precision.adjust (spec : Precision base dim count rate eps)
    (good : Profile params rate) :
    ∃ (extra newRate : ℝ), Adjustment base params rate newRate eps count extra := by
  let large := (bigSet params count).card
  let energy := 2 * eps * (dim * rate + residualMass params count) - large * eps ^ 2
  have high := spec.high
  have pos := high.pos
  have positive := spec.damp.1
  have long := zero_lt_one.trans_le spec.num
  have mass := residualMass_bounds good count
  have lower : 1 / base ^ 101 ≤ energy := by
    rw [show 1 / base ^ 101 = eps * (1 / base) by rw [spec.damping]; field_simp]
    have enough : (large : ℝ) * eps ≤ 1 / base := spec.allowance good
    unfold energy
    nlinarith only [mul_le_mul_of_nonneg_left enough positive.le,
      mul_le_mul_of_nonneg_left spec.mass.1 positive.le, mul_nonneg positive.le mass.1]
  have upper : energy ≤ 14 * eps := by
    unfold energy
    nlinarith only [mul_le_mul_of_nonneg_left spec.mass.2 positive.le,
      mul_le_mul_of_nonneg_left mass.2 positive.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) large)
        (sq_nonneg eps)]
  let extra := Real.sqrt (energy / count)
  have nonneg : 0 ≤ extra := Real.sqrt_nonneg _
  have eq : (count : ℝ) * extra ^ 2 = energy := by
    have en : 0 ≤ energy := le_trans (by positivity) lower
    rw [show extra ^ 2 = energy / count from Real.sq_sqrt (div_nonneg en long.le),
      mul_div_cancel₀ _ long.ne']
  have thin : extra ≤ 4 / base ^ 95 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ long
    rw [eq, spec.number]
    apply upper.trans
    rw [spec.damping]
    field_simp
    norm_num
  have visible : 1 / base ^ 96 ≤ extra := by
    apply le_of_sq_le_sq _ nonneg
    apply le_of_mul_le_mul_left _ long
    rw [eq, spec.number]
    apply le_trans _ lower
    field_simp
    exact high.one
  have spend : (count : ℝ) * extra ≤ 4 / base ^ 5 := by
    refine (mul_le_mul_of_nonneg_left thin long.le).trans ?_
    rw [spec.number]
    field_simp
    norm_num
  have fee : (large : ℝ) * eps ≤ 1 / base ^ 5 := by
    refine (spec.shift good).trans ?_
    field_simp
    linarith [high.big (expon := 5) (by decide)]
  let newRate := (dim * rate - large * eps - count * extra) / ((dim + count : ℕ) : ℝ)
  have total : 0 < ((dim + count : ℕ) : ℝ) := by rw [Nat.cast_add]; linarith [spec.width]
  have first : ((dim + count : ℕ) : ℝ) * newRate = dim * rate - large * eps - count * extra :=
    mul_div_cancel₀ _ total.ne'
  refine ⟨extra, newRate, spec, good, ⟨first, eq⟩, ⟨visible, thin⟩, lower.trans_eq eq.symm, ?_⟩
  rw [first]
  simp only [div_eq_mul_inv] at fee spend ⊢
  linarith

variable (change : Adjustment base params rate newRate eps count extra)
include change

theorem Adjustment.thin : 0 < extra :=
  (one_div_pos.mpr (pow_pos change.spec.high.pos _)).trans_le change.extraRange.1

theorem Adjustment.newDim : base ^ 500 ≤ ((dim + count : ℕ) : ℝ) := by
  rw [Nat.cast_add]
  exact change.spec.dimension.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem Adjustment.newMass : ((dim + count : ℕ) : ℝ) * newRate ∈ Icc (1 / (2 * base)) 1 := by
  constructor
  · refine le_trans ?_ change.retained
    have pos := change.spec.high.pos
    have fee : 5 / base ^ 5 ≤ 1 / (2 * base) := by
      field_simp
      linarith [change.spec.high.big (expon := 4) (by decide)]
    have eq : 1 / base = 2 * (1 / (2 * base)) := by field_simp
    linarith [change.spec.mass.1]
  · rw [change.matching.first]
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) change.thin.le)).trans
      ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) change.spec.damp.1.le)).trans
        change.spec.mass.2)

theorem Adjustment.positive : 0 < newRate := by
  have pos := change.spec.high.pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) change.newMass.1)
    (Nat.cast_nonneg _)

theorem Adjustment.le_rate : newRate ≤ rate := by
  apply le_of_mul_le_mul_left _ change.spec.width
  calc
    _ ≤ ((dim + count : ℕ) : ℝ) * newRate := by
      gcongr
      · exact change.positive.le
      · exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [change.matching.first]
      exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) change.thin.le)).trans
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) change.spec.damp.1.le))

theorem Adjustment.tiny : newRate ≤ 1 / base ^ 500 :=
  change.le_rate.trans change.spec.small

theorem Adjustment.extra_le : extra ≤ 1 := by
  have pos := change.spec.high.pos
  refine change.extraRange.2.trans ?_
  field_simp
  linarith [change.spec.high.big (expon := 95) (by decide)]

theorem Adjustment.short : eps * (2 * base ^ 51) ≤ 1 / 2 := by
  have pos := change.spec.high.pos
  rw [change.spec.damping]
  field_simp
  linarith [change.spec.high.big (expon := 49) (by decide)]

theorem Adjustment.sparse : extra * (2 * base ^ 51) ≤ 1 / 2 := by
  have pos := change.spec.high.pos
  refine (mul_le_mul_of_nonneg_right change.extraRange.2 (by positivity : 0 ≤ 2 * base ^ 51)).trans ?_
  field_simp
  linarith [change.spec.high.big (expon := 44) (by decide)]

theorem Adjustment.slow : rate * (2 * base ^ 51) ≤ 1 / 2 := by
  have pos := change.spec.high.pos
  refine (mul_le_mul_of_nonneg_right change.spec.small (by positivity : 0 ≤ 2 * base ^ 51)).trans ?_
  field_simp
  linarith [change.spec.high.big (expon := 449) (by decide)]

end Excitation
