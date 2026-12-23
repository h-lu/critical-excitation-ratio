module

public import Excitation.Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {off full mat : EndChain order}
  {ratio price rate cap length penalty duration mass : ℝ}

def Balanced (off full : EndChain order) (ratio price rate penalty length : ℝ) : Prop :=
  ∃ early late leftMass rightMass first last,
    Large off full ratio price rate penalty early leftMass first ∧
    Large off full ratio price rate penalty late rightMass last ∧ early + late = length ∧
      -1 ≤ leftMass + rightMass - ratio * length ∧
      price * (leftMass + rightMass - ratio * length) ≤ price + 1

theorem Large.weaken (large : Large off full ratio price rate penalty duration mass mat)
    {higher : ℝ} (le : penalty ≤ higher) : Large off full ratio price rate higher duration mass mat :=
  ⟨large.1, (exp_le_exp.mpr (by linarith)).trans large.2⟩

theorem large_parts (bound : Envelope off full ratio price rate cap)
    {early late leftMass rightMass : ℝ} {first last : EndChain order}
    (left : Walk off full early leftMass first) (right : Walk off full late rightMass last)
    (large : Large off full ratio price rate penalty (early + late) (leftMass + rightMass) (last * first)) :
    Large off full ratio price rate (penalty + cap) early leftMass first ∧
    Large off full ratio price rate (penalty + cap) late rightMass last := by
  have big := large.2.trans (norm_mul_le _ _)
  rw [charge_add] at big
  constructor
  · refine ⟨left, ?_⟩
    have compare := big.trans (mul_le_mul_of_nonneg_right (bound _ _ _ right) (norm_nonneg _))
    rw [← div_le_iff₀' (exp_pos _), ← exp_sub] at compare
    exact (exp_le_exp.mpr (by linarith)).trans compare
  · refine ⟨right, ?_⟩
    have compare := big.trans (mul_le_mul_of_nonneg_left (bound _ _ _ left) (norm_nonneg _))
    rw [← div_le_iff₀ (exp_pos _), ← exp_sub] at compare
    exact (exp_le_exp.mpr (by linarith)).trans compare

private theorem splice (bound : Envelope off full ratio price rate cap) (hp : 0 ≤ price)
    (count : ℕ) {early late leftMass restMass priorMass rightMass : ℝ}
    {first rest prior last : EndChain order}
    (front : Walk off full early leftMass first) (back : Walk off full late rightMass last)
    (after : Walk off full late restMass rest) (before : Walk off full early priorMass prior)
    (big : Large off full ratio price rate penalty (early + late) (leftMass + restMass) (rest * first))
    (small : Large off full ratio price rate penalty (early + late) (priorMass + rightMass) (last * prior))
    (total : early + late = length) (fits : early ≤ count)
    (low : priorMass + rightMass - ratio * length ≤ 1)
    (high : -1 ≤ leftMass + rightMass - ratio * length) :
    Balanced off full ratio price rate (penalty + cap) length := by
  induction count generalizing early late leftMass restMass priorMass rightMass first rest prior last with
  | zero =>
    have close : leftMass + rightMass - ratio * length ≤ 1 := by
      rw [Nat.cast_zero] at fits
      linarith [front.range.2, before.range.1]
    exact ⟨_, _, _, _, _, _, (large_parts bound front after big).1,
      (large_parts bound before back small).2, total, high, by
        linarith [mul_le_mul_of_nonneg_left close hp]⟩
  | succ count ih =>
    by_cases close : leftMass + rightMass - ratio * length ≤ 1
    · exact ⟨_, _, _, _, _, _, (large_parts bound front after big).1,
        (large_parts bound before back small).2, total, high, by
          linarith [mul_le_mul_of_nonneg_left close hp]⟩
    let cut := max 0 (early - 1)
    have hc : 0 ≤ cut := le_max_left _ _
    have he : cut ≤ early := max_le front.nonneg (by linarith)
    have step : early - cut ≤ 1 := by linarith [show early - 1 ≤ cut from le_max_right _ _]
    have left_over : cut ≤ count := by
      rw [Nat.cast_succ] at fits
      exact max_le (by positivity) (by linarith)
    obtain ⟨newMass, dropMass, newFirst, drop, firstPath, dropped, rfl, rfl⟩ := front.split cut hc he
    obtain ⟨oldMass, addMass, oldPrior, attachMap, priorPath, added, rfl, rfl⟩ := before.split cut hc he
    have changed : cut + (early - cut + late) = early + late := by ring
    refine ih firstPath (added.append back) (dropped.append after) priorPath ?_ ?_
      (changed.trans total) left_over (by linarith) ?_
    · rw [changed, ← add_assoc, mul_assoc rest]
      exact big
    · rw [changed, ← add_assoc, mul_assoc last]
      exact small
    · linarith [dropped.range.2, added.range.1]

theorem Optimal.balance (optimal : Optimal off full ratio price rate)
    (bound : Envelope off full ratio price rate cap)
    (allowed : ratio ∈ Icc (0 : ℝ) 1) (positive : 0 < length) :
    Balanced off full ratio price rate (cap + 1 + cap) length := by
  obtain ⟨measure, unit, upper, invariant⟩ := bound.invariant
  obtain ⟨mass, mat, big, high, alternative⟩ := optimal.opposed invariant unit upper allowed positive
  have hcap := bound.cap_nonneg
  rcases alternative with small_price | opposite
  · refine ⟨length, 0, mass, 0, mat, 1, big.weaken (by linarith), ⟨Walk.zero _ _, ?_⟩,
      by ring, by simpa using high, ?_⟩
    · simp only [charge, mul_zero, sub_zero, norm_one, exp_le_one_iff]
      linarith
    · linarith [optimal.1]
  obtain ⟨lastMass, last, small, low⟩ := opposite
  obtain ⟨count, fits⟩ := exists_nat_gt length
  exact splice bound optimal.1 count big.1 (Walk.zero _ _) (Walk.zero _ _) small.1
    (by simpa using big) (by simpa using small) (add_zero _) fits.le (by simpa using low)
    (by simpa using high)

end Excitation
