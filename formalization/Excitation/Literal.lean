module

public import Excitation.FullModel

@[expose] public section
noncomputable section
open Set
namespace Excitation

theorem rateSup_finite_iff {dim : ℕ} {plant : Plant dim} {input : State dim}
    {window ratio : ℝ} (hw : 0 < window) (hr : 0 ≤ ratio) :
    (∃ value : ℝ, rateSup plant input window ratio = value) ↔
      ∃ bound : ℝ, ∀ rate, Attainable plant input window ratio rate → rate ≤ bound := by
  rw [finite_ceiling_iff, ← rateSup_eq_top_iff]
  constructor
  · rintro ⟨value, eq⟩
    rw [eq]
    exact (EReal.coe_lt_top value).ne
  · intro finite
    have lower : (↑(-‖plant‖) : EReal) ≤ rateSup plant input window ratio :=
      le_sSup ⟨_, rate_nonempty plant input hw hr, rfl⟩
    exact ⟨_, (EReal.coe_toReal finite ((EReal.bot_lt_coe _).trans_le lower).ne').symm⟩

def SupCritical (sequence : ℕ → ℝ) : Prop :=
  sequence 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      sequence dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < sequence dim) ∧
      ∀ (plant : Plant dim) (input : State dim), Controllable plant input →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            rateSup plant input window ratio = ⊤ ↔ sequence dim < ratio) ∧
          ∃ value : ℝ, rateSup plant input window (sequence dim) = value

theorem critical_iff_sup (sequence : ℕ → ℝ) : Critical sequence ↔ SupCritical sequence := by
  constructor
  · rintro ⟨one, all⟩
    refine ⟨one, fun dim pos => ?_⟩
    obtain ⟨range, positive, statements⟩ := all dim pos
    refine ⟨range, positive, fun plant input control window hw => ?_⟩
    obtain ⟨law, bounded⟩ := statements plant input control window hw
    exact ⟨fun ratio hr => rateSup_eq_top_iff.trans (law ratio hr),
      (rateSup_finite_iff hw range.1).mpr bounded⟩
  · rintro ⟨one, all⟩
    refine ⟨one, fun dim pos => ?_⟩
    obtain ⟨range, positive, statements⟩ := all dim pos
    refine ⟨range, positive, fun plant input control window hw => ?_⟩
    obtain ⟨law, bounded⟩ := statements plant input control window hw
    exact ⟨fun ratio hr => rateSup_eq_top_iff.symm.trans (law ratio hr),
      (rateSup_finite_iff hw range.1).mp bounded⟩

theorem positive_representation (precision : ℚ) (hp : 0 < precision) :
    0 < precision.num.toNat ∧ 0 < precision.den ∧
      (precision.num.toNat : ℚ) / precision.den = precision := by
  have pos := Rat.num_pos.mpr hp
  refine ⟨by omega, precision.den_pos, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg pos.le, Rat.num_div_den]

theorem Effective.rational {sequence : ℕ → ℝ} {limit : ℝ} (effective : Effective sequence limit) :
    ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
      ∀ precision : ℚ, 0 < precision →
        Encloses sequence limit precision (algorithm (precision.num.toNat, precision.den)) := by
  obtain ⟨algorithm, computable, spec⟩ := effective
  refine ⟨algorithm, computable, fun precision hp => ?_⟩
  obtain ⟨num, den, eq⟩ := positive_representation precision hp
  have enclosure := spec _ _ num den
  rwa [eq] at enclosure

def LiteralResult : Prop :=
  ∃ (sequence : ℕ → ℝ) (limit : ℝ), SupCritical sequence ∧ 1 < limit ∧
    Filter.Tendsto (fun dim : ℕ => (dim : ℝ) * (1 - sequence dim))
      Filter.atTop (nhds limit) ∧
    ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
      ∀ precision : ℚ, 0 < precision →
        Encloses sequence limit precision (algorithm (precision.num.toNat, precision.den))

theorem MainResult.literal (result : MainResult) : LiteralResult := by
  obtain ⟨sequence, limit, critical, lower, converges, effective⟩ := result
  exact ⟨sequence, limit, (critical_iff_sup sequence).mp critical, lower, converges, effective.rational⟩

theorem Encloses.weaken {sequence : ℕ → ℝ} {limit : ℝ} {small large : ℚ}
    {output : BracketCode} (enclosure : Encloses sequence limit small output)
    (le : small ≤ large) : Encloses sequence limit large output := by
  rcases output with ⟨left, right, denom, first⟩
  obtain ⟨pos, ipos, ordered, tight, inside, tail⟩ := enclosure
  exact ⟨pos, ipos, ordered, tight.trans_le le, inside, tail⟩

theorem unit_representation {denominator : ℕ} (hd : 0 < denominator) :
    (1 / (denominator : ℚ)).num.toNat = 1 ∧ (1 / (denominator : ℚ)).den = denominator := by
  have pos : 0 < (denominator : ℤ) := by exact_mod_cast hd
  have coprime : Nat.Coprime (1 : ℤ).natAbs (denominator : ℤ).natAbs := by simp
  have left := Rat.num_div_eq_of_coprime pos coprime
  have right := Rat.den_div_eq_of_coprime pos coprime
  simp only [Int.cast_one, Int.cast_natCast] at left right
  rw [left]
  exact ⟨rfl, by exact_mod_cast right⟩

/-- Every positive rational input can be handled in its canonical representation.
Conversely a request a/b with positive integers can be served by the more stringent
request 1/b. This preprocessor is primitive recursive. -/
theorem effective_iff_rational (sequence : ℕ → ℝ) (limit : ℝ) :
    Effective sequence limit ↔
      ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
        ∀ precision : ℚ, 0 < precision →
          Encloses sequence limit precision (algorithm (precision.num.toNat, precision.den)) := by
  refine ⟨Effective.rational, ?_⟩
  rintro ⟨algorithm, computes, spec⟩
  refine ⟨fun input => algorithm (1, input.2),
    computes.comp ((Computable.const 1).pair Computable.snd), ?_⟩
  intro numerator denominator hn hd
  have result := spec (1 / (denominator : ℚ)) (by positivity)
  rw [(unit_representation hd).1, (unit_representation hd).2] at result
  exact result.weaken (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity))

theorem main_iff_literal : MainResult ↔ LiteralResult := by
  unfold MainResult LiteralResult
  simp only [critical_iff_sup, effective_iff_rational]

end Excitation
