module

public import Excitation.Bracket
public import Excitation.Literal

@[expose] public section
namespace Excitation

theorem bracket_correct {scale index : ℕ} (high : Huge scale)
    (valid : ValidPrice (horizon scale) scale index) {precision : ℚ}
    (fine : 90880 / (scale : ℝ) < (precision : ℝ)) :
    Encloses gamma lossLimit precision (bracket scale index) := by
  obtain ⟨pos, close, tail⟩ := loss_tail high
  have inside := valid.contains high pos close
  simp only [Encloses, bracket, valid.left high, valid.right high]
  refine ⟨valid.den_pos high, pos, ?_, ?_, inside, fun dim large =>
    valid.contains high pos (tail dim large)⟩
  · rw [← Rat.cast_le (K := ℝ), valid.left high, valid.right high]
    exact inside.1.trans inside.2
  · rw [← Rat.cast_lt (K := ℝ), Rat.cast_sub, valid.left high, valid.right high]
    exact (valid.width high).trans_lt fine

theorem assemble_correct {choose : ℕ → ℕ}
    (valid : ∀ arg, ValidPrice (horizon (scaleFor arg)) (scaleFor arg) (choose arg))
    (numerator denominator : ℕ) (hn : 0 < numerator) (hd : 0 < denominator) :
    Encloses gamma lossLimit (numerator / (denominator : ℚ))
      (assemble choose (numerator, denominator)) := by
  apply bracket_correct (scaleFor_high denominator) (valid denominator)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact scaleFor_small hn hd

theorem algorithm_correct (numerator denominator : ℕ) (hn : 0 < numerator)
    (hd : 0 < denominator) :
    Encloses gamma lossLimit (numerator / (denominator : ℚ)) (algorithm (numerator, denominator)) :=
  assemble_correct searchIndex_valid numerator denominator hn hd

theorem effective_certificate : Effective gamma lossLimit :=
  ⟨algorithm, computable_algorithm, algorithm_correct⟩

def rationalInterval (precision : ℚ) : ℚ × ℚ × ℕ :=
  let (left, right, divisor, first) := algorithm (precision.num.toNat, precision.den)
  ((left : ℚ) / divisor, (right : ℚ) / divisor, first)

theorem rationalInterval_correct (precision : ℚ) (hp : 0 < precision) :
    let (lower, upper, first) := rationalInterval precision
    0 < first ∧ lower ≤ upper ∧ upper - lower < precision ∧
      lossLimit ∈ Set.Icc (lower : ℝ) (upper : ℝ) ∧
      ∀ dim : ℕ, first ≤ dim →
        (dim : ℝ) * (1 - gamma dim) ∈ Set.Icc (lower : ℝ) (upper : ℝ) := by
  obtain ⟨num, den, eq⟩ := positive_representation precision hp
  have result := algorithm_correct _ _ num den
  rw [eq] at result
  unfold rationalInterval
  generalize algorithm (precision.num.toNat, precision.den) = code at *
  rcases code with ⟨left, right, divisor, first⟩
  exact result.2

end Excitation
