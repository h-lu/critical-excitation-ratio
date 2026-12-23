module

public import Excitation.Search
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

def leftEdge (scale index : ℕ) : ℝ :=
  scale / ((index : ℝ) + 200) - 7040 / (scale : ℝ)

def rightEdge (scale index : ℕ) : ℝ :=
  scale / ((index : ℝ) - 100) + 7040 / (scale : ℝ)

variable {dim scale index numerator denominator : ℕ}

theorem ValidPrice.margin (valid : ValidPrice dim scale index) (high : Huge scale) :
    (scale : ℝ) / 16 ≤ (index : ℝ) - 100 := by
  have : (scale : ℝ) ≤ 10 * index := by exact_mod_cast valid.1
  unfold Huge at high
  linarith

theorem ValidPrice.large (valid : ValidPrice dim scale index) (high : Huge scale) :
    0 < (index : ℝ) - 100 := lt_of_lt_of_le (by have := high.pos; positivity) (valid.margin high)

theorem ValidPrice.values (valid : ValidPrice dim scale index) (high : Huge scale)
    (pos : 0 < dim) :
    (scale : ℝ) / ((index : ℝ) + 200) ≤ lossValue dim ∧
    lossValue dim ≤ (scale : ℝ) / ((index : ℝ) - 100) := by
  have hs := high.pos
  have hi := valid.large high
  have hv := lossValue_pos pos
  have above := valid.2.2.2
  have below := valid.2.2.1
  unfold unitPrice at above below
  rw [inv_le_comm₀ hv (by positivity), inv_div] at above
  rw [lt_inv_comm₀ (by positivity) hv, inv_div] at below
  exact ⟨above, below.le⟩

theorem ValidPrice.contains (valid : ValidPrice dim scale index) (high : Huge scale)
    (pos : 0 < dim) {point : ℝ} (close : dist point (lossValue dim) ≤ 7040 / scale) :
    point ∈ Icc (leftEdge scale index) (rightEdge scale index) := by
  obtain ⟨first, last⟩ := valid.values high pos
  rw [Real.dist_eq, abs_le] at close
  constructor
  · unfold leftEdge
    linarith [close.1]
  · unfold rightEdge
    linarith [close.2]

theorem ValidPrice.width (valid : ValidPrice dim scale index) (high : Huge scale) :
    rightEdge scale index - leftEdge scale index ≤ 90880 / (scale : ℝ) := by
  have hs := high.pos
  have left := valid.large high
  have right : 0 < (index : ℝ) + 200 := by positivity
  have margin := valid.margin high
  have bound := mul_le_mul margin (show (scale : ℝ) / 16 ≤ (index : ℝ) + 200 by linarith)
    (by positivity) left.le
  have frac : (scale : ℝ) / ((index : ℝ) - 100) - scale / ((index : ℝ) + 200) ≤
      76800 / (scale : ℝ) := by
    rw [div_sub_div _ _ left.ne' right.ne', div_le_div_iff₀ (mul_pos left right) hs]
    linarith
  unfold rightEdge leftEdge
  rw [show (90880 : ℝ) / scale = 76800 / scale + 7040 / scale + 7040 / scale by
    rw [← add_div, ← add_div]
    norm_num]
  linarith

theorem scaleFor_small (hn : 0 < numerator) (hd : 0 < denominator) :
    90880 / (scaleFor denominator : ℝ) < numerator / (denominator : ℝ) := by
  have scale := (scaleFor_high denominator).pos
  rw [div_lt_div_iff₀ scale (by positivity)]
  have bound := le_mul_of_one_le_left scale.le (show (1 : ℝ) ≤ numerator by exact_mod_cast hn)
  refine lt_of_lt_of_le ?_ bound
  unfold scaleFor
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) denominator]

end Excitation
