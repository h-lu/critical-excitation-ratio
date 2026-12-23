module

public import Excitation.Endpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open Set
namespace Excitation

def lowerNum (scale index : ℕ) : ℕ :=
  (scale * scale - 7040 * (index + 200)) * (index - 100)

def upperNum (scale index : ℕ) : ℕ :=
  (scale * scale + 7040 * (index - 100)) * (index + 200)

def commonDen (scale index : ℕ) : ℕ :=
  scale * (index + 200) * (index - 100)

def bracket (scale index : ℕ) : BracketCode :=
  (lowerNum scale index, upperNum scale index, commonDen scale index, horizon scale)

def assemble (choose : ℕ → ℕ) (input : ℕ × ℕ) : BracketCode :=
  bracket (scaleFor input.2) (choose input.2)

def algorithm : ℕ × ℕ → BracketCode :=
  assemble (selectIndex verifyCandidate search_terminates)

theorem prim_lowerNum : Primrec₂ lowerNum := by
  open Primrec in
    exact Primrec₂.mk (nat_mul.comp (nat_sub.comp (nat_mul.comp fst fst)
      (nat_mul.comp (const 7040) (nat_add.comp snd (const 200)))) (nat_sub.comp snd (const 100)))

theorem prim_upperNum : Primrec₂ upperNum := by
  open Primrec in
    exact Primrec₂.mk (nat_mul.comp (nat_add.comp (nat_mul.comp fst fst)
      (nat_mul.comp (const 7040) (nat_sub.comp snd (const 100)))) (nat_add.comp snd (const 200)))

theorem prim_commonDen : Primrec₂ commonDen := by
  open Primrec in
    exact Primrec₂.mk (nat_mul.comp (nat_mul.comp fst (nat_add.comp snd (const 200)))
      (nat_sub.comp snd (const 100)))

theorem prim_bracket : Primrec₂ bracket := by
  open Primrec in
    exact Primrec₂.mk ((prim_lowerNum.comp fst snd).pair ((prim_upperNum.comp fst snd).pair
      ((prim_commonDen.comp fst snd).pair (prim_horizon.comp fst))))

theorem computable_assemble {choose : ℕ → ℕ} (comp : Computable choose) :
    Computable (assemble choose) :=
  prim_bracket.to_comp.comp (prim_scaleFor.to_comp.comp Computable.snd)
    (comp.comp Computable.snd)

theorem computable_algorithm : Computable algorithm :=
  computable_assemble computable_searchIndex

variable {dim scale index : ℕ}

theorem ValidPrice.over (valid : ValidPrice dim scale index) (high : Huge scale) :
    100 < index := by exact_mod_cast sub_pos.mp (valid.large high)

theorem ValidPrice.den_pos (valid : ValidPrice dim scale index) (high : Huge scale) :
    0 < commonDen scale index := by
  have large := Nat.sub_pos_of_lt (valid.over high)
  have pos := high.nat_pos
  unfold commonDen
  positivity

theorem ValidPrice.offset (valid : ValidPrice dim scale index) (high : Huge scale) :
    7040 * (index + 200) ≤ scale * scale := by
  have le : (index : ℝ) ≤ scale := by exact_mod_cast valid.2.1
  have pos := high.pos
  unfold Huge at high
  have bound := mul_le_mul_of_nonneg_right (show (14080 : ℝ) ≤ scale by linarith) pos.le
  have claim : 7040 * ((index : ℝ) + 200) ≤ scale * (scale : ℝ) := by linarith
  exact_mod_cast claim

theorem ValidPrice.left (valid : ValidPrice dim scale index) (high : Huge scale) :
    ((lowerNum scale index / (commonDen scale index : ℚ) : ℚ) : ℝ) = leftEdge scale index := by
  have hs := high.pos
  have hi := valid.large high
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, lowerNum, commonDen, leftEdge]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (valid.offset high),
    Nat.cast_sub (valid.over high).le, Nat.cast_ofNat]
  field_simp

theorem ValidPrice.right (valid : ValidPrice dim scale index) (high : Huge scale) :
    ((upperNum scale index / (commonDen scale index : ℚ) : ℚ) : ℝ) = rightEdge scale index := by
  have hs := high.pos
  have hi := valid.large high
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, upperNum, commonDen, rightEdge]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (valid.over high).le, Nat.cast_ofNat]
  field_simp

end Excitation
