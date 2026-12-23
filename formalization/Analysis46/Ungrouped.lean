module

public import Analysis46.LiteralTrials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped Classical

/-- Ordinary countable list, one index per occurrence. Conjugation acts as
an involution on the indices. A transversal chooses one factor per real
singleton or conjugate pair, in accordance with the convention of Section 4. -/
structure PoleList (b : Bool) (I : Type) where
  point : I → ℂ
  nonzero : ∀ i, point i ≠ 0
  right : ∀ i, 0 ≤ (point i).re
  strict : b = true → ∀ i, 0 < (point i).re
  finiteMass : Summable (fun i => (point i).re + ‖point i‖^2)
  mate : I → I
  inv : Function.Involutive mate
  conjugate : ∀ i, point (mate i) = conj (point i)
  heads : Set I
  covers : ∀ i, i ∈ heads ∨ mate i ∈ heads
  separates : ∀ i ∈ heads, mate i ∈ heads → mate i = i

variable {b : Bool} {I : Type} {L : ℕ → Block}

/-- Choosing a transversal is always possible, including for an empty or finite list. -/
theorem transversal [Countable I] {m : I → I} (h : Function.Involutive m) :
    ∃ T : Set I, (∀ i, i ∈ T ∨ m i ∈ T) ∧ ∀ i ∈ T, m i ∈ T → m i = i := by
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat I
  refine ⟨{i | e i ≤ e (m i)},fun i => ?_,fun i hi hj => ?_⟩
  · simp only [mem_ofPred_eq,h i]
    exact le_total ..
  change e (m i) ≤ e (m (m i)) at hj
  rw [h i] at hj
  exact inj (le_antisymm hj hi)

namespace PoleList

variable (P : PoleList b I)

def block (i : P.heads) : Block := (P.point i, decide (P.mate i ≠ i))

def term (i : P.heads) (z : ℂ) : ℂ :=
  (1 + P.point i * z) * if P.mate i = i then 1 else 1 + P.point (P.mate i) * z

theorem block_term (i : P.heads) (z : ℂ) : factor (P.block i) z = P.term i z := by
  simp [factor,block,term,P.conjugate]

theorem exact (i : P.heads) : Exact (P.block i) := by
  intro e
  have eq : P.mate i = i := by simpa [block] using e
  exact Complex.conj_eq_iff_im.mp ((P.conjugate i).symm.trans (congrArg P.point eq))

def entireProduct (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (a*z) * ∏' i : P.heads, P.term i z

def normalizedProduct (p : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  z^p * Complex.exp (a*(z-1)) * ∏' i : P.heads, P.term i z / P.term i 1

/-- A bijection between the non-padding blocks and the chosen groups. -/
structure Coding (L : ℕ → Block) where
  code : P.heads → ℕ
  injective : Function.Injective code
  on : ∀ i, L (code i) = P.block i
  off : ∀ j, j ∉ Set.range code → (L j).1 = 0

theorem enumerate [Countable I] : ∃ L, Nonempty (P.Coding L) := by
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat P.heads
  let z : ℕ → Block := fun _ => (0,false)
  refine ⟨Function.extend e P.block z,⟨e,inj,inj.extend_apply _ _,fun j hj => ?_⟩⟩
  rw [Function.extend_apply' _ _ j hj]

variable {P}

theorem Coding.valid (v : P.Coding L) : Valid b L := by
  constructor
  · intro j
    by_cases h : j ∈ Set.range v.code
    · obtain ⟨i,rfl⟩ := h
      rw [v.on]
      exact ⟨⟨P.right i,fun t _ => P.strict t i⟩,P.exact i⟩
    simp [v.off j h]
  apply (v.injective.summable_iff ?_).mp
  · have sub := P.finiteMass.comp_injective (Subtype.val_injective (p := (· ∈ P.heads)))
    simpa only [Function.comp_def,v.on,block] using sub
  intro j hj
  simp [v.off j hj]

theorem Coding.tprod (v : P.Coding L) (g : Block → ℂ) (one : ∀ w : Block, w.1 = 0 → g w = 1) :
    ∏' i, g (P.block i) = ∏' j, g (L j) := by
  have e : Function.mulSupport (fun j => g (L j)) ⊆ Set.range v.code := by
    intro j h
    by_contra ne
    exact h (one (L j) (v.off j ne))
  simpa only [v.on] using v.injective.tprod_eq e

end PoleList

end Pricing
