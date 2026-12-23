module

public import Analysis46.Repack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped Classical
namespace PoleList

variable {b : Bool} {I : Type} {L : ℕ → Block}

abbrev Places (P : PoleList b I) := Σ i : P.heads, Fin (mult (P.block i))

variable (P : PoleList b I)

def read (p : P.Places) : I := if p.2.val = 0 then p.1 else P.mate p.1

theorem mark (i : P.heads) : (P.block i).2 = true ↔ P.mate i ≠ i := by
  simp [block]

theorem two_places (i : P.heads) (k : Fin (mult (P.block i))) (h : k.val ≠ 0) :
    P.mate i ≠ i := by
  have := k.isLt
  apply (P.mark i).mp
  unfold mult at this
  split at this
  · assumption
  omega

theorem read_injective : Function.Injective P.read := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  change (if k.val = 0 then (i : I) else P.mate i) =
    (if l.val = 0 then (j : I) else P.mate j) at e
  have d : i = j := by
    split_ifs at e with h t t
    · exact Subtype.ext e
    · have m := P.separates j j.property (e ▸ i.property)
      exact Subtype.ext (e.trans m)
    · have m := P.separates i i.property (e.symm ▸ j.property)
      exact Subtype.ext (m.symm.trans e)
    exact Subtype.ext (P.inv.injective e)
  subst j
  suffices k.val = l.val from by rw [Fin.ext this]
  have n := k.isLt
  have q := l.isLt
  have := Entries.alternatives (P.block i)
  split_ifs at e with h t t
  · omega
  · exact ((P.two_places i l t) e.symm).elim
  · exact ((P.two_places i k h) e).elim
  omega

theorem read_surjective : Function.Surjective P.read := by
  intro i
  by_cases h : i ∈ P.heads
  · let j : P.heads := ⟨i,h⟩
    have p : 0 < mult (P.block j) := by have := Entries.alternatives (P.block j); omega
    exact ⟨⟨j,⟨0,p⟩⟩,rfl⟩
  let j : P.heads := ⟨P.mate i,(P.covers i).resolve_left h⟩
  have ne : P.mate j ≠ j := by
    intro e
    have a : i = (j:I) := (P.inv i).symm.trans e
    exact h (a.symm ▸ j.property)
  have p : 1 < mult (P.block j) := by simp [mult,(P.mark j).mpr ne]
  exact ⟨⟨j,⟨1,p⟩⟩,P.inv i⟩

theorem read_norm (p : P.Places) :
    ‖P.point (P.read p)‖ = ‖(P.block p.1).1‖ := by
  rw [read]
  split <;> simp [P.conjugate,block]

theorem count_read (r : ℝ) :
    {i | r ≤ ‖P.point i‖}.ncard =
      {p : P.Places | r ≤ ‖(P.block p.1).1‖}.ncard := by
  symm
  apply Set.ncard_congr (fun p _ => P.read p)
  · intro p hp
    exact (show r ≤ ‖(P.block p.1).1‖ from hp).trans_eq (P.read_norm p).symm
  · exact fun _ _ _ _ eq => P.read_injective eq
  intro i hi
  obtain ⟨p,rfl⟩ := P.read_surjective i
  exact ⟨p,(show r ≤ ‖P.point (P.read p)‖ from hi).trans_eq (P.read_norm p),rfl⟩

end PoleList

end Pricing
