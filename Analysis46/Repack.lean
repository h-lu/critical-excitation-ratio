module

public import Analysis46.Unpack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped Classical
namespace Entries

variable {L : ℕ → Block} {b : Bool}

theorem paired_head (w : Block) {i : Fin (mult w)} (h : i.val = 0) :
    decide (i.rev ≠ i) = w.2 := by
  cases e : w.2
  · have x : mult w = 1 := by simp [mult,e]
    have a : i.rev = i := Fin.ext (by rw [Fin.val_rev,h,x])
    simp [a]
  have x : mult w = 2 := by simp [mult,e]
  have a : i.rev ≠ i := by
    intro eq
    have b := congrArg Fin.val eq
    rw [Fin.val_rev,h,x] at b
    contradiction
  simp [a]

theorem flag_iff {I : Type} {P : PoleList b I} (i : P.heads) :
    (P.block i).2 = true ↔ P.mate i ≠ i := by
  simp [PoleList.block]

theorem reconstruct (v : Valid b L) (i : (unpack v).heads) :
    L i.val.1 = (unpack v).block i := by
  obtain ⟨⟨j,k⟩,hi⟩ := i
  change k.val = 0 at hi
  apply Prod.ext
  · change (L j).1 = if k.val = 0 then (L j).1 else conj (L j).1
    rw [ite_eq_left hi]
  apply Bool.eq_iff_iff.mpr
  rw [← paired_head _ hi,decide_eq_true_eq,flag_iff]
  change k.rev ≠ k ↔ ((⟨j,k.rev⟩ : Occ L) ≠ ⟨j,k⟩)
  simp

def coding (v : Valid b L) : (unpack v).Coding L where
  code i := i.val.1.val
  injective := by
    rintro ⟨⟨i,k⟩,a⟩ ⟨⟨j,l⟩,h⟩ e
    change i.val = j.val at e
    have eq := Subtype.ext e
    subst j
    change k.val = 0 at a
    change l.val = 0 at h
    have eq := Fin.ext (a.trans h.symm)
    subst l
    rfl
  on := reconstruct v
  off := by
    intro j hj
    by_contra w
    let i : Support L := ⟨j,w⟩
    have h : 0 < mult (L i) := by have := alternatives (L i); omega
    exact hj ⟨⟨⟨i,⟨0,h⟩⟩,rfl⟩,rfl⟩

end Entries

end Pricing
