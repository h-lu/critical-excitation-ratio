module

public import Analysis46.LiteralProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped Classical

variable {b : Bool} {I : Type} {x : I → ℂ}

/-- An ungrouped list is closed under conjugation with multiplicities.
Each fiber is finite by nonvanishing and summability. -/
structure ClosedList (b : Bool) (x : I → ℂ) : Prop where
  nonzero : ∀ i, x i ≠ 0
  right : ∀ i, 0 ≤ (x i).re
  strict : b = true → ∀ i, 0 < (x i).re
  finiteMass : Summable (fun i => (x i).re + ‖x i‖^2)
  same : ∀ z, {i | x i = z}.ncard = {i | x i = conj z}.ncard

theorem ClosedList.fiber (h : ClosedList b x) (z : ℂ) : {i | x i = z}.Finite := by
  by_cases hz : z = 0
  · rw [hz]
    exact Set.finite_empty.subset fun _ hi => (h.nonzero _ hi).elim
  have ht := h.finiteMass.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (pow_pos (norm_pos_iff.mpr hz) 2))
  apply (mem_cofinite.mp ht).subset
  intro i hi
  change x i = z at hi
  change ¬ (x i).re + ‖x i‖^2 < ‖z‖^2
  rw [← hi]
  exact not_lt.mpr (le_add_of_nonneg_left (h.right _))

theorem ClosedList.permutation (h : ClosedList b x) :
    ∃ e : I ≃ I, ∀ i, x (e i) = conj (x i) := by
  let c : ℂ ≃ ℂ := ⟨conj,conj,starRingEnd_self_apply,starRingEnd_self_apply⟩
  let A (z : ℂ) := {i // x i = z}
  have q (z : ℂ) : Nonempty (A z ≃ A (c z)) := by
    let inst (u : ℂ) : Finite (A u) := (h.fiber u).to_subtype
    apply Finite.card_eq.mp
    change Nat.card (↥{i | x i = z}) = Nat.card (↥{i | x i = conj z})
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact h.same z
  let v := Equiv.sigmaFiberEquiv x
  let e := Equiv.sigmaCongr (β₁ := A) (β₂ := A) c (fun z => (q z).some)
  exact ⟨v.symm.trans (e.trans v),fun i => ((q (x i)).some ⟨i,rfl⟩).property⟩

theorem ClosedList.pairing (h : ClosedList b x) :
    ∃ m : I → I, Function.Involutive m ∧ ∀ i, x (m i) = conj (x i) := by
  obtain ⟨e,t⟩ := h.permutation
  have s (i : I) : x (e.symm i) = conj (x i) := by
    simpa using (congrArg conj (t (e.symm i))).symm
  let m (i : I) := if 0 < (x i).im then e i else if (x i).im < 0 then e.symm i else i
  refine ⟨m,fun i => ?_,fun i => ?_⟩
  · rcases lt_trichotomy 0 (x i).im with p|z|n
    · have lt : -(x i).im < 0 := neg_neg_of_pos p
      simp [m,p,t,lt,not_lt.mpr lt.le]
    · simp [m,z.symm]
    have lt := neg_pos.mpr n
    simp [m,n,not_lt.mpr n.le,s,lt]
  unfold m
  split
  · exact t _
  split
  · exact s _
  exact (Complex.conj_eq_iff_im.mpr (by linarith)).symm

theorem closed_list_iff [Countable I] :
    ClosedList b x ↔ ∃ P : PoleList b I, P.point = x := by
  constructor
  · intro h
    obtain ⟨m,v,e⟩ := h.pairing
    obtain ⟨T,u,n⟩ := transversal v
    exact ⟨⟨x,h.nonzero,h.right,h.strict,h.finiteMass,m,v,e,T,u,n⟩,rfl⟩
  rintro ⟨P,rfl⟩
  refine ⟨P.nonzero,P.right,P.strict,P.finiteMass,fun z => ?_⟩
  apply Set.ncard_congr (fun i _ => P.mate i)
  · intro i hi
    exact (P.conjugate i).trans (congrArg conj hi)
  · exact fun _ _ _ _ e => P.inv.injective e
  intro j hj
  exact ⟨P.mate j,(P.conjugate j).trans ((congrArg conj hj).trans (starRingEnd_self_apply _)),P.inv _⟩

end Pricing
