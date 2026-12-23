module

public import Analysis46.Occurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

namespace PoleList

variable {b : Bool} {I : Type} {L : ℕ → Block} {P : PoleList b I} {r : ℝ}

theorem finite_above (P : PoleList b I) (hr : 0 < r) :
    {i | r ≤ ‖P.point i‖}.Finite := by
  have ht := P.finiteMass.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos hr 2))
  apply (mem_cofinite.mp ht).subset
  intro i hi
  exact not_lt.mpr ((pow_le_pow_left₀ hr.le hi 2).trans (le_add_of_nonneg_left (P.right i)))

namespace Coding

variable (v : P.Coding L)

def index (p : P.Places) : Σ j, Fin (mult (L j)) :=
  ⟨v.code p.1,⟨p.2.val,by rw [v.on]; exact p.2.isLt⟩⟩

theorem index_inj : Function.Injective v.index := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have h' : i = j := v.injective (congrArg Sigma.fst h : v.code i = v.code j)
  subst j
  have eq := congrArg (fun t => t.2.val) h
  have b : k = l := Fin.ext eq
  subst l
  rfl

include v in
theorem count_eq (hr : 0 < r) :
    {i | r ≤ ‖P.point i‖}.ncard = (poleIndices L r).ncard := by
  rw [P.count_read]
  apply Set.ncard_congr (fun p _ => v.index p)
  · intro p hp
    change r ≤ ‖(L (v.code p.1)).1‖
    rw [v.on]
    exact hp
  · exact fun _ _ _ _ h => v.index_inj h
  rintro ⟨j,k⟩ hj
  change r ≤ ‖(L j).1‖ at hj
  have mem : j ∈ Set.range v.code := by
    by_contra ne
    exact (norm_pos_iff.mp (hr.trans_le hj)) (v.off _ ne)
  obtain ⟨i,rfl⟩ := mem
  have hk : k.val < mult (P.block i) := by rw [← v.on]; exact k.isLt
  rw [v.on] at hj
  exact ⟨⟨i,⟨k.val,hk⟩⟩,hj,rfl⟩

end Coding
end PoleList

end Pricing
