module

public import Analysis46.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {L : ℕ → Block} {r D a : ℝ} {b : Bool} {f : ℂ → ℂ} {p : ℕ}

theorem Valid.pole_card (v : Valid b L) (hr : 0 < r) :
    (poleIndices L r).Finite ∧ ((poleIndices L r).ncard : ℝ) = count L r := by
  let T := (cut L r).sigma (fun j => (Finset.univ : Finset (Fin (mult (L j)))))
  have e : poleIndices L r = ↑T := by
    ext ⟨j,i⟩
    simp [T,poleIndices, v.cut_mem hr]
  rw [e,Set.ncard_coe_finset,v.count_eq hr]
  exact ⟨T.finite_toSet,by simp [T,Finset.card_sigma]⟩

theorem Represents.cardinality (m : Represents f p a L) (t : TypeLimit f D) :
    (∀ r > 0, (poleIndices L r).Finite) ∧
    Tendsto (fun r => Real.pi*r/2*(poleIndices L r).ncard) (𝓝[>] 0) (𝓝 (D-a)) := by
  refine ⟨fun _ hr => (m.2.2.1.pole_card hr).1,(m.count t).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(m.2.2.1.pole_card hr).2]

end Pricing
