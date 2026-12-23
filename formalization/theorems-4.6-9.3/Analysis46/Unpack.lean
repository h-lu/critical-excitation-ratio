module

public import Analysis46.ListProduct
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

abbrev Support (L : ℕ → Block) := {j : ℕ // (L j).1 ≠ 0}
abbrev Occ (L : ℕ → Block) := Σ j : Support L, Fin (mult (L j))

variable {L : ℕ → Block} {b : Bool}

def value (i : Occ L) := if i.2.val = 0 then (L i.1).1 else conj (L i.1).1
def partner (i : Occ L) : Occ L := ⟨i.1,i.2.rev⟩

theorem alternatives (w : Block) : mult w = 1 ∨ mult w = 2 := by
  unfold mult
  split <;> simp

theorem invol : Function.Involutive (partner (L := L)) := by
  rintro ⟨j,i⟩
  simp [partner]

theorem conj_value (v : Valid b L) (i : Occ L) :
    value (partner i) = conj (value i) := by
  change (if i.2.rev.val = 0 then (L i.1).1 else conj (L i.1).1) = _
  rw [Fin.val_rev,value]
  by_cases one : (L i.1).2 = false
  · have x := Complex.conj_eq_iff_im.mpr (v.exact _ one)
    simp [x]
  have d : mult (L i.1) = 2 := by simp [mult, Bool.eq_true_of_not_eq_false one]
  split_ifs <;> first | rfl | exact (starRingEnd_self_apply _).symm | omega

theorem cover (i : Occ L) : i.2.val = 0 ∨ (partner i).2.val = 0 := by
  have := i.2.isLt
  have := alternatives (L i.1)
  simp only [partner,Fin.val_rev]
  omega

theorem separated (i : Occ L) (h : i.2.val = 0) (k : (partner i).2.val = 0) :
    partner i = i := by
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (k.trans h.symm)))

theorem re_value (i : Occ L) : (value i).re = (L i.1).1.re := by
  unfold value
  split <;> simp

theorem norm_value (i : Occ L) : ‖value i‖ = ‖(L i.1).1‖ := by
  unfold value
  split <;> simp

theorem sum_weight (v : Valid b L) :
    Summable (fun i : Occ L => (value i).re + ‖value i‖^2) := by
  simp only [re_value,norm_value]
  refine (summable_sigma_of_nonneg (f := fun i : Occ L =>
    (L i.1).1.re + ‖(L i.1).1‖^2) (fun i => add_nonneg (v.re i.1) (sq_nonneg _))).mpr
    ⟨?_,?_⟩
  · intro j
    exact (hasSum_fintype _).summable
  have sm := v.2.comp_injective (Subtype.val_injective (p := fun j => (L j).1 ≠ 0))
  apply (sm.mul_left 2).of_nonneg_of_le
  · intro j
    exact tsum_nonneg (fun _ => add_nonneg (v.re j) (sq_nonneg _))
  intro j
  change (∑' _ : Fin (mult (L j)), ((L j).1.re + ‖(L j).1‖^2)) ≤ _
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mult_le _) (add_nonneg (v.re j) (sq_nonneg _))

def unpack (v : Valid b L) : PoleList b (Occ L) where
  point := value
  nonzero i := norm_pos_iff.mp ((norm_value i).symm ▸ norm_pos_iff.mpr i.1.property)
  right i := (re_value i).symm ▸ v.re i.1
  strict e i := (re_value i).symm ▸ (v.1 i.1).1.2 e i.1.property
  finiteMass := sum_weight v
  mate := partner
  inv := invol
  conjugate := conj_value v
  heads := {i | i.2.val = 0}
  covers := cover
  separates := separated

end Entries

end Pricing
