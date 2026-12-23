module

public import Excitation.Deciders
import Mathlib.Tactic.Linarith

@[expose] public section
open Set Filter
namespace Excitation

def blockFound (dim : ℕ) (root ceiling : FractionCode) (length : ℕ) : Bool :=
  (grid dim length).any fun row => checkBlock dim root ceiling row length

def allExcluded (dim : ℕ) (root ceiling : FractionCode) (length : ℕ) : Bool :=
  (grid dim length).all fun row => checkReject dim root ceiling row length

variable {Input : Type} [Primcodable Input] {size depth : Input → ℕ}
    {start stop : Input → FractionCode}

theorem prim_blockFound (hd : Primrec size) (ht : Primrec start) (hb : Primrec stop)
    (hl : Primrec depth) :
    Primrec (fun arg => blockFound (size arg) (start arg) (stop arg) (depth arg)) :=
  Primrec.list_any (prim_grid.comp hd hl)
    (Primrec₂.mk (prim_checkBlock (hd.comp Primrec.fst) (ht.comp Primrec.fst)
      (hb.comp Primrec.fst) Primrec.snd (hl.comp Primrec.fst)))

theorem prim_allExcluded (hd : Primrec size) (ht : Primrec start) (hb : Primrec stop)
    (hl : Primrec depth) :
    Primrec (fun arg => allExcluded (size arg) (start arg) (stop arg) (depth arg)) :=
  Primrec.list_all (prim_grid.comp hd hl)
    (Primrec₂.mk (prim_checkReject (hd.comp Primrec.fst) (ht.comp Primrec.fst)
      (hb.comp Primrec.fst) Primrec.snd (hl.comp Primrec.fst)))

variable {order length : ℕ} {root ceiling : FractionCode}

theorem blockFound_sound (hc : 1 ≤ ceiling.value)
    (verified : blockFound (order + 1) root ceiling length = true) :
    Ticket order root.value ceiling.value := by
  obtain ⟨row, _, good⟩ := List.any_eq_true.mp verified
  exact ((checkBlock_iff _ _ _ _ _).mp good).ticket hc

theorem allExcluded_sound (hr : root.value ∈ Ioc (1 : ℝ) 2)
    (hc : ceiling.value ∈ Icc (1 : ℝ) 2)
    (verified : allExcluded (order + 1) root ceiling length = true) :
    ¬ Ticket order root.value ceiling.value := by
  rintro ⟨gain, measure, good⟩
  obtain ⟨row, member, close⟩ := grid_round length (good.inBox hr hc)
  have rejected := (checkReject_iff _ _ _ _ _).mp (List.all_eq_true.mp verified row member)
  exact good.not_rejected hr hc (grid_inside member) close rejected

theorem allExcluded_eventually (hr : 1 < root.value) (hc : 1 ≤ ceiling.value)
    (no : ¬ Ticket order root.value ceiling.value) :
    ∀ᶠ length in atTop, allExcluded (order + 1) root ceiling length = true := by
  filter_upwards [exclusion_eventually hr hc no] with length rejected
  apply List.all_eq_true.mpr
  intro row member
  exact (checkReject_iff _ _ _ _ _).mpr (rejected _ (grid_inside member))

theorem blockFound_eventually (hr : root.value ∈ Ioc (1 : ℝ) 2)
    (hc : ceiling.value ∈ Icc (1 : ℝ) 2) {larger : ℝ} (gap : root.value < larger)
    (ticket : Ticket order larger ceiling.value) :
    ∀ᶠ length in atTop, blockFound (order + 1) root ceiling length = true := by
  let factor := root.value / larger
  have pos : 0 < root.value := zero_lt_one.trans hr.1
  have big := pos.trans gap
  have hf : factor ∈ Ioo (0 : ℝ) 1 := ⟨div_pos pos big, (div_lt_one big).mpr gap⟩
  obtain ⟨old, prior, good⟩ := ticket
  obtain ⟨gain, measure, strict, _⟩ := good.shrink hf.1
  rw [show factor * larger = root.value from div_mul_cancel₀ _ big.ne'] at strict
  have nonneg := zero_le_one.trans hc.1
  have accepts : Accepts root.value ceiling.value gain measure := by
    intro point
    exact ⟨(strict point).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left nonneg hf.2.le) (measure.nonneg _)),
      (strict point).2.trans (mul_le_of_le_one_left (measure.nonneg _) hf.2.le)⟩
  filter_upwards [strict.decay hf nonneg, eventually_ge_atTop (2 * (order + 1))]
    with length small large
  have bounded := accepts.inBox hr hc
  obtain ⟨row, member, close⟩ := grid_round length bounded
  exact List.any_eq_true.mpr ⟨row, member, (checkBlock_iff _ _ _ _ _).mpr
    (nearby_block close bounded (grid_inside member) hr hc.1 large small)⟩

end Excitation
