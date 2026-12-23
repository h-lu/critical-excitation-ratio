module

public import Excitation.Existence

@[expose] public section
namespace Excitation

def scaleFor (denominator : ℕ) := 10 ^ 30 * (denominator + 1)

def verifyCandidate (denominator code : ℕ) : Bool :=
  let scale := scaleFor denominator
  let pair := Nat.unpair code
  validate (horizon scale) scale pair.1 pair.2

theorem scaleFor_high (denominator : ℕ) : Huge (scaleFor denominator) := by
  unfold Huge scaleFor
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one]
  apply le_mul_of_one_le_right
  · positivity
  · simp

theorem scaleFor_pos (denominator : ℕ) : 0 < horizon (scaleFor denominator) :=
  (loss_tail (scaleFor_high denominator)).1

theorem prim_scaleFor : Primrec scaleFor :=
  Primrec.nat_mul.comp (Primrec.const (10 ^ 30))
    (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

theorem prim_horizon : Primrec horizon :=
  Primrec.nat_mul.comp (prim_pow.comp Primrec.id (Primrec.const 2000))
    (prim_pow.comp (Primrec.const 3) (prim_pow.comp Primrec.id (Primrec.const 700)))

theorem prim_verifyCandidate : Primrec₂ verifyCandidate := by
  open Primrec in
    exact Primrec₂.mk (prim_validate (prim_horizon.comp (prim_scaleFor.comp fst))
      (prim_scaleFor.comp fst) (fst.comp (unpair.comp snd)) (snd.comp (unpair.comp snd)))

theorem search_terminates (denominator : ℕ) :
    (Nat.rfind fun code => Part.some (verifyCandidate denominator code)).Dom := by
  obtain ⟨index, length, ok⟩ := validate_exists (scaleFor_high denominator) (scaleFor_pos denominator)
  refine Nat.rfind_dom.mpr ⟨Nat.pair index length, Part.mem_some_iff.mpr ?_, fun {_} _ => trivial⟩
  simpa only [verifyCandidate, Nat.unpair_pair] using ok.symm

def findCode (test : ℕ → ℕ → Bool)
    (terminates : ∀ arg, (Nat.rfind fun code => Part.some (test arg code)).Dom)
    (arg : ℕ) : ℕ :=
  (Nat.rfind fun code => Part.some (test arg code)).get (terminates arg)

def selectIndex (test : ℕ → ℕ → Bool)
    (terminates : ∀ arg, (Nat.rfind fun code => Part.some (test arg code)).Dom)
    (arg : ℕ) : ℕ := (Nat.unpair (findCode test terminates arg)).1

section General

variable {test : ℕ → ℕ → Bool}
    (terminates : ∀ arg, (Nat.rfind fun code => Part.some (test arg code)).Dom)

theorem computable_findCode (finite : Primrec₂ test) :
    Computable (findCode test terminates) := by
  have find := Partrec.rfind finite.to_comp.partrec₂
  exact find.of_eq fun arg => (Part.some_get (terminates arg)).symm

theorem computable_selectIndex (finite : Primrec₂ test) :
    Computable (selectIndex test terminates) :=
  Computable.fst.comp (Primrec.unpair.to_comp.comp (computable_findCode terminates finite))

theorem findCode_passes (arg : ℕ) : test arg (findCode test terminates arg) = true :=
  (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (terminates arg)))).symm

theorem selectIndex_sound {property : ℕ → ℕ → Prop}
    (sound : ∀ arg code, test arg code = true → property arg (Nat.unpair code).1)
    (arg : ℕ) : property arg (selectIndex test terminates arg) :=
  sound arg (findCode test terminates arg) (findCode_passes terminates arg)

end General

theorem verifyCandidate_sound (denominator code : ℕ) (ok : verifyCandidate denominator code = true) :
    ValidPrice (horizon (scaleFor denominator)) (scaleFor denominator) (Nat.unpair code).1 :=
  validate_sound (scaleFor_high denominator) (scaleFor_pos denominator)
    (length := (Nat.unpair code).2) ok

theorem computable_searchIndex : Computable (selectIndex verifyCandidate search_terminates) :=
  computable_selectIndex search_terminates prim_verifyCandidate

theorem searchIndex_valid (denominator : ℕ) :
    ValidPrice (horizon (scaleFor denominator)) (scaleFor denominator)
      (selectIndex verifyCandidate search_terminates denominator) :=
  selectIndex_sound search_terminates
    (property := fun arg => ValidPrice (horizon (scaleFor arg)) (scaleFor arg))
    verifyCandidate_sound denominator

end Excitation
