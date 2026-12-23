module

public import Excitation.Checks

@[expose] public section
namespace Excitation
open Primrec FractionCode

variable {Input Item : Type} [Primcodable Input] [Primcodable Item]

theorem prim_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem prim_ratio {plus minus divisor : Input → ℕ} (hp : Primrec plus)
    (hm : Primrec minus) (hd : Primrec divisor) :
    Primrec (fun arg => ratio (plus arg) (minus arg) (divisor arg)) :=
  hp.pair (hm.pair (nat_sub.comp hd (const 1)))

theorem prim_whole : Primrec whole := Primrec.id.pair (const (0, 0))

theorem prim_denom : Primrec FractionCode.denom := nat_add.comp (snd.comp snd) (const 1)

theorem prim_neg : Primrec neg := (fst.comp snd).pair (fst.pair (snd.comp snd))

theorem prim_add : Primrec₂ add := by
  apply Primrec₂.mk
  exact prim_ratio
    (nat_add.comp (nat_mul.comp (fst.comp fst) (prim_denom.comp snd))
      (nat_mul.comp (fst.comp snd) (prim_denom.comp fst)))
    (nat_add.comp (nat_mul.comp (fst.comp (snd.comp fst)) (prim_denom.comp snd))
      (nat_mul.comp (fst.comp (snd.comp snd)) (prim_denom.comp fst)))
    (nat_mul.comp (prim_denom.comp fst) (prim_denom.comp snd))

theorem prim_mul : Primrec₂ mul := by
  apply Primrec₂.mk
  exact prim_ratio
    (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))))
    (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp snd)))
    (nat_mul.comp (prim_denom.comp fst) (prim_denom.comp snd))

theorem prim_power : Primrec₂ power := by
  apply Primrec₂.mk
  exact list_foldr (h := fun (arg : FractionCode × ℕ) (data : ℕ × FractionCode) => arg.1.mul data.2)
    (list_range.comp snd) (const (whole 1))
    (Primrec₂.mk (prim_mul.comp (fst.comp fst) (snd.comp snd)))

theorem prim_absolute : Primrec absolute :=
  Primrec.ite (nat_lt.comp fst (fst.comp snd)) prim_neg Primrec.id

theorem prim_lt : Primrec₂ FractionCode.lt := by
  apply Primrec₂.mk
  exact nat_lt.decide.comp
    (nat_add.comp (nat_mul.comp (fst.comp fst) (prim_denom.comp snd))
      (nat_mul.comp (fst.comp (snd.comp snd)) (prim_denom.comp fst)))
    (nat_add.comp (nat_mul.comp (fst.comp snd) (prim_denom.comp fst))
      (nat_mul.comp (fst.comp (snd.comp fst)) (prim_denom.comp snd)))

theorem prim_tuples : Primrec₂ (@tuples Item) := by
  apply Primrec₂.mk
  refine list_foldr (h := fun (arg : List Item × ℕ) (data : ℕ × List (List Item)) =>
    arg.1.flatMap fun symbol => data.2.map (symbol :: ·)) (list_range.comp snd) (const [[]]) ?_
  apply Primrec₂.mk
  refine list_flatMap (fst.comp fst) ?_
  apply Primrec₂.mk
  refine list_map (snd.comp (snd.comp fst)) ?_
  exact Primrec₂.mk (list_cons.comp (snd.comp fst) snd)

theorem prim_allWords : Primrec allWords := prim_tuples.comp (const [true, false]) Primrec.id

theorem prim_shortWords : Primrec shortWords :=
  list_flatMap (g := fun _ => allWords) (list_range.comp (nat_add.comp Primrec.id (const 1)))
    (Primrec₂.mk (prim_allWords.comp snd))

theorem prim_boxSize : Primrec boxSize :=
  prim_pow.comp (const 4) (nat_add.comp Primrec.id (const 1))

theorem prim_gridBase : Primrec gridBase :=
  nat_mul.comp (const 2) (nat_add.comp (const 3)
    (nat_mul.comp Primrec.id (nat_add.comp prim_boxSize (const 1))))

theorem prim_gridSize : Primrec₂ gridSize :=
  Primrec₂.mk (nat_mul.comp (nat_add.comp snd (const 1))
    (prim_pow.comp (prim_gridBase.comp fst) (nat_add.comp snd (const 1))))

theorem prim_gridDigits : Primrec₂ gridDigits := by
  apply Primrec₂.mk
  have size : Primrec (fun arg : ℕ × ℕ => gridSize arg.1 arg.2) := prim_gridSize.comp fst snd
  have offset := nat_mul.comp (prim_boxSize.comp fst) size
  refine list_map (list_range.comp (nat_add.comp (nat_mul.comp (const 2) offset) (const 1))) ?_
  exact Primrec₂.mk (prim_ratio snd (offset.comp fst) (size.comp fst))

theorem prim_grid : Primrec₂ grid := Primrec₂.mk (prim_tuples.comp (prim_gridDigits.comp fst snd) fst)

theorem prim_lookup : Primrec₂ lookup := list_getD (whole 0)

end Excitation
