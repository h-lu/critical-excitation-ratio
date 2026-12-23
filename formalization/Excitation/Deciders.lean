module

public import Excitation.Primitive

@[expose] public section
namespace Excitation
open Primrec FractionCode

variable {Input : Type} [Primcodable Input] {dim length left right : Input → ℕ}
  {row column : Input → List FractionCode} {root ceiling error : Input → FractionCode}
  {loss : Input → Bool} {steps : Input → List Bool}

theorem prim_dotCode (hd : Primrec dim) (hr : Primrec row) (hc : Primrec column) :
    Primrec (fun arg => dotCode (dim arg) (row arg) (column arg)) := by
  refine list_foldr (h := fun arg (data : ℕ × FractionCode) =>
    ((lookup (row arg) data.1).mul (lookup (column arg) data.1)).add data.2)
    (list_range.comp hd) (const (whole 0)) ?_
  exact Primrec₂.mk (prim_add.comp (prim_mul.comp
    (prim_lookup.comp (hr.comp fst) (fst.comp snd))
    (prim_lookup.comp (hc.comp fst) (fst.comp snd))) (snd.comp snd))

theorem prim_startCode : Primrec₂ startCode := by
  apply Primrec₂.mk
  refine list_map (list_range.comp fst) ?_
  exact Primrec₂.mk (Primrec.ite (Primrec.eq.comp snd (snd.comp fst))
    (const (whole 1)) (const (whole 0)))

theorem prim_stepCode (hd : Primrec dim) (ht : Primrec root) (hr : Primrec row)
    (hl : Primrec loss) (hc : Primrec column) :
    Primrec (fun arg => stepCode (dim arg) (root arg) (row arg) (loss arg) (column arg)) := by
  refine list_map (list_range.comp hd) ?_
  apply Primrec₂.mk
  exact prim_add.comp (prim_mul.comp (ht.comp fst) (prim_lookup.comp (hc.comp fst) snd))
    (Primrec.ite (nat_lt.comp (nat_add.comp snd (const 1)) (hd.comp fst))
      (prim_lookup.comp (hc.comp fst) (nat_add.comp snd (const 1)))
      (Primrec.cond (hl.comp fst) (const (whole 0))
        ((prim_neg.comp (prim_dotCode hd hr hc)).comp fst)))

theorem prim_wordCode (hd : Primrec dim) (ht : Primrec root) (hr : Primrec row)
    (hs : Primrec steps) (hi : Primrec right) :
    Primrec (fun arg => wordCode (dim arg) (root arg) (row arg) (steps arg) (right arg)) := by
  refine list_foldr (h := fun arg (data : Bool × List FractionCode) =>
    stepCode (dim arg) (root arg) (row arg) data.1 data.2)
    hs (prim_startCode.comp hd hi) ?_
  exact Primrec₂.mk (prim_stepCode (hd.comp fst) (ht.comp fst) (hr.comp fst)
    (fst.comp snd) (snd.comp snd))

theorem prim_billCode : Primrec₂ billCode := by
  apply Primrec₂.mk
  refine list_foldr (h := fun (arg : FractionCode × List Bool) (data : Bool × FractionCode) =>
    bif data.1 then arg.1.mul data.2 else data.2) snd (const (whole 1)) ?_
  exact Primrec₂.mk (Primrec.cond (fst.comp snd) (prim_mul.comp (fst.comp fst) (snd.comp snd))
    (snd.comp snd))

theorem prim_checkEntry (hd : Primrec dim) (ht : Primrec root) (hb : Primrec ceiling)
    (hr : Primrec row) (hs : Primrec steps) (hl : Primrec left) (hi : Primrec right) :
    Primrec (fun arg => checkEntry (dim arg) (root arg) (ceiling arg) (row arg)
      (steps arg) (left arg) (right arg)) :=
  prim_lt.comp (prim_mul.comp (prim_whole.comp hd)
    (prim_absolute.comp (prim_lookup.comp (prim_wordCode hd ht hr hs hi) hl)))
    (prim_billCode.comp hb hs)

theorem prim_checkBlock (hd : Primrec dim) (ht : Primrec root) (hb : Primrec ceiling)
    (hr : Primrec row) (hl : Primrec length) :
    Primrec (fun arg => checkBlock (dim arg) (root arg) (ceiling arg) (row arg) (length arg)) := by
  unfold checkBlock
  refine Primrec.and.comp (nat_lt.decide.comp (const 0) hl)
    (list_all (prim_allWords.comp hl) ?_)
  apply Primrec₂.mk
  refine list_all ((list_range.comp hd).comp fst) ?_
  apply Primrec₂.mk
  refine list_all ((list_range.comp hd).comp (fst.comp fst)) ?_
  apply Primrec₂.mk
  exact prim_checkEntry (hd.comp (fst.comp (fst.comp fst))) (ht.comp (fst.comp (fst.comp fst)))
    (hb.comp (fst.comp (fst.comp fst))) (hr.comp (fst.comp (fst.comp fst)))
    (snd.comp (fst.comp fst)) (snd.comp fst) snd

theorem prim_checkHigh (hd : Primrec dim) (ht : Primrec root) (hb : Primrec ceiling)
    (he : Primrec error) (hr : Primrec row) (hs : Primrec steps) :
    Primrec (fun arg => checkHigh (dim arg) (root arg) (ceiling arg) (error arg)
      (row arg) (steps arg)) :=
  prim_lt.comp (prim_add.comp (prim_mul.comp (const (whole 3)) (prim_billCode.comp hb hs)) he)
    (prim_absolute.comp (prim_dotCode hd hr (prim_wordCode hd ht hr hs (nat_sub.comp hd (const 1)))))

theorem prim_checkReject (hd : Primrec dim) (ht : Primrec root) (hb : Primrec ceiling)
    (hr : Primrec row) (hl : Primrec length) :
    Primrec (fun arg => checkReject (dim arg) (root arg) (ceiling arg) (row arg) (length arg)) := by
  have prec := prim_ratio (const 1) (const 0) (nat_add.comp hl (const 1))
  unfold checkReject
  refine Primrec.or.comp (prim_lt.comp
    (prim_add.comp (prim_absolute.comp (prim_lookup.comp hr (const 0))) prec)
    (prim_power.comp (prim_add.comp ht (const (whole 1).neg)) hd))
    (list_any (prim_shortWords.comp hl) ?_)
  exact Primrec₂.mk (prim_checkHigh (hd.comp fst) (ht.comp fst) (hb.comp fst)
    (prec.comp fst) (hr.comp fst) snd)

end Excitation
