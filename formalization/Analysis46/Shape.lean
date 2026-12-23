module

public import Analysis46.Locations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Polynomial

structure Shape (n : ℕ) (P : ℂ[X]) : Prop where
  monic : P.Monic
  deg : P.natDegree = n
  real : P.map conj = P

variable {n m : ℕ} {P R : ℂ[X]} {z : ℂ} {w : Block} {L : List Block}

theorem Shape.one : Shape 0 1 := ⟨monic_one,natDegree_one,by simp⟩

theorem Shape.mul (h : Shape n P) (g : Shape m R) : Shape (n+m) (P*R) :=
  ⟨h.monic.mul g.monic, by rw [natDegree_mul h.monic.ne_zero g.monic.ne_zero,h.deg,g.deg],
    by rw [Polynomial.map_mul,h.real,g.real]⟩

theorem Shape.quotient (h : Shape (n+m) (P*R)) (g : Shape n P) : Shape m R := by
  have mon := g.monic.of_mul_monic_left h.monic
  refine ⟨mon,?_,?_⟩
  · have deg := h.deg
    rw [natDegree_mul g.monic.ne_zero mon.ne_zero,g.deg] at deg
    exact Nat.add_left_cancel deg
  have e := h.real
  rw [Polynomial.map_mul,g.real] at e
  exact mul_left_cancel₀ g.monic.ne_zero e

theorem Shape.conj_eval (h : Shape n P) (z : ℂ) : P.eval (conj z) = conj (P.eval z) := by
  calc
    _ = (P.map conj).eval (conj z) := by rw [h.real]
    _ = _ := by rw [eval_map,eval₂_at_apply]

def lin (x : ℂ) : ℂ[X] := Polynomial.X + C x

def blockPoly (w : Block) := lin w.1 * if w.2 then lin (conj w.1) else 1
def insertPoly (L : List Block) := (L.map blockPoly).prod
def deletePoly (E : Finset ℕ) (μ : ℕ → ℂ) := ∏ j ∈ E, blockPoly (μ j,true)

@[simp] theorem eval_lin (z w : ℂ) : (lin w).eval z = z + w := by simp [lin]
@[simp] theorem map_lin (w : ℂ) : (lin w).map conj = lin (conj w) := by simp [lin]
@[simp] theorem deg_lin (w : ℂ) : (lin w).natDegree = 1 := natDegree_X_add_C _
theorem mon_lin (w : ℂ) : (lin w).Monic := monic_X_add_C _

theorem Exact.shape (h : Exact w) : Shape (mult w) (blockPoly w) := by
  rcases w with ⟨x, _|_⟩
  · have e : conj x = x := Complex.conj_eq_iff_im.mpr (h rfl)
    simpa [mult,blockPoly] using
      (show Shape 1 (lin x) from ⟨mon_lin x,deg_lin x,by simp [e]⟩)
  refine ⟨(mon_lin _).mul (mon_lin _),?_,?_⟩
  · simp [blockPoly,mult,natDegree_mul (mon_lin _).ne_zero (mon_lin _).ne_zero]
  simp [blockPoly,mul_comm]

theorem insert_shape (h : ∀ w ∈ L, Positive w) : Shape (weight L) (insertPoly L) := by
  induction L with
  | nil => simpa [insertPoly] using Shape.one
  | cons w L ih =>
    simp only [List.forall_mem_cons] at h
    simpa only [weight_cons,insertPoly,List.map_cons,List.prod_cons] using
      h.1.2.shape.mul (ih h.2)

theorem delete_shape (E : Finset ℕ) (μ : ℕ → ℂ) :
    Shape (2 * E.card) (deletePoly E μ) := by
  induction E using Finset.induction_on with
  | empty => simpa [deletePoly] using Shape.one
  | @insert j E hj ih =>
    have e : Exact (μ j,true) := by simp [Exact]
    rw [deletePoly,Finset.prod_insert hj,Finset.card_insert_of_notMem hj,
      show 2 * (E.card + 1) = mult (μ j,true) + 2*E.card by simp [mult,Nat.mul_add,Nat.add_comm]]
    exact e.shape.mul ih

def flipPoly (n : ℕ) (P : ℂ[X]) (z : ℂ) := z^n * P.eval z⁻¹

theorem flip_mul (n m : ℕ) (P R : ℂ[X]) (z : ℂ) :
    flipPoly (n+m) (P*R) z = flipPoly n P z * flipPoly m R z := by
  simp only [flipPoly,pow_add,eval_mul]
  ring

theorem flip_lin (x : ℂ) (hz : z ≠ 0) : flipPoly 1 (lin x) z = 1 + x*z := by
  rw [flipPoly,eval_lin,pow_one,mul_add,mul_inv_cancel₀ hz,mul_comm]

theorem flip_block (w : Block) (hz : z ≠ 0) :
    flipPoly (mult w) (blockPoly w) z = factor w z := by
  rcases w with ⟨x, _|_⟩
  · simpa [mult,blockPoly,factor] using flip_lin x hz
  exact (flip_mul 1 1 (lin x) (lin (conj x)) z).trans
    (congrArg₂ (· * ·) (flip_lin x hz) (flip_lin (conj x) hz))

theorem flip_insert (L : List Block) (hz : z ≠ 0) :
    flipPoly (weight L) (insertPoly L) z = added L z := by
  induction L with
  | nil => simp [flipPoly,insertPoly]
  | cons w L ih =>
    change flipPoly (mult w + weight L) (blockPoly w * insertPoly L) z = _
    rw [flip_mul,flip_block w hz,ih,added_cons]

theorem flip_delete (E : Finset ℕ) (μ : ℕ → ℂ) (hz : z ≠ 0) :
    flipPoly (2*E.card) (deletePoly E μ) z = removed E μ z := by
  unfold deletePoly removed
  induction E using Finset.induction_on with
  | empty => simp [flipPoly]
  | @insert j E hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Finset.card_insert_of_notMem hj,
      show 2 * (E.card + 1) = mult (μ j,true) + 2*E.card by simp [mult,Nat.mul_add,Nat.add_comm],
      flip_mul,flip_block _ hz,ih]

end Pricing
