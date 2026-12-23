module

public import Analysis46.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-- A shift along an orthonormal basis gives a controllable pair in every
positive dimension. This makes the identification of the threshold nonvacuous. -/
theorem has_controlled (n : ℕ) (hn : 0 < n) :
    ∃ P : Plant n, ∃ b : State n, Controllable P b := by
  let e : Module.Basis (Fin n) ℝ (State n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b := e ⟨0, hn⟩
  let images : Fin n → State n := fun i =>
    if h : i.val + 1 < n then e ⟨i.val + 1, h⟩ else 0
  let P : Plant n := LinearMap.toContinuousLinearMap (e.constr ℝ images)
  have step (j : Fin n) : P (e j) = images j := e.constr_basis ℝ images j
  have orbit (i : ℕ) (hi : i < n) : (P ^ i) b = e ⟨i, hi⟩ := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ']
      change P ((P ^ i) b) = _
      rw [ih (by omega), step]
      exact dite_eq_left hi
  refine ⟨P,b,?_⟩
  unfold Controllable
  have eq : (fun i : Fin n => (P ^ i.val) b) = e := funext fun i => orbit _ i.isLt
  rw [eq]
  exact e.linearIndependent

theorem Critical.agree {γ η : ℕ → ℝ} (g : Critical γ) (h : Critical η)
    (n : ℕ) (hn : 0 < n) : γ n = η n := by
  obtain ⟨P,b,c⟩ := has_controlled n hn
  obtain ⟨bg,_,u⟩ := g.2 n hn
  obtain ⟨bh,_,v⟩ := h.2 n hn
  let test (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : γ n < x ↔ η n < x :=
    ((u P b c 1 zero_lt_one).1 x hx).symm.trans ((v P b c 1 zero_lt_one).1 x hx)
  exact le_antisymm
    (le_of_not_gt fun t => (lt_irrefl _) ((test _ ⟨bg.1,bg.2.le⟩).mpr t))
    (le_of_not_gt fun t => (lt_irrefl _) ((test _ ⟨bh.1,bh.2.le⟩).mp t))

theorem Critical.loss {γ : ℕ → ℝ} (g : Critical γ) :
    Tendsto (fun n : ℕ => (n:ℝ) * (1-γ n)) atTop (𝓝 (1 / limitPrice)) := by
  obtain ⟨η,h,b⟩ := thresholds
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h.agree g n hn]

theorem price_glb (m : ℕ) : IsGLB {c | ∃ k : Gain m, Growth k c 0} (price m) := by
  constructor
  · rintro c ⟨_,h⟩
    exact h.price_le
  intro c hc
  by_contra! lt
  obtain ⟨k,h⟩ := price_approach m (show price m < (price m+c)/2 by linarith)
  have b : c ≤ (price m+c)/2 := hc (show (price m+c)/2 ∈ {v | ∃ k : Gain m, Growth k v 0} from ⟨k,h⟩)
  linarith

end Pricing
