module

public import Analysis46.BlendPoly
public import Analysis46.Distinct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Polynomial
variable {m D : ℕ} {a b : ℝ} {E : Finset ℕ} {L : List Block} {P : ℂ[X]}

theorem blend_root (a b : ℝ) (pos : 0 < width D m) (j : ℕ) :
    (blendPoly D m a b).eval (-location a b D m j) = 0 := by
  have ne := rootRatio_ne pos j
  have eq : -location a b D m j + upper a b * (d m:ℂ) =
      rootRatio (width D m) j * (-location a b D m j + lower a b * (d m:ℂ)) := by
    unfold location
    field_simp
    ring
  rw [eval_blend,eq,mul_pow,rootRatio_pow pos]
  simp [mixPair]

theorem blend_tagged (a b : ℝ) (pos : 0 < width D m) (i : ℕ × Bool) :
    (blendPoly D m a b).eval (-tagged (location a b D m) i) = 0 := by
  unfold tagged
  split
  · exact blend_root a b pos _
  rw [← map_neg,(blend_shape D m a b).conj_eval,blend_root a b pos,map_zero]

theorem lin_dvd {x : ℂ} (h : P.eval (-x) = 0) : lin x ∣ P := by
  simpa [lin] using (dvd_iff_isRoot (a := -x)).mpr h

theorem lin_coprime {x y : ℂ} (h : x ≠ y) : IsCoprime (lin x) (lin y) := by
  simpa [lin] using isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (neg_injective.ne h)))

theorem delete_eq (E : Finset ℕ) (μ : ℕ → ℂ) :
    deletePoly E μ = ∏ i ∈ E ×ˢ (Finset.univ : Finset Bool), lin (tagged μ i) := by
  simp [deletePoly,Finset.prod_product,blockPoly,tagged]

theorem Data.divides (h : Data a b E L) (D : ℕ) :
    ∀ᶠ m in atTop, deletePoly E (location a b D m) ∣ blendPoly D m a b := by
  filter_upwards [width_pos D,h.distinct D] with m pos dist
  rw [delete_eq]
  refine Finset.prod_dvd_of_coprime ?_ (fun i _ => lin_dvd (blend_tagged a b pos i))
  exact fun i hi j hj ne => lin_coprime (fun eq => ne (dist hi hj eq))

def Prepared (a b : ℝ) (E : Finset ℕ) (L : List Block) (m : ℕ) (P : ℂ[X]) : Prop :=
  Shape (m+1) P ∧ (∀ z ∈ half, P.eval z ≠ 0) ∧
  deletePoly E (location a b (excess E L) m) * P =
    blendPoly (excess E L) m a b * insertPoly L

theorem Data.prepare (h : Data a b E L) : ∀ᶠ m in atTop, ∃ P, Prepared a b E L m P := by
  let D := excess E L
  filter_upwards [h.divides D,eventually_ge_atTop D] with m dvd hm
  have div := dvd_mul_of_dvd_left dvd (insertPoly L)
  obtain ⟨P,e⟩ := div
  have eq : width D m + weight L = 2 * E.card + (m+1) := by
    have bal : D + 2*E.card = weight L := h.balance
    unfold width
    omega
  refine ⟨P,?_,?_,e.symm⟩
  · apply Shape.quotient _ (delete_shape E (location a b D m))
    rw [← e,← eq]
    exact (blend_shape D m a b).mul (insert_shape h.poles)
  intro z hz
  have nz := mul_ne_zero (h.blend_nonzero D m hz) (insert_nonzero h.poles hz)
  rw [← eval_mul,e,eval_mul] at nz
  exact right_ne_zero_of_mul nz

end Pricing
