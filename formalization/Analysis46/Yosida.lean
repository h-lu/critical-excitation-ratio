module

public import Analysis46.Generate
public import Excitation.Resolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {m : ℕ} {N : Gauge (X m)} {D F R V : Op m} {k : Gain m} {s c v : ℝ}

def Small (s : ℝ) := s ∈ Ioo (0:ℝ) (1/4)
def raisedPrice (s c : ℝ) := c / (1-s*c)
def shiftBound (s c : ℝ) := ((1-s*c)⁻¹ + 1) / s

theorem Growth.price_pos (h : Growth k c 0) : 0 < c := by
  obtain ⟨N,ha,hb⟩ := commonGrowth_iff.mp (growth_zero.mp h)
  exact (d_pos m).trans_le (feasible_iff_priced.mp
    (show FeasiblePrice m (d m) c from ⟨k,N,ha,hb⟩)).lower

theorem Small.gap (hs : Small s) (hc : c ≤ 2) : 1/2 < 1 - s*c := by
  linarith [hs.2,mul_le_mul_of_nonneg_left hc hs.1.le]

theorem Small.bound (hs : Small s) (hc : c ≤ 2) : shiftBound s c ≤ 3/s := by
  apply div_le_div_of_nonneg_right _ hs.1.le
  have hp := hs.gap hc
  have pos : 0 < 1-s*c := by linarith
  have := (inv_le_iff_one_le_mul₀ pos).mpr (show 1 ≤ 2*(1-s*c) by linarith)
  linarith

/-- The two resolvent identities and the norm bound in the original feasible norm. -/
structure Resolves (N : Gauge (X m)) (s c : ℝ) (D R : Op m) : Prop where
  right : ∀ x, R x - s • D (R x) = x
  left : ∀ x, R (x - s • D x) = x
  bound : ∀ x, N.size (R x) ≤ (1 - s*c)⁻¹ * N.size x

theorem resolve_exists (hd : FlowCap N D c) (hs : Small s) (hc : c ≤ 2) :
    ∃ R, Resolves N s c D R := by
  have h := hs.gap hc
  obtain ⟨R,r,l,b⟩ := N.resolve (s • D) (s*c) (by linarith) (fun x u hu => by
    rw [smul_apply,map_smul,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (flowCap_iff.mp hd _ _ hu) hs.1.le)
  exact ⟨R,r,l,b⟩

def yosida (s : ℝ) (R : Op m) := s⁻¹ • (R - 1)

theorem yosida_apply (s : ℝ) (R : Op m) (x : X m) :
    yosida s R x = s⁻¹ • (R x - x) := rfl

theorem Resolves.flow (r : Resolves N s c D R) (hs : Small s) (hc : c ≤ 2) :
    FlowCap N (yosida s R) (raisedPrice s c) := by
  apply flowCap_iff.mpr
  intro x u hu
  have sp := hs.1
  have gp : 0 < 1-s*c := by linarith [hs.gap hc]
  rw [yosida_apply,map_smul,map_sub,smul_eq_mul,hu.1]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub
    ((hu.2 _).trans (r.bound x)) (le_refl (N.size x))) (inv_pos.mpr sp).le).trans ?_
  unfold raisedPrice
  apply le_of_eq
  field_simp
  ring

theorem Resolves.ne (r : Resolves N s c D R) {x : X m} (hx : x ≠ 0) : R x ≠ 0 := by
  intro e
  have eq := r.right x
  simp [e,hx.symm] at eq

theorem Resolves.correction (r : Resolves N s c D R) (hs : Small s) :
    yosida s R = D * R := by
  apply ContinuousLinearMap.ext
  intro x
  have eq : R x - x = s • D (R x) := sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp (r.right x))
  rw [yosida_apply,eq,inv_smul_smul₀ hs.1.ne']
  rfl

theorem Resolves.contract (r : Resolves N s 0 D R) (hs : Small s) (x : X m) :
    N.size (yosida s R x) ≤ 2/s * N.size x := by
  have hb : N.size (R x) ≤ N.size x := by simpa using r.bound x
  rw [yosida_apply,N.scale_abs,abs_of_pos (inv_pos.mpr hs.1)]
  refine (mul_le_mul_of_nonneg_left ((N.sub_le _ _).trans (add_le_add hb le_rfl))
    (inv_pos.mpr hs.1).le).trans ?_
  exact le_of_eq (by ring)

end Pricing
