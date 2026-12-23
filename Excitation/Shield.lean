module

public import Excitation.Damping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Polynomial
open scoped ComplexConjugate
namespace Excitation

structure Shield (dim : ℕ) (rate cap : ℝ) (poly : ℂ[X]) : Prop where
  degree : poly.natDegree ≤ dim
  real : poly.map conj = poly
  covers : ∀ point : ℂ, 0 ≤ point.re →
    ‖1 + (rate : ℂ) * point‖ ^ dim ≤ cap * ‖poly.eval point‖

def valueOf (poly : ℂ[X]) (point : ℂ) := poly.eval point

variable {dim count : ℕ} {rate cap eps extra base newRate : ℝ}
  {params : Fin dim → ℂ} {poly : ℂ[X]} {point : ℂ}

theorem Shield.coeff_real (valid : Shield dim rate cap poly) (degree : ℕ) :
    conj (poly.coeff degree) = poly.coeff degree := by
  rw [← Polynomial.coeff_map, valid.real]

theorem Shield.eval_ne (valid : Shield dim rate cap poly) (pos : 0 ≤ rate) (hp : 0 ≤ point.re) :
    poly.eval point ≠ 0 := by
  intro eq
  have bound := valid.covers point hp
  rw [eq, norm_zero, mul_zero] at bound
  exact (pow_pos (norm_pos_iff.mpr (realFactor_ne pos hp)) dim).not_ge bound

theorem Shield.fraction_bound (valid : Shield dim rate cap poly) (pos : 0 ≤ rate)
    (hp : 0 ≤ point.re) : ‖fraction dim rate (valueOf poly) point‖ ≤ cap := by
  rw [fraction, valueOf, norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr (valid.eval_ne pos hp))]
  exact (pow_le_pow_left₀ (norm_nonneg _) (realFactor_minus pos hp) dim).trans (valid.covers _ hp)

theorem Shield.inverse_bound (valid : Shield dim rate cap poly) (pos : 0 ≤ rate)
    (hp : 0 ≤ point.re) : ‖poly.eval point‖⁻¹ ≤ cap := by
  rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (valid.eval_ne pos hp))]
  exact (one_le_pow₀ (realFactor_ge pos hp)).trans (valid.covers _ hp)

def linearFactor (offset param : ℂ) : ℂ[X] := C offset + C param * X

@[simp] theorem linearFactor_eval (offset param point : ℂ) :
    (linearFactor offset param).eval point = offset + param * point := by
  simp [linearFactor]

theorem linearFactor_degree (offset param : ℂ) : (linearFactor offset param).natDegree ≤ 1 := by
  unfold linearFactor
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X.le))

def changedPoly (eps : ℝ) (count : ℕ) (param : ℂ) : ℂ[X] :=
  if 1 ≤ ‖param‖ * (count : ℝ) then
    linearFactor (1 + param * eps) (param + eps)
  else linearFactor 1 param

def adjustedPoly (params : Fin dim → ℂ) (eps : ℝ) (count : ℕ) (extra : ℝ) :=
  (∏ idx, changedPoly eps count (params idx)) * (linearFactor 1 extra) ^ count

theorem adjusted_eval (params : Fin dim → ℂ) (eps : ℝ) (count : ℕ) (extra : ℝ) :
    valueOf (adjustedPoly params eps count extra) = adjustedPacket params eps count extra := by
  funext point
  simp only [valueOf, adjustedPoly, adjustedPacket, eval_mul, eval_pow, eval_prod, linearFactor_eval]
  congr 1
  apply Finset.prod_congr rfl
  intro idx _
  simp only [changedPoly, changedFactor, apply_ite (eval point), linearFactor_eval]

theorem adjusted_degree (params : Fin dim → ℂ) (eps : ℝ) (count : ℕ) (extra : ℝ) :
    (adjustedPoly params eps count extra).natDegree ≤ dim + count := by
  apply natDegree_mul_le.trans
  refine Nat.add_le_add ((natDegree_prod_le _ _).trans ?_) ?_
  · have bound (idx : Fin dim) (_ : idx ∈ Finset.univ) :
        (changedPoly eps count (params idx)).natDegree ≤ 1 := by
      unfold changedPoly
      split <;> exact linearFactor_degree _ _
    simpa using Finset.sum_le_sum bound
  · rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left count (linearFactor_degree 1 extra)

theorem adjusted_conj (params : Fin dim → ℂ) (paired : Paired params)
    (eps : ℝ) (count : ℕ) (extra : ℝ) (point : ℂ) :
    conj (adjustedPacket params eps count extra point) =
      adjustedPacket params eps count extra (conj point) := by
  simp only [adjustedPacket, map_mul, map_prod, map_pow, map_add, map_one, Complex.conj_ofReal]
  congr 1
  refine (Finset.prod_congr rfl ?_).trans
    (paired.prod (fun param => changedFactor eps count param (conj point)))
  intro idx _
  simp [changedFactor, apply_ite conj]

theorem Adjustment.shield (change : Adjustment base params rate newRate eps count extra) :
    Shield (dim + count) newRate (base ^ 104) (adjustedPoly params eps count extra) := by
  refine ⟨adjusted_degree _ _ _ _, ?_, ?_⟩
  · apply Polynomial.funext
    intro point
    let poly := adjustedPoly params eps count extra
    have eq := Polynomial.eval₂_at_apply (p := poly) conj (conj point)
    rw [starRingEnd_self_apply] at eq
    rw [Polynomial.eval_map, eq]
    change conj (valueOf poly (conj point)) = valueOf poly point
    rw [show valueOf poly = _ from adjusted_eval _ _ _ _,
      adjusted_conj _ change.profile.paired, starRingEnd_self_apply]
  · intro point hp
    change _ ≤ _ * ‖valueOf _ point‖
    rw [adjusted_eval]
    exact change.global hp

end Excitation
