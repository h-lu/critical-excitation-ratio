module

public import Analysis46.ModelCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {r B u v x : ℝ}

def level (u v : ℝ) := max 1 (√(u^2 + exp v))
def score (B u x : ℝ) := log (max (exp B) (x^2-u^2))
def potential (L : ℕ → Block) (r B u : ℝ) :=
  ∑ j ∈ cut L r, (mult (L j):ℝ) * score B u (‖(L j).1‖/r)
def layers (L : ℕ → Block) (r u v : ℝ) := count L (r*level u v)

theorem one_level (u v : ℝ) : 1 ≤ level u v := le_max_left ..
theorem level_pos (u v : ℝ) : 0 < level u v := zero_lt_one.trans_le (one_level ..)

theorem level_le (hu : u ∈ unitRange) (v : ℝ) : level u v ≤ 1+exp v := by
  apply max_le (by linarith [exp_pos v])
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [exp_pos v,hu.1,hu.2]⟩

theorem level_decay (u v : ℝ) : 1 ≤ level u v * exp (-(1/4)*v) := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _)]
  rcases le_total v 0 with h|h
  · exact (exp_le_one_iff.mpr (by linarith)).trans (one_level ..)
  refine (exp_le_exp.mpr (show 1/4*v ≤ v/2 by linarith)).trans ?_
  rw [exp_half]
  exact (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))).trans (le_max_right ..)

theorem level_decay_sq (u v : ℝ) : 1 ≤ level u v * exp (-(1/4)*v)^2 := by
  rw [sq,← exp_add,show -(1/4)*v + -(1/4)*v = -(v/2) by ring,exp_neg,
    ← div_eq_mul_inv,one_le_div (exp_pos _),exp_half]
  exact (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))).trans (le_max_right ..)

theorem score_floor (B u x : ℝ) : B ≤ score B u x :=
  (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos _) (le_max_left ..))).mpr (le_max_left ..)

theorem score_iff (hx : 1 ≤ x) (hv : B < v) :
    v ≤ score B u x ↔ level u v ≤ x := by
  rw [score,le_log_iff_exp_le ((exp_pos _).trans_le (le_max_left ..)),le_max_iff,
    or_iff_right (not_le.mpr (exp_lt_exp.mpr hv)),level,max_le_iff,and_iff_right hx,
    sqrt_le_iff,and_iff_right (zero_le_one.trans hx)]
  constructor <;> intro e <;> linarith

def layerPiece (L : ℕ → Block) (r B u : ℝ) (j : ℕ) :=
  (Ioc B (score B u (‖(L j).1‖/r))).indicator (fun _ => (mult (L j):ℝ))

theorem layer_eq (g : Valid true L) (hr : 0 < r) (hv : B < v) (u : ℝ) :
    layers L r u v = ∑ j ∈ cut L r, layerPiece L r B u j v := by
  have low := le_mul_of_one_le_right hr.le (one_level u v)
  rw [layers,count,tsum_eq_sum (s := cut L r) (fun j hj =>
    ite_eq_right (fun h => hj ((g.cut_mem hr).mpr (low.trans h))))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ok := (g.cut_mem hr).mp hj
  simp only [layerPiece,indicator,mem_Ioc,and_iff_right hv,score_iff ((one_le_div hr).mpr ok) hv,
    le_div_iff₀' hr]

theorem layer_int (L : ℕ → Block) (r B u : ℝ) (j : ℕ) :
    IntegrableOn (layerPiece L r B u j) (Ioi B) ∧
    (∫ v in Ioi B, layerPiece L r B u j v) =
    (mult (L j):ℝ) * score B u (‖(L j).1‖/r) - B * mult (L j) := by
  unfold layerPiece
  constructor
  · rw [integrableOn_indicator_iff (measurableSet_Ioc.nullMeasurableSet),
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (score_floor ..))]
  ring

theorem layer_formula (g : Valid true L) (hr : 0 < r) (B u : ℝ) :
    IntegrableOn (layers L r u) (Ioi B) ∧
    (∫ v in Ioi B, layers L r u v) = potential L r B u - B*count L r := by
  have eq : layers L r u =ᵐ[volume.restrict (Ioi B)]
      (fun v => ∑ j ∈ cut L r, layerPiece L r B u j v) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hv => layer_eq g hr hv u
  have h (j : ℕ) (_ : j ∈ cut L r) := (layer_int L r B u j).1
  refine ⟨(integrable_finsetSum _ h).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_finsetSum _ h,g.count_eq hr,potential,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (layer_int L r B u j).2

end Pricing
