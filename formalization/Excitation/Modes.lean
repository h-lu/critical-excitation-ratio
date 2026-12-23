module

public import Excitation.Resolvent
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric
namespace Excitation

variable {order : ℕ} {root ceiling : ℝ} {gain : Readout order} {measure : Gauge (Chain order)}

def phase (order : ℕ) (pole scalar : ℂ) : Chain order :=
  fun idx => (scalar * pole ^ idx.val).re

theorem phase_scale (order : ℕ) (pole scalar : ℂ) (factor : ℝ) :
    phase order pole (factor * scalar) = factor • phase order pole scalar := by
  funext idx
  simp [phase, mul_assoc]

theorem phase_action {pole : ℂ} (hit : (characteristic (-gain)).IsRoot pole)
    (root : ℝ) (scalar : ℂ) :
    fixed root gain (phase order pole scalar) =
      phase order pole ((root + pole) * scalar) := by
  have value : gain (phase order pole scalar) = -(scalar * pole ^ (order + 1)).re := by
    rw [readout_sum, pole_iff.mp hit, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro idx _
    simp [phase, Complex.mul_re, Complex.mul_im]
    ring
  funext idx
  cases idx using Fin.lastCases with
  | cast idx =>
    rw [fixed_early]
    simp only [phase, Fin.val_succ, Fin.val_castSucc, pow_succ]
    rw [show ((root : ℂ) + pole) * scalar * pole ^ idx.val =
      scalar * (pole ^ idx.val * pole) + root * (scalar * pole ^ idx.val) by ring]
    simp
  | last =>
    rw [fixed_last, value, sub_neg_eq_add]
    simp only [phase, Fin.val_last]
    rw [show ((root : ℂ) + pole) * scalar * pole ^ order =
      root * (scalar * pole ^ order) + scalar * pole ^ (order + 1) by ring]
    simp

theorem phase_contracts (measure : Gauge (Chain order)) {pole factor : ℂ}
    (bounded : ∀ scalar, measure.size (phase order pole (factor * scalar)) ≤
      measure.size (phase order pole scalar)) : ‖factor‖ ≤ 1 := by
  have cont : Continuous (phase order pole) := by unfold phase; fun_prop
  have one : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨chosen, member, best⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, one⟩
    (measure.lipschitz.continuous.comp cont).continuousOn
  have value : 0 < measure.size (phase order pole chosen) := by
    refine lt_of_lt_of_le (measure.positive ?_) (best one)
    intro zero
    have entry := congrFun zero 0
    simp [phase] at entry
  by_contra! high
  have pos := zero_lt_one.trans high
  let test := (‖factor‖ : ℂ) * chosen / factor
  have test_unit : test ∈ sphere (0 : ℂ) 1 := by
    have chosen_unit : ‖chosen‖ = 1 := by simpa using member
    simp [test, chosen_unit, Complex.norm_real, pos.ne']
  have compare := (bounded test).trans (best test_unit)
  rw [show factor * test = ‖factor‖ * chosen from mul_div_cancel₀ _ (norm_pos_iff.mp pos),
    phase_scale, measure.scale _ pos.le] at compare
  exact high.not_ge (le_of_mul_le_mul_right
    (compare.trans_eq (one_mul _).symm) value)

theorem Accepts.pole {pole : ℂ} (good : Accepts root ceiling gain measure)
    (hit : (characteristic (-gain)).IsRoot pole) : ‖(root : ℂ) + pole‖ ≤ 1 :=
  phase_contracts (pole := pole) measure fun scalar => by
    rw [← phase_action hit]
    exact (good _).2

theorem Smoothed.pole {pole : ℂ} (good : Smoothed root ceiling gain measure)
    (hit : (characteristic (-gain)).IsRoot pole) : ‖2 * ((root : ℂ) + pole) - 1‖ ≤ 1 := by
  apply phase_contracts (pole := pole) measure
  intro scalar
  have identity : phase order pole ((2 * ((root : ℂ) + pole) - 1) * scalar) =
      (2 : ℝ) • fixed root gain (phase order pole scalar) - phase order pole scalar := by
    rw [phase_action hit]
    funext idx
    simp only [phase, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (2 * ((root : ℂ) + pole) - 1) * scalar * pole ^ idx.val =
        2 * (((root : ℂ) + pole) * scalar * pole ^ idx.val) - scalar * pole ^ idx.val by ring]
    simp
  rw [identity]
  exact good.2 _

theorem characteristic_monic (gain : Readout order) : (characteristic gain).Monic := by
  rw [Monic, ← coeff_natDegree, characteristic_degree, characteristic_top]

theorem list_roots {dim : ℕ} (poly : ℂ[X]) (degree : poly.natDegree = dim) :
    ∃ terms : Fin dim → ℂ, poly.roots = (List.ofFn terms : Multiset ℂ) := by
  have len : poly.roots.toList.length = dim := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits poly).natDegree_eq_card_roots, degree]
  rw [← len]
  exact ⟨poly.roots.toList.get, by rw [List.ofFn_get, Multiset.coe_toList]⟩

theorem gain_spectrum (gain : Readout order) :
    ∃ poles : Fin (order + 1) → ℂ,
      (∀ idx, (characteristic (-gain)).IsRoot (poles idx)) ∧
      (∀ value, (characteristic (-gain)).eval value = ∏ idx, (value - poles idx)) ∧
      ∑ idx, poles idx = -(gain (actuator order) : ℂ) := by
  obtain ⟨poles, listing⟩ := list_roots _ (characteristic_degree (-gain))
  have split := IsAlgClosed.splits (characteristic (-gain))
  have monic := characteristic_monic (-gain)
  refine ⟨poles, ?_, ?_, ?_⟩
  · intro idx
    rw [← mem_roots monic.ne_zero, listing, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨idx, rfl⟩
  · intro value
    rw [split.eval_eq_prod_roots, monic.leadingCoeff, one_mul, listing, Multiset.map_coe,
      Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  · have trace := split.nextCoeff_eq_neg_sum_roots_of_monic monic
    rw [nextCoeff_of_natDegree_pos (by rw [characteristic_degree]; omega),
      characteristic_degree, Nat.add_sub_cancel, listing, Multiset.sum_coe, List.sum_ofFn] at trace
    have last := characteristic_low (-gain) (Fin.last order)
    simp only [Fin.val_last, axis, neg_apply, Complex.ofReal_neg, neg_neg] at last
    rw [last] at trace
    exact (neg_eq_iff_eq_neg.mp trace.symm)

end Excitation
