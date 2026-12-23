module

public import Excitation.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ}

def displaced (order : ℕ) : EndChain order := shift order + (2 : ℝ) • (1 : EndChain order)

theorem displaced_entry (power : ℕ) (idx : Fin (order + 1)) (inside : idx.val + power ≤ order) :
    ((displaced order ^ power) (actuator order)) idx =
      if idx.val + power = order then 1 else 0 := by
  induction power generalizing idx with
  | zero => simp [actuator, Pi.single_apply, Fin.ext_iff]
  | succ power ih =>
    let prev : Fin order := ⟨idx.val, by omega⟩
    have eq : prev.castSucc = idx := rfl
    have next : prev.succ.val + power = idx.val + (power + 1) := by
      simp [prev]; omega
    rw [pow_succ', mul_apply_eq_comp]
    let point := (displaced order ^ power) (actuator order)
    change (shift order point + (2 : ℝ) • point) idx = _
    unfold point
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← eq, shift_early, eq,
      ih idx (by omega), ih prev.succ (by omega), next, ite_eq_right (by omega : idx.val + power ≠ order)]
    ring

theorem stabilized_chain (order : ℕ) :
    ∃ (change : Chain order ≃L[ℝ] Chain order) (gain : Readout order), ∀ point,
      change (shift order point - gain point • actuator order) =
        shift order (change point) - (2 : ℝ) • change point := by
  have hit (power : ℕ) (small : power ≤ order) :
      coordinate (0 : Fin (order + 1)) ((displaced order ^ power) (actuator order)) =
        if power = order then 1 else 0 := by
    simpa using displaced_entry power (0 : Fin (order + 1)) (by simpa)
  obtain ⟨change, tail, fixed, law⟩ := observable_form
    (by rw [Module.finrank_pi, Fintype.card_fin]) hit
  refine ⟨change, tail.comp change.toContinuousLinearMap, fun point => ?_⟩
  have rel := law point
  change change (shift order point + (2 : ℝ) • point) = _ at rel
  rw [map_add, map_smul] at rel
  rw [map_sub, map_smul, fixed, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    eq_sub_of_add_eq rel]
  abel

theorem weighted_one (order : ℕ) : Weighted order 1 := by
  obtain ⟨change, gain, law⟩ := stabilized_chain order
  let measure := (euclidean (Chain order)).pull change
  have hi := measure.inverse_pos
  have hu := measure.upper_pos
  refine ⟨gain, measure, measure.upper * measure.inverse + 1, 1, by positivity, one_pos,
    fun point row support => ?_⟩
  constructor
  · rw [mul_one, add_sub_cancel_right, mul_assoc]
    exact (support.2 _).trans ((measure.le_norm _).trans (mul_le_mul_of_nonneg_left
      ((shift_contracts point).trans (measure.norm_le _)) hu.le))
  · let image := shift order (change point)
    have rel : shift order point - gain point • actuator order =
        change.symm image - (2 : ℝ) • point := by
      apply change.injective
      rw [law, map_sub, map_smul, change.apply_symm_apply]
    have bounded : row (change.symm image) ≤ measure.size point := by
      refine (support.2 _).trans ?_
      change ‖change (change.symm image)‖ ≤ ‖change point‖
      rw [change.apply_symm_apply]
      exact shift_contracts _
    rw [rel, map_sub, map_smul, smul_eq_mul, support.1]
    linarith

theorem fast_one {plant : Plant (order + 1)} {input : State (order + 1)}
    (controlled : Controllable plant input) {window : ℝ} (hw : 0 < window) :
    ArbitrarilyFast plant input window 1 := (weighted_one order).fast controlled hw zero_le_one

theorem weighted_scalar {ratio : ℝ} (hr : 0 < ratio) : Weighted 0 ratio := by
  let gain : Readout 0 := coordinate 0
  refine ⟨gain, euclidean _, 1, ratio, one_pos, hr, fun point row support => ?_⟩
  have no_shift : shift 0 point = 0 := by
    funext idx
    rw [show idx = Fin.last 0 by omega]
    exact shift_last _
  have recover : gain point • actuator 0 = point := by
    funext idx
    rw [show idx = Fin.last 0 by omega, Pi.smul_apply, actuator_last, smul_eq_mul, mul_one]
    rfl
  rw [no_shift, recover, map_zero, zero_sub, map_neg, support.1]
  simp

end Excitation
