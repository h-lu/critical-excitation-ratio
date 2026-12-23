module

public import Excitation.Scale
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Excitation

variable {order : ℕ} {state : Chain order} {row : Readout order} {last : EndChain order}

theorem shift_power (state : Chain order) (power : ℕ) (idx : Fin (order + 1)) :
    (shift order ^ power) state idx =
      if inside : idx.val + power < order + 1 then state ⟨idx.val + power, inside⟩ else 0 := by
  induction power generalizing idx with
  | zero => simp [Nat.le_of_lt_succ idx.isLt]
  | succ power ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases idx using Fin.lastCases with
    | last => simp
    | cast idx =>
      rw [shift_early, ih]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_right_comm idx.val 1 power,
        Nat.add_assoc]

theorem shift_basis (idx : Fin (order + 1)) :
    (shift order ^ (order - idx.val)) (actuator order) = axis idx := by
  funext other
  rw [shift_power]
  split
  · simp only [actuator, axis, Pi.single_apply, Fin.ext_iff, Fin.val_last]
    have eq : other.val + (order - idx.val) = order ↔ other.val = idx.val := by omega
    simp only [eq]
  · have ne : other ≠ idx := by intro eq; subst other; omega
    simp [axis, ne]

theorem shift_detects (visible : row (axis 0) ≠ 0) (nonzero : state ≠ 0) :
    ∃ power : ℕ, row ((shift order ^ power) state) ≠ 0 := by
  classical
  let support := Finset.univ.filter fun idx => state idx ≠ 0
  have member (idx) : idx ∈ support ↔ state idx ≠ 0 := by simp [support]
  have present : support.Nonempty := by
    by_contra absent
    exact nonzero (funext fun idx => by
      change state idx = 0
      by_contra ne
      exact absent ⟨idx, (member _).mpr ne⟩)
  obtain ⟨idx, hit, maximal⟩ := Finset.exists_max_image support Fin.val present
  have identity : (shift order ^ idx.val) state = state idx • axis 0 := by
    funext other
    rw [shift_power, Pi.smul_apply]
    by_cases eq : other = 0
    · subst other; simp [axis, Nat.le_of_lt_succ idx.isLt]
    simp only [axis, Pi.single_eq_of_ne eq, smul_zero]
    split
    · rename_i inside
      by_contra high
      have bound := maximal _ ((member _).mpr high)
      simp only at bound
      exact eq (Fin.ext (by rw [Fin.val_zero]; omega))
    · rfl
  refine ⟨idx.val, ?_⟩
  rw [identity, map_smul, smul_eq_mul]
  exact mul_ne_zero ((member _).mp hit) visible

theorem evolve_inverse (generator : EndChain order) (time : ℝ) (point : Chain order) :
    evolve generator time (evolve generator (-time) point) = point := by
  rw [← mul_apply_eq_comp, ← evolve_add, neg_add_cancel, evolve_zero]
  rfl

theorem vanish_powers {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (readout : Chain order →L[ℝ] Target) (state : Chain order) {domain : Set ℝ}
    (openSet : IsOpen domain) (zero : ∀ time ∈ domain, readout (evolve (shift order) time state) = 0)
    (power : ℕ) (time : ℝ) (member : time ∈ domain) :
    readout ((shift order ^ power) (evolve (shift order) time state)) = 0 := by
  induction power generalizing time with
  | zero => rw [pow_zero]; exact zero _ member
  | succ power ih =>
    let test := readout.comp (shift order ^ power)
    have equal : (fun moment => test (evolve (shift order) moment state)) =ᶠ[𝓝 time]
        fun _ => (0 : Target) := by
      filter_upwards [openSet.mem_nhds member] with moment hm using ih _ hm
    have first := test.hasFDerivAt.comp_hasDerivAt time (evolve_point (shift order) state time)
    have second := (hasDerivAt_const time (0 : Target)).congr_of_eventuallyEq equal
    rw [pow_succ, mul_apply_eq_comp]
    exact first.unique second

theorem sees_state (visible : row (axis 0) ≠ 0) (nonzero : state ≠ 0) {domain : Set ℝ}
    (openSet : IsOpen domain) (present : domain.Nonempty) :
    ∃ time ∈ domain, row (evolve (shift order) time state) ≠ 0 := by
  obtain ⟨time, member⟩ := present
  have preserved : evolve (shift order) time state ≠ 0 := by
    intro eq
    have recover := evolve_inverse (shift order) (-time) state
    rw [neg_neg, eq, map_zero] at recover
    exact nonzero recover.symm
  obtain ⟨power, hit⟩ := shift_detects visible preserved
  by_contra! zero
  exact hit (vanish_powers row state openSet zero power time member)

theorem sees_actuator (nonzero : last ≠ 0) :
    ∃ time ∈ Ioo (0 : ℝ) 1, last (evolve (shift order) time (actuator order)) ≠ 0 := by
  by_contra! zero
  let time : ℝ := 1 / 2
  have member : time ∈ Ioo (0 : ℝ) 1 := by unfold time; constructor <;> norm_num
  have vanishes (idx : Fin (order + 1)) : last (evolve (shift order) time (axis idx)) = 0 := by
    have commute : Commute (shift order) (evolve (shift order) time) :=
      ((Commute.refl _).smul_right time).exp_right
    rw [← shift_basis idx, ← mul_apply_eq_comp (evolve _ _), ← (commute.pow_left _).eq,
      mul_apply_eq_comp]
    exact vanish_powers last _ isOpen_Ioo zero _ _ member
  apply nonzero
  ext state : 1
  change last state = 0
  rw [← evolve_inverse (shift order) time state,
    expand_chain (evolve _ (-time) state), map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro idx _
  rw [map_smul, map_smul, vanishes, smul_zero]

theorem pulse_position (visible : row (axis 0) ≠ 0) (nonzero : state ≠ 0) (finalMap : last ≠ 0) :
    ∃ time ∈ Ioo (0 : ℝ) 1, row (evolve (shift order) time state) ≠ 0 ∧
      last (evolve (shift order) (1 - time) (actuator order)) ≠ 0 := by
  let domain := Ioo (0 : ℝ) 1 ∩ {time | last (evolve (shift order) (1 - time) (actuator order)) ≠ 0}
  have openSet : IsOpen domain := isOpen_Ioo.inter (isOpen_ne_fun (last.continuous.comp
    ((evolve_smooth (shift order) (actuator order)).continuous.comp
      (continuous_const.sub continuous_id))) continuous_const)
  obtain ⟨time, ⟨pos, lt⟩, hit⟩ := sees_actuator finalMap
  have present : domain.Nonempty := ⟨1 - time, ⟨by linarith, by linarith⟩,
    by simpa using hit⟩
  obtain ⟨moment, ⟨inside, observed⟩, detect⟩ := sees_state visible nonzero openSet present
  exact ⟨moment, inside, detect, observed⟩

end Excitation
