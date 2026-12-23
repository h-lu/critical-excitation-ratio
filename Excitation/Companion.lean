module

public import Excitation.Certificate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Module
namespace Excitation

abbrev Chain (order : ℕ) := Fin (order + 1) → ℝ
abbrev Readout (order : ℕ) := Chain order →L[ℝ] ℝ
abbrev EndChain (order : ℕ) := Chain order →L[ℝ] Chain order

variable {order : ℕ}

def coordinate (idx : Fin (order + 1)) : Readout order := ContinuousLinearMap.proj idx

def actuator (order : ℕ) : Chain order := Pi.single (Fin.last order) (1 : ℝ)

def shift (order : ℕ) : EndChain order := ContinuousLinearMap.pi
  (Fin.lastCases (motive := fun _ => Readout order) 0 (fun idx => coordinate idx.succ))

@[simp] theorem coordinate_apply (idx : Fin (order + 1)) (point : Chain order) :
    coordinate idx point = point idx := rfl

@[simp] theorem actuator_last : actuator order (Fin.last order) = 1 := Pi.single_eq_same _ _

@[simp] theorem actuator_early (idx : Fin order) : actuator order idx.castSucc = 0 :=
  Pi.single_eq_of_ne idx.castSucc_ne_last _

@[simp] theorem shift_last (point : Chain order) : shift order point (Fin.last order) = 0 := by
  simp [shift, ContinuousLinearMap.pi_apply]

@[simp] theorem shift_early (point : Chain order) (idx : Fin order) :
    shift order point idx.castSucc = point idx.succ := by
  simp [shift, ContinuousLinearMap.pi_apply]

theorem shift_contracts (point : Chain order) : ‖shift order point‖ ≤ ‖point‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro idx
  cases idx using Fin.lastCases with
  | last => simp
  | cast idx => simpa using norm_le_pi_norm point idx.succ

section Observatory

variable {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

def observe (order : ℕ) (generator : Space →L[ℝ] Space) (sensor : Space →L[ℝ] ℝ) :
    Space →L[ℝ] Chain order :=
  ContinuousLinearMap.pi fun idx : Fin (order + 1) => sensor.comp (generator ^ idx.val)

theorem observe_apply (generator : Space →L[ℝ] Space) (sensor : Space →L[ℝ] ℝ)
    (point : Space) (idx : Fin (order + 1)) :
    observe order generator sensor point idx = sensor ((generator ^ idx.val) point) := rfl

theorem observe_generator (generator : Space →L[ℝ] Space) (sensor : Space →L[ℝ] ℝ)
    (point : Space) : observe order generator sensor (generator point) =
      shift order (observe order generator sensor point) +
        sensor ((generator ^ (order + 1)) point) • actuator order := by
  funext idx
  cases idx using Fin.lastCases with
  | last => simp [observe_apply, pow_succ]
  | cast idx => simp [observe_apply, pow_succ]

theorem observe_actuator {generator : Space →L[ℝ] Space} {sensor : Space →L[ℝ] ℝ}
    {input : Space} (hit : ∀ power ≤ order,
      sensor ((generator ^ power) input) = if power = order then 1 else 0) :
    observe order generator sensor input = actuator order := by
  funext idx
  rw [observe_apply, hit idx.val (by omega)]
  simp [actuator, Pi.single_apply, Fin.ext_iff]

theorem observe_bijective [FiniteDimensional ℝ Space] (dimension : finrank ℝ Space = order + 1)
    {generator : Space →L[ℝ] Space} {sensor : Space →L[ℝ] ℝ} {input : Space}
    (hit : ∀ power ≤ order,
      sensor ((generator ^ power) input) = if power = order then 1 else 0) :
    Function.Bijective (observe order generator sensor) := by
  let outputs := observe order generator sensor
  let column (idx : Fin (order + 1)) := outputs ((generator ^ (order - idx.val)) input)
  have independent : LinearIndependent ℝ column := by
    rw [Fintype.linearIndependent_iff]
    intro coeff relation
    have by_degree (degree : ℕ) (inside : degree ≤ order) : coeff ⟨degree, by omega⟩ = 0 := by
      induction degree using Nat.strong_induction_on with
      | ind degree ih =>
        let pos : Fin (order + 1) := ⟨degree, by omega⟩
        let idx : Fin (order + 1) := ⟨degree, by omega⟩
        have component := congrFun relation pos
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at component
        have entry (other : Fin (order + 1)) (le : degree ≤ other.val) :
            column other pos = if other.val = degree then 1 else 0 := by
          unfold column outputs
          rw [observe_apply, ← mul_apply_eq_comp, ← pow_add,
            hit _ (show pos.val + (order - other.val) ≤ order by unfold pos; dsimp; omega)]
          have eq : pos.val + (order - other.val) = order ↔ other.val = degree := by
            unfold pos
            dsimp
            omega
          simp only [eq]
        have eliminate (other : Fin (order + 1)) (_ : other ∈ Finset.univ) (ne : other ≠ idx) :
            coeff other * column other pos = 0 := by
          by_cases smaller : other.val < degree
          · have earlier : coeff other = 0 := ih other.val smaller (by omega)
            rw [earlier, zero_mul]
          · have larger : degree < other.val := lt_of_le_of_ne (not_lt.mp smaller)
              (fun equal => ne (Fin.ext equal.symm))
            rw [entry other larger.le, ite_eq_right larger.ne', mul_zero]
        rw [Finset.sum_eq_single_of_mem idx (Finset.mem_univ _) eliminate, entry idx le_rfl,
          ite_eq_left rfl, mul_one] at component
        exact component
    exact fun idx => by_degree idx.val (by omega)
  have same : finrank ℝ Space = finrank ℝ (Chain order) := by
    rw [dimension, finrank_pi, Fintype.card_fin]
  have spans : Submodule.span ℝ (range column) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card independent, finrank_pi, Fintype.card_fin]
  have onto : Function.Surjective outputs.toLinearMap := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨idx, rfl⟩
    exact ⟨(generator ^ (order - idx.val)) input, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr onto, onto⟩

theorem observable_form [FiniteDimensional ℝ Space] (dimension : finrank ℝ Space = order + 1)
    {generator : Space →L[ℝ] Space} {sensor : Space →L[ℝ] ℝ} {input : Space}
    (hit : ∀ power ≤ order,
      sensor ((generator ^ power) input) = if power = order then 1 else 0) :
    ∃ (change : Space ≃L[ℝ] Chain order) (tail : Readout order),
      change input = actuator order ∧ ∀ point,
        change (generator point) = shift order (change point) + tail (change point) • actuator order := by
  let change := (LinearEquiv.ofBijective (observe order generator sensor).toLinearMap
    (observe_bijective dimension hit)).toContinuousLinearEquiv
  let tail := (sensor.comp (generator ^ (order + 1))).comp change.symm.toContinuousLinearMap
  refine ⟨change, tail, observe_actuator hit, fun point => ?_⟩
  have value : tail (change point) = sensor ((generator ^ (order + 1)) point) := by simp [tail]
  rw [value]
  exact observe_generator generator sensor point

end Observatory

theorem Controllable.companion {plant : Plant (order + 1)} {input : State (order + 1)}
    (controlled : Controllable plant input) :
    ∃ (change : State (order + 1) ≃L[ℝ] Chain order) (tail : Readout order),
      change input = actuator order ∧ ∀ point,
        change (plant point) = shift order (change point) + tail (change point) • actuator order := by
  let basis := controlled.basis (Nat.succ_pos order)
  let sensor : Row (order + 1) := LinearMap.toContinuousLinearMap (basis.coord (Fin.last order))
  apply observable_form (sensor := sensor) finrank_euclideanSpace_fin
  intro power inside
  let idx : Fin (order + 1) := ⟨power, by omega⟩
  have col : basis idx = (plant ^ power) input := controlled.basis_apply _ _
  rw [← col]
  change (basis.repr (basis idx)) (Fin.last order) = _
  rw [basis.repr_self, Finsupp.single_apply]
  simp [idx, Fin.ext_iff]

end Excitation
