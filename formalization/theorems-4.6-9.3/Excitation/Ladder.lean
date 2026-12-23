module

public import Excitation.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ} {step : EndChain order} {column : Chain order}

def Ladder (step : EndChain order) : Prop :=
  ∀ (point : Chain order) (idx : Fin (order + 1)),
    (∀ later, idx.val + 1 < later.val → point later = 0) →
    (step point idx = 0 ↔ ∀ later, idx < later → point later = 0)

theorem Ladder.zeros (law : Ladder step) (point : Chain order)
    (idx : Fin (order + 1)) (vanish : ∀ later, idx < later → point later = 0) :
    step point idx = 0 :=
  (law point idx (fun later lt => vanish later (by omega))).mpr vanish

theorem Ladder.high (law : Ladder step) (point : Chain order) (power : ℕ)
    (idx : Fin (order + 1)) (above : order < idx.val + power) :
    ((step ^ power) point) idx = 0 := by
  induction power generalizing idx with
  | zero => omega
  | succ power ih =>
    rw [pow_succ', mul_apply_eq_comp]
    apply law.zeros
    intro later lt
    exact ih later (by omega)

theorem Ladder.pivot (law : Ladder step) (nonzero : column (Fin.last order) ≠ 0)
    (power : ℕ) (idx : Fin (order + 1)) (equal : idx.val + power = order) :
    ((step ^ power) column) idx ≠ 0 := by
  induction power generalizing idx with
  | zero =>
    rw [pow_zero, one_apply_eq_self, show idx = Fin.last order by ext; simpa using equal]
    exact nonzero
  | succ power ih =>
    rw [pow_succ', mul_apply_eq_comp]
    intro vanish
    have killed := (law _ idx (fun later lt => law.high _ _ later (by omega))).mp vanish
    let later : Fin (order + 1) := ⟨idx.val + 1, by omega⟩
    exact ih later (by simp [later]; omega) (killed later (Nat.lt_succ_self _))

def ladderMap (step : EndChain order) (column : Chain order) : EndChain order :=
  ∑ idx : Fin (order + 1), (coordinate idx).smulRight ((step ^ (order - idx.val)) column)

theorem ladder_apply (step : EndChain order) (column point : Chain order) :
    ladderMap step column point =
      ∑ idx : Fin (order + 1), point idx • (step ^ (order - idx.val)) column := by
  simp [ladderMap]

theorem Ladder.injective (law : Ladder step) (nonzero : column (Fin.last order) ≠ 0) :
    Function.Injective (ladderMap step column) := by
  apply (LinearMap.ker_eq_bot (f := (ladderMap step column).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro point zero
  change ladderMap step column point = 0 at zero
  by_contra ne
  have ex : (Finset.univ.filter (fun idx => point idx ≠ 0)).Nonempty := by
    by_contra empty
    apply ne
    ext idx
    by_contra nonzero_at
    exact empty ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero_at⟩⟩
  obtain ⟨idx, member, largest⟩ := Finset.exists_max_image _ Fin.val ex
  have pivot := law.pivot nonzero (order - idx.val) idx (by omega)
  have one := congrFun zero idx
  rw [ladder_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem idx (Finset.mem_univ _)] at one
  · exact mul_ne_zero (Finset.mem_filter.mp member).2 pivot one
  · intro other _ different
    by_cases occurs : point other = 0
    · simp [occurs]
    have le := largest other (Finset.mem_filter.mpr ⟨Finset.mem_univ _, occurs⟩)
    simp [law.high column (order - other.val) idx (by omega)]

theorem Ladder.coordinates (law : Ladder step) (nonzero : column (Fin.last order) ≠ 0) :
    ∃ change : Chain order ≃L[ℝ] Chain order,
      change (actuator order) = column ∧ ∀ point, change (shift order point) = step (change point) := by
  have bijective : Function.Bijective (ladderMap step column).toLinearMap :=
    ⟨law.injective nonzero, LinearMap.injective_iff_surjective.mp (law.injective nonzero)⟩
  let change := (LinearEquiv.ofBijective (ladderMap step column).toLinearMap
    bijective).toContinuousLinearEquiv
  refine ⟨change, ?_, ?_⟩
  · change ladderMap step column (actuator order) = column
    simp [ladder_apply, actuator, Pi.single_apply]
  intro point
  change ladderMap step column (shift order point) = step (ladderMap step column point)
  rw [ladder_apply, ladder_apply, map_sum, Fin.sum_univ_castSucc, shift_last, zero_smul,
    add_zero, Fin.sum_univ_succ (fun idx : Fin (order + 1) =>
      step (point idx • (step ^ (order - idx.val)) column))]
  have dead : (step ^ (order + 1)) column = 0 := by
    funext idx
    exact law.high column _ idx (by omega)
  rw [map_smul, Fin.val_zero, Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ',
    dead, smul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro idx _
  rw [shift_early, map_smul, ← mul_apply_eq_comp, ← pow_succ',
    show order - idx.succ.val + 1 = order - idx.castSucc.val by simp; omega]

end Excitation
