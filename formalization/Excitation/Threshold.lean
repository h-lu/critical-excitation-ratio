module

public import Excitation.Obstruction
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set
namespace Excitation

def gamma : ℕ → ℝ
  | 0 => 0
  | order + 1 => sInf {ratio : ℝ | Weighted order ratio}

variable {dim order : ℕ} {ratio window : ℝ}

theorem gamma_nonneg (dim : ℕ) : 0 ≤ gamma dim := by
  cases dim with
  | zero => exact le_rfl
  | succ order => exact Real.sInf_nonneg fun _ paid => (Weighted.positive paid).le

theorem weighted_iff : Weighted order ratio ↔ gamma (order + 1) < ratio := by
  have bounded : BddBelow {ratio : ℝ | Weighted order ratio} :=
    ⟨0, fun _ paid => (Weighted.positive paid).le⟩
  have exists_paid : {ratio : ℝ | Weighted order ratio}.Nonempty := ⟨1, weighted_one order⟩
  rw [gamma, csInf_lt_iff bounded exists_paid]
  constructor
  · intro paid
    obtain ⟨lower, lt, valid⟩ := paid.below
    exact ⟨lower, valid, lt⟩
  · rintro ⟨lower, valid, lt⟩
    exact Weighted.mono valid lt.le

theorem gamma_lt_one (dim : ℕ) : gamma dim < 1 := by
  cases dim with
  | zero => exact zero_lt_one
  | succ order => exact weighted_iff.mp (weighted_one order)

theorem gamma_one : gamma 1 = 0 := by
  refine le_antisymm (le_of_not_gt fun pos => ?_) (gamma_nonneg _)
  exact (lt_irrefl _ (weighted_iff.mp (weighted_scalar pos)))

theorem gamma_lower (at_least_two : 2 ≤ dim) : 1 / 8 ≤ gamma dim := by
  obtain ⟨order, rfl⟩ := Nat.exists_eq_add_of_le at_least_two
  rw [Nat.add_comm, show order + 2 = (order + 1) + 1 from rfl, gamma]
  exact le_csInf ⟨1, weighted_one _⟩ fun _ paid => (Weighted.separated paid).le

theorem gamma_spec (dim : ℕ) : gamma dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < gamma dim) :=
  ⟨⟨gamma_nonneg dim, gamma_lt_one dim⟩, fun hdim => lt_of_lt_of_le (by norm_num) (gamma_lower hdim)⟩

theorem above_threshold (positive : 0 < dim) {plant : Plant dim} {input : State dim}
    (controlled : Controllable plant input) (hw : 0 < window) (strict : gamma dim < ratio) :
    ArbitrarilyFast plant input window ratio := by
  cases dim with
  | zero => exact False.elim (Nat.lt_irrefl 0 positive)
  | succ order =>
    exact (weighted_iff.mpr strict).fast controlled hw ((gamma_nonneg _).trans strict.le)

theorem threshold_dim_one {plant : Plant 1} {input : State 1}
    (controlled : Controllable plant input) (hw : 0 < window) :
    (∀ ratio ∈ Icc (0 : ℝ) 1, ArbitrarilyFast plant input window ratio ↔ gamma 1 < ratio) ∧
      ∃ bound : ℝ, ∀ rate, Attainable plant input window (gamma 1) rate → rate ≤ bound := by
  rw [gamma_one]
  exact scalar_threshold controlled hw

end Excitation
