module

public import Excitation.FiniteBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric
namespace Excitation

def boxSize (dim : ℕ) : ℕ := 4 ^ (dim + 1)
def ampSize (dim : ℕ) : ℕ := 3 + dim * (boxSize dim + 1)
def gridBase (dim : ℕ) : ℕ := 2 * ampSize dim
def gridSize (dim length : ℕ) : ℕ := (length + 1) * gridBase dim ^ (length + 1)
def tolerance (length : ℕ) : ℝ := 1 / ((length + 1 : ℕ) : ℝ)
def mesh (dim length : ℕ) : ℝ := 1 / (gridSize dim length : ℝ)

variable {order dim length : ℕ} {root ceiling distance : ℝ} {gain other : Readout order}
  {measure : Gauge (Chain order)}

def InBox (gain : Readout order) : Prop :=
  ∀ idx, |gain (axis idx)| ≤ (boxSize (order + 1) : ℝ)

def Neighbor (gain other : Readout order) (distance : ℝ) : Prop :=
  ∀ idx, |gain (axis idx) - other (axis idx)| ≤ distance

theorem ampSize_pos (dim : ℕ) : 0 < ampSize dim := by unfold ampSize; omega

theorem gridBase_large (dim : ℕ) : 1 ≤ (gridBase dim : ℝ) := by
  have := ampSize_pos dim
  exact_mod_cast (show 1 ≤ gridBase dim by unfold gridBase; omega)

theorem gridSize_pos (dim length : ℕ) : 0 < gridSize dim length := by
  unfold gridSize gridBase
  have := ampSize_pos dim
  positivity

theorem tolerance_pos (length : ℕ) : 0 < tolerance length := by unfold tolerance; positivity

theorem tolerance_mono {first last : ℕ} (le : first ≤ last) : tolerance last ≤ tolerance first := by
  unfold tolerance
  gcongr

theorem mesh_pos (dim length : ℕ) : 0 < mesh dim length :=
  one_div_pos.mpr (by exact_mod_cast gridSize_pos dim length)

theorem mesh_control {power : ℕ} (small : power ≤ length + 1) :
    (gridBase dim : ℝ) ^ power * mesh dim length ≤ tolerance length := by
  have large := gridBase_large dim
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ large small) (mesh_pos _ _).le).trans ?_
  have pos := zero_lt_one.trans_le large
  rw [mesh, gridSize, Nat.cast_mul, Nat.cast_pow, tolerance, ← div_div,
    mul_div_cancel₀ _ (pow_ne_zero _ pos.ne')]

theorem mesh_le (dim length : ℕ) : mesh dim length ≤ tolerance length := by
  simpa using mesh_control (dim := dim) (show 0 ≤ length + 1 by omega)

theorem Accepts.inBox (good : Accepts root ceiling gain measure) (hr : root ∈ Ioc (1 : ℝ) 2)
    (hc : ceiling ∈ Icc (1 : ℝ) 2) : InBox gain := by
  intro idx
  refine (good.axis_bound (zero_lt_one.trans_le hc.1) hr.1 idx).trans ?_
  rw [boxSize, Nat.cast_pow, Nat.cast_ofNat, pow_succ' (4 : ℝ) (order + 1)]
  exact mul_le_mul (by linarith [hc.2])
    (pow_le_pow_left₀ (by linarith [hr.1, hc.1]) (by linarith [hr.2, hc.2]) _)
    (by have := hr.1; have := hc.1; exact pow_nonneg (by linarith) _) (by norm_num)

theorem readout_op_le (gain : Readout order) {bound : ℝ} (nonneg : 0 ≤ bound)
    (le : ∀ idx, |gain (axis idx)| ≤ bound) :
    ‖gain‖ ≤ ((order + 1 : ℕ) : ℝ) * bound := by
  apply gain.opNorm_le_bound (by positivity)
  intro point
  rw [readout_sum, mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _idx : Fin (order + 1), bound * ‖point‖) ?_ ?_)
  · apply Finset.sum_le_sum
    intro idx _
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (le idx) (norm_le_pi_norm _ idx) (norm_nonneg _) nonneg
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem ampSize_large (dim : ℕ) : (dim : ℝ) ≤ ampSize dim := by
  rw [ampSize, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) dim) (Nat.cast_nonneg (boxSize dim))]

theorem InBox.norm_le (bounded : InBox gain) : 3 + ‖gain‖ ≤ ampSize (order + 1) := by
  rw [ampSize, Nat.cast_add, Nat.cast_mul, Nat.cast_add (boxSize _) 1, Nat.cast_one, Nat.cast_ofNat]
  have bound := readout_op_le gain (by positivity) bounded
  linarith [Nat.cast_nonneg (α := ℝ) (order + 1)]

theorem InBox.letter_bound (bounded : InBox gain) (hr : root ∈ Ioc (1 : ℝ) 2)
    (loss : Bool) : ‖letter root gain loss‖ ≤ ampSize (order + 1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro point
  have free_le : ‖free order root point‖ ≤ 3 * ‖point‖ := by
    rw [free_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr.1.le)]
    linarith [shift_contracts point, mul_le_mul_of_nonneg_right hr.2 (norm_nonneg point)]
  have cap := mul_le_mul_of_nonneg_right bounded.norm_le (norm_nonneg point)
  cases loss
  · change ‖fixed root gain point‖ ≤ _
    rw [fixed_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, actuator_norm, mul_one]
    linarith [gain.le_opNorm point]
  · change ‖free order root point‖ ≤ _
    linarith [mul_nonneg (norm_nonneg gain) (norm_nonneg point)]

theorem Neighbor.norm_le (close : Neighbor gain other distance) (pos : 0 ≤ distance) :
    ‖gain - other‖ ≤ ampSize (order + 1) * distance :=
  (readout_op_le (gain - other) pos close).trans
    (mul_le_mul_of_nonneg_right (ampSize_large _) pos)

theorem Neighbor.letter_le (close : Neighbor gain other distance) (pos : 0 ≤ distance)
    (root : ℝ) (loss : Bool) :
    ‖letter root gain loss - letter root other loss‖ ≤ ampSize (order + 1) * distance := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro point
  have le := (gain - other).le_of_opNorm_le (close.norm_le pos) point
  cases loss
  · rw [sub_apply]
    change ‖fixed root gain point - fixed root other point‖ ≤ _
    rw [fixed_apply, fixed_apply, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, actuator_norm,
      mul_one, norm_sub_rev]
    exact le
  · change ‖free order root point - free order root point‖ ≤ _
    rw [sub_self, norm_zero]
    positivity

end Excitation
