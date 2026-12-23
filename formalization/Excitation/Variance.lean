module

public import Excitation.Triangle
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ}

def skewAxis (order : ℕ) : Chain order := triangle order (ones order) - ones order

def average (order : ℕ) : Readout order := dot (ones order)
def tilt (order : ℕ) : Readout order := dot (skewAxis order)

theorem unit_average (order : ℕ) : average order (ones order) = 1 := dot_ones _

theorem unit_tilt (order : ℕ) : tilt order (ones order) = 0 := by
  have averaged := triangle_symmetric (ones order) (ones order)
  rw [dot_ones] at averaged
  rw [tilt, dot_comm, skewAxis, map_sub, dot_ones]
  linarith

theorem average_triangle (point : Chain order) :
    average order (triangle order point) = average order point - tilt order point := by
  have averaged := triangle_symmetric (ones order) point
  rw [dot_ones] at averaged
  rw [average, tilt, dot_comm (skewAxis _), skewAxis, map_sub, dot_comm point (ones order)]
  linarith

theorem skewAxis_apply (idx : Fin (order + 1)) :
    skewAxis order idx = (((order : ℝ) - 2 * idx.val) / width order) := by
  rw [skewAxis, Pi.sub_apply, triangle_row]
  simp only [ones, mul_one, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi,
    Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_sub (show idx.val ≤ order by omega)]
  unfold width
  push_cast
  field_simp
  ring

theorem square_sum_formula (count : ℕ) (level : ℝ) :
    ∑ idx ∈ Finset.range count, (level - 2 * idx) ^ 2 =
      count * level ^ 2 - 2 * level * count * (count - 1) +
        2 / 3 * count * (count - 1) * (2 * count - 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem skew_energy (positive : 1 ≤ order) :
    1 / 4 ≤ dot (skewAxis order) (skewAxis order) ∧ dot (skewAxis order) (skewAxis order) ≤ 1 := by
  have scaled : dot (skewAxis order) (skewAxis order) =
      (1 - (width order ^ 2)⁻¹) / 3 := by
    rw [dot_sq]
    simp_rw [skewAxis_apply, div_pow, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun idx => ((order : ℝ) - 2 * idx) ^ 2), square_sum_formula]
    unfold width
    push_cast
    field_simp
    ring
  have size : 2 ≤ width order := by
    have : (1 : ℝ) ≤ order := by exact_mod_cast positive
    unfold width
    push_cast
    linarith
  have inverse : (width order ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  rw [scaled]
  constructor <;> linarith [inv_nonneg.mpr (sq_nonneg (width order))]

def variance (point : Chain order) : ℝ := dot point point - average order point ^ 2

theorem centered_energy (point : Chain order) :
    dot (point - average order point • ones order) (point - average order point • ones order) =
      variance point := by
  rw [map_sub, map_smul, smul_eq_mul, dot_comm _ point, dot_comm _ (ones order),
    map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, dot_ones, dot_comm point (ones order)]
  unfold variance average
  ring

theorem variance_nonneg (point : Chain order) : 0 ≤ variance point :=
  (dot_nonneg _).trans_eq (centered_energy point)

theorem projection_bounds (positive : 1 ≤ order) (point : Chain order) :
    tilt order point ^ 2 ≤ variance point ∧
    (tilt order (triangle order point) -
      average order point * dot (skewAxis order) (skewAxis order)) ^ 2 ≤ 4 * variance point := by
  let centered := point - average order point • ones order
  have le := (skew_energy positive).2
  have norming (other : Chain order) :
      dot (skewAxis order) other ^ 2 ≤ dot other other :=
    (dot_cauchy _ _).trans (mul_le_of_le_one_left (dot_nonneg _) le)
  have bound := (norming (triangle order centered)).trans (triangle_bound centered)
  have sqBound := norming centered
  rw [show dot centered centered = variance point from centered_energy _] at bound sqBound
  change tilt order centered ^ 2 ≤ _ at sqBound
  change tilt order (triangle order centered) ^ 2 ≤ _ at bound
  have unit : tilt order (triangle order (ones order)) = dot (skewAxis order) (skewAxis order) := by
    change _ = tilt order (skewAxis order)
    conv => rhs; rw [skewAxis, map_sub, unit_tilt, sub_zero]
  unfold centered at sqBound bound
  rw [map_sub, map_smul, smul_eq_mul, unit_tilt, mul_zero, sub_zero] at sqBound
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, unit] at bound
  exact ⟨sqBound, bound⟩

end Excitation
