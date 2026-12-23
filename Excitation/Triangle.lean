module

public import Excitation.Floor
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Excitation

variable {order : ℕ}

def width (order : ℕ) : ℝ := ((order + 1 : ℕ) : ℝ)

theorem width_pos (order : ℕ) : 0 < width order := by unfold width; positivity

def ones (order : ℕ) : Chain order := fun _ => 1

def dot (first : Chain order) : Readout order :=
  (width order)⁻¹ • ∑ idx : Fin (order + 1), first idx • coordinate idx

theorem dot_apply (first second : Chain order) :
    dot first second = (∑ idx, first idx * second idx) / width order := by
  simp [dot, div_eq_mul_inv, mul_comm]

theorem dot_comm (first second : Chain order) : dot first second = dot second first := by
  simp only [dot_apply, mul_comm]

theorem dot_sq (point : Chain order) :
    dot point point = (∑ idx, point idx ^ 2) / width order := by simp [dot_apply, sq]

theorem dot_nonneg (point : Chain order) : 0 ≤ dot point point := by
  rw [dot_sq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (width_pos _).le

theorem dot_cauchy (first second : Chain order) :
    (dot first second) ^ 2 ≤ dot first first * dot second second := by
  rw [dot_sq, dot_sq, dot_apply, div_pow, div_mul_div_comm, sq (width order)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ first second)
    (mul_self_nonneg _)

theorem dot_ones (order : ℕ) : dot (ones order) (ones order) = 1 := by
  rw [dot_apply]
  simp only [ones, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact div_self (width_pos order).ne'

def entry (row col : Fin (order + 1)) : ℝ :=
  (if row = col then 1 else 0) + (if row < col then 2 else 0)

def triangle (order : ℕ) : EndChain order := ContinuousLinearMap.pi fun idx => dot (entry idx)

theorem triangle_apply (point : Chain order) (idx : Fin (order + 1)) :
    triangle order point idx = dot (entry idx) point := rfl

theorem triangle_row (point : Chain order) (idx : Fin (order + 1)) :
    triangle order point idx =
      (point idx + ∑ col : Fin (order + 1) with idx < col, 2 * point col) / width order := by
  rw [triangle_apply, dot_apply]
  simp [entry, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_filter]

theorem triangle_ladder (order : ℕ) :
    Ladder (triangle order - (width order)⁻¹ • (1 : EndChain order)) := by
  intro point idx zero
  have clear (col : Fin (order + 1)) (lt : idx < col) (ne : col.val ≠ idx.val + 1) :
      point col = 0 := zero col (by omega)
  have hw := width_pos order
  change triangle order point idx - (width order)⁻¹ * point idx = 0 ↔ _
  rw [triangle_row, ← div_eq_inv_mul, ← sub_div, add_sub_cancel_left, div_eq_zero_iff,
    or_iff_left hw.ne']
  constructor
  · intro total col lt
    by_cases same : col.val = idx.val + 1
    · rw [Finset.sum_eq_single_of_mem col (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt⟩)] at total
      · linarith
      intro other member different
      rw [clear other (Finset.mem_filter.mp member).2 (by omega), mul_zero]
    exact clear col lt same
  · intro vanish
    exact Finset.sum_eq_zero fun col member => by rw [vanish _ (Finset.mem_filter.mp member).2, mul_zero]

theorem triangle_coordinates (order : ℕ) :
    ∃ change : Chain order ≃L[ℝ] Chain order,
      change (actuator order) = ones order ∧
      ∀ point, change (free order (width order)⁻¹ point) = triangle order (change point) := by
  obtain ⟨change, input, motion⟩ := (triangle_ladder order).coordinates
    (column := ones order) one_ne_zero
  refine ⟨change, input, fun point => ?_⟩
  rw [free_apply, map_add, map_smul, motion]
  exact sub_add_cancel _ _

theorem triangle_symmetric (first second : Chain order) :
    dot first (triangle order second) + dot second (triangle order first) =
      2 * dot (ones order) first * dot (ones order) second := by
  have complement (row col : Fin (order + 1)) : entry row col + entry col row = 2 := by
    unfold entry
    rcases lt_trichotomy row col with lt | rfl | gt
    · simp [lt, lt.ne, lt.ne', lt.asymm]
    · norm_num
    · simp [gt, gt.ne, gt.ne', gt.asymm]
  simp only [dot_apply, triangle_apply, ones, one_mul, ← Finset.sum_div, ← mul_div_assoc]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun row col => second row * (entry row col * first col))]
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib]
  have expand : ∀ row, (∑ col, first row * (entry row col * second col)) +
      ∑ col, second col * (entry col row * first row) = 2 * first row * ∑ col, second col := by
    intro row
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro col _
    linear_combination (first row * second col) * complement row col
  simp_rw [expand]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem triangle_bound (point : Chain order) :
    dot (triangle order point) (triangle order point) ≤ 4 * dot point point := by
  have row (idx : Fin (order + 1)) : dot (entry idx) (entry idx) ≤ 4 := by
    rw [dot_sq, div_le_iff₀ (width_pos _)]
    calc
      _ ≤ ∑ _idx : Fin (order + 1), (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro col _
        unfold entry
        split_ifs with same le lt
        · exact (le.ne same).elim
        all_goals norm_num
      _ = _ := by simp [width, mul_comm]
  rw [dot_sq]
  have le (idx : Fin (order + 1)) : triangle order point idx ^ 2 ≤ 4 * dot point point :=
    (dot_cauchy (entry idx) point).trans (mul_le_mul_of_nonneg_right (row idx) (dot_nonneg _))
  rw [div_le_iff₀ (width_pos _)]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun idx _ => le idx)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]; rfl)

end Excitation
