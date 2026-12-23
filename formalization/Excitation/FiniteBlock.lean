module

public import Excitation.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Excitation

variable {order length : ℕ} {root ceiling factor bound : ℝ}
  {gain : Readout order} {measure : Gauge (Chain order)}

def Block (root ceiling : ℝ) (gain : Readout order) (length : ℕ) : Prop :=
  0 < length ∧ ∀ steps : List Bool, steps.length = length →
    ∀ left right : Fin (order + 1),
      ((order + 1 : ℕ) : ℝ) * |word root gain steps (axis right) left| < bill ceiling steps

@[simp] theorem axis_norm (idx : Fin (order + 1)) : ‖axis idx‖ = 1 := by
  rw [axis, Pi.norm_single, norm_one]

@[simp] theorem actuator_norm (order : ℕ) : ‖actuator order‖ = 1 :=
  axis_norm (Fin.last order)

theorem bill_ge_one (hc : 1 ≤ ceiling) (steps : List Bool) : 1 ≤ bill ceiling steps :=
  one_le_pow₀ hc

theorem matrix_bound (mat : EndChain order) (nonneg : 0 ≤ bound)
    (entries : ∀ left right, ((order + 1 : ℕ) : ℝ) * |mat (axis right) left| ≤ bound) :
    ‖mat‖ ≤ bound := by
  have pos : 0 < ((order + 1 : ℕ) : ℝ) := by positivity
  apply mat.opNorm_le_bound nonneg
  intro point
  have cols (idx : Fin (order + 1)) : ‖mat (axis idx)‖ ≤ bound / ((order + 1 : ℕ) : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro left
    rw [Real.norm_eq_abs, le_div_iff₀ pos, mul_comm]
    exact entries _ _
  have expanded : mat point = ∑ idx, point idx • mat (axis idx) := by
    conv_lhs => rw [expand_chain point, map_sum]
    simp only [map_smul]
  rw [expanded]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _idx : Fin (order + 1),
    ‖point‖ * (bound / ((order + 1 : ℕ) : ℝ))) ?_ ?_)
  · apply Finset.sum_le_sum
    intro idx _
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm _ idx) (cols _) (norm_nonneg _) (norm_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_left_comm, mul_div_cancel₀ _ pos.ne', mul_comm]

theorem Block.ticket (block : Block root ceiling gain length) (hc : 1 ≤ ceiling) :
    Ticket order root ceiling := by
  let size := 1 + ‖free order root‖ + ‖fixed root gain‖
  have large : 1 ≤ size := by
    unfold size
    linarith [norm_nonneg (free order root), norm_nonneg (fixed root gain)]
  have pos := zero_lt_one.trans_le large
  have letterBound (loss : Bool) : ‖letter root gain loss‖ ≤ size := by
    unfold size letter
    split <;> linarith [norm_nonneg (free order root), norm_nonneg (fixed root gain)]
  have basic (steps : List Bool) : ‖word root gain steps‖ ≤ size ^ steps.length := by
    induction steps with
    | nil => simp [word]
    | cons loss steps ih =>
      rw [word, List.length_cons, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (letterBound _) ih (norm_nonneg _) pos.le)
  have bound (len : ℕ) (steps : List Bool) (eq : steps.length = len) :
      ‖word root gain steps‖ ≤ size ^ length * bill ceiling steps := by
    induction len using Nat.strong_induction_on generalizing steps with
    | ind len ih =>
      by_cases small : len < length
      · exact ((basic steps).trans (pow_le_pow_right₀ large (eq.trans_le small.le))).trans
          (le_mul_of_one_le_right (by positivity) (bill_ge_one hc _))
      have first : (steps.take length).length = length := by rw [List.length_take, eq, min_eq_left (by omega)]
      have later : (steps.drop length).length < len := by
        rw [List.length_drop, eq]
        have nonempty := block.1
        omega
      have pack := matrix_bound (word root gain (steps.take length))
        (bill_pos (zero_lt_one.trans_le hc) (steps.take length)).le
        (fun left right => (block.2 _ first left right).le)
      have tail := ih _ later _ rfl
      rw [← List.take_append_drop length steps, word_append, bill_append]
      exact (norm_mul_le _ _).trans ((mul_le_mul pack tail (norm_nonneg _)
        (bill_pos (zero_lt_one.trans_le hc) _).le).trans_eq (by ring))
  have full : WordBound root ceiling gain := ⟨size ^ length, fun steps => bound _ steps rfl⟩
  exact ⟨gain, full.accepts (zero_lt_one.trans_le hc)⟩

theorem StrictStep.products (strict : StrictStep root (factor * ceiling) factor gain measure)
    (pos : 0 ≤ factor) (hc : 0 ≤ ceiling) (steps : List Bool) (point : Chain order) :
    measure.size (word root gain steps point) ≤
      factor ^ steps.length * bill ceiling steps * measure.size point := by
  induction steps with
  | nil => simp
  | cons loss steps ih =>
    rw [List.length_cons, pow_succ]
    cases loss with
    | false =>
      rw [word_on, bill_on]
      exact (strict _).2.trans ((mul_le_mul_of_nonneg_left ih pos).trans_eq (by ring))
    | true =>
      rw [word_loss, bill_loss]
      exact (strict _).1.trans ((mul_le_mul_of_nonneg_left ih
        (mul_nonneg pos hc)).trans_eq (by ring))

theorem StrictStep.decay (strict : StrictStep root (factor * ceiling) factor gain measure)
    (hf : factor ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ ceiling) :
    ∀ᶠ length : ℕ in atTop, ∀ steps : List Bool, steps.length = length →
      ∀ left right : Fin (order + 1),
        ((order + 1 : ℕ) : ℝ) * |word root gain steps (axis right) left| ≤
          1 / 2 * bill ceiling steps := by
  let cost := ((order + 1 : ℕ) : ℝ) * measure.inverse * measure.upper
  have tends : Tendsto (fun length : ℕ => cost * factor ^ length) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hf.1.le hf.2).const_mul cost
  filter_upwards [tends.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with length small
  intro steps eq left right
  have scaled := strict.products hf.1.le hc steps (axis right)
  have initial := measure.le_norm (axis right)
  rw [axis_norm, mul_one] at initial
  rw [eq] at scaled
  have tail := scaled.trans (mul_le_mul_of_nonneg_left initial
    (mul_nonneg (pow_nonneg hf.1.le _) (pow_nonneg hc _)))
  have raw := (norm_le_pi_norm (word root gain steps (axis right)) left).trans
    ((measure.norm_le _).trans (mul_le_mul_of_nonneg_left tail measure.inverse_pos.le))
  rw [Real.norm_eq_abs] at raw
  refine (mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg _)).trans ?_
  have step := mul_le_mul_of_nonneg_right small.le
    (show 0 ≤ bill ceiling steps from pow_nonneg hc _)
  unfold cost at step
  exact le_trans (le_of_eq (by ring)) step

end Excitation
