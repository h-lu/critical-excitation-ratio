module

public import Excitation.Ticket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Excitation

variable {order : ℕ} {base price penalty ratio window : ℝ}

def FlowCap (measure : Gauge (Chain order)) (generator : EndChain order) (slope : ℝ) : Prop :=
  ∀ time ≥ 0, ∀ point, measure.size (evolve generator time point) ≤
    exp (slope * time) * measure.size point

theorem flowCap_iff {measure : Gauge (Chain order)} {generator : EndChain order} {slope : ℝ} :
    FlowCap measure generator slope ↔
      ∀ point row, Supports measure.size point row →
        row (generator point) ≤ slope * measure.size point := by
  refine ⟨fun growth _ _ support => infinitesimal_bound growth support, ?_⟩
  intro infinitesimal time nonneg point
  have estimate := measure.bound
    (path := fun duration => evolve generator duration point)
    (velocity := fun duration => generator (evolve generator duration point)) nonneg
    (evolve_smooth generator point).contDiffOn.absolutelyContinuousOnInterval
    (.of_forall fun duration _ => evolve_point _ _ _)
    (intervalIntegrable_const (c := slope)) (by
      intro duration _
      obtain ⟨row, support⟩ := measure.support (evolve generator duration point)
      exact ⟨row, support, infinitesimal _ _ support⟩)
  simpa [mul_comm time] using estimate

def FeasiblePrice (order : ℕ) (base price : ℝ) : Prop :=
  ∃ (gain : Readout order) (measure : Gauge (Chain order)),
    FlowCap measure (free order base) price ∧ FlowCap measure (fixed base gain) 0

theorem feasible_iff_priced : FeasiblePrice order base price ↔ Priced order base price := by
  constructor
  · rintro ⟨gain, measure, first, last⟩
    refine ⟨gain, measure, fun point row support =>
      ⟨flowCap_iff.mp first point row support, ?_⟩⟩
    simpa only [fixed_apply, free_apply, zero_mul] using flowCap_iff.mp last point row support
  · rintro ⟨gain, measure, paid⟩
    refine ⟨gain, measure, flowCap_iff.mpr (fun point row support => (paid point row support).1),
      flowCap_iff.mpr ?_⟩
    intro point row support
    rw [zero_mul]
    exact (paid point row support).2

theorem price_glb (order : ℕ) (pos : 0 < base) :
    IsGLB {price | FeasiblePrice order base price}
      (((order + 1 : ℕ) : ℝ) * base * unitPrice (order + 1)) := by
  refine ⟨fun _ member => (feasible_iff_priced.mp member).bound pos, fun lower bound => ?_⟩
  exact le_of_forall_gt_imp_ge_of_dense fun _ higher =>
    bound (feasible_iff_priced.mpr (priced_of_gt pos higher))

theorem normalized_price (order : ℕ) :
    sInf {price | FeasiblePrice order (1 / ((order + 1 : ℕ) : ℝ)) price} =
      (lossValue (order + 1))⁻¹ := by
  have pos : (0 : ℝ) < ((order + 1 : ℕ) : ℝ) := by positivity
  have glb := price_glb order (one_div_pos.mpr pos)
  rw [mul_one_div_cancel pos.ne', one_mul] at glb
  apply glb.csInf_eq
  refine ⟨unitPrice (order + 1) + 1, feasible_iff_priced.mpr (priced_of_gt (by positivity) ?_)⟩
  rw [mul_one_div_cancel pos.ne', one_mul]
  exact lt_add_one _

def PairMargin (order : ℕ) (penalty : ℝ) : Prop :=
  ∃ (gain : Readout order) (measure : Gauge (Chain order)) (margin : ℝ), 0 < margin ∧
    FlowCap measure (free order (-penalty)) (-margin) ∧
    FlowCap measure (fixed 1 gain) (-margin)

theorem pairMargin_iff :
    PairMargin order penalty ↔ ∃ margin : ℝ, 0 < margin ∧
      Priced order (1 + margin) (1 + penalty) := by
  constructor
  · rintro ⟨gain, measure, margin, pos, first, last⟩
    refine ⟨margin, pos, gain, measure, fun point row support => ?_⟩
    have off := flowCap_iff.mp first point row support
    have active := flowCap_iff.mp last point row support
    simp only [fixed_apply, free_apply, map_add, map_sub, map_smul, smul_eq_mul, support.1] at *
    constructor <;> linarith
  · rintro ⟨margin, pos, gain, measure, paid⟩
    refine ⟨gain, measure, margin, pos, flowCap_iff.mpr ?_, flowCap_iff.mpr ?_⟩
    · intro point row support
      have off := (paid point row support).1
      simp only [free_apply, map_add, map_smul, smul_eq_mul, support.1] at off ⊢
      linarith
    · intro point row support
      have active := (paid point row support).2
      simp only [fixed_apply, free_apply, map_add, map_sub, map_smul, smul_eq_mul, support.1] at active ⊢
      linarith

theorem pairMargin_price :
    PairMargin order penalty ↔ ((order + 1 : ℕ) : ℝ) * unitPrice (order + 1) < 1 + penalty := by
  have pos := unitPrice_pos (Nat.succ_pos order)
  have size : (0 : ℝ) < ((order + 1 : ℕ) : ℝ) := by positivity
  rw [pairMargin_iff]
  constructor
  · rintro ⟨margin, strict, paid⟩
    have bound := paid.bound (by positivity)
    linarith [mul_pos (mul_pos size strict) pos]
  · intro high
    have lower := mul_pos size pos
    have gap := (one_lt_div lower).mpr high
    obtain ⟨factor, large, small⟩ := exists_between gap
    refine ⟨factor - 1, sub_pos.mpr large, priced_of_gt (by linarith) ?_⟩
    linarith [(lt_div_iff₀ lower).mp small]

theorem normalized_rate_test {plant : Plant (order + 1)} {input : State (order + 1)}
    (controlled : Controllable plant input) (hw : 0 < window) (allowed : ratio ∈ Ico (0 : ℝ) 1) :
    rateSup plant input window ratio = ⊤ ↔ PairMargin order (ratio / (1 - ratio)) := by
  rw [rateSup_threshold (Nat.succ_pos order) controlled hw ⟨allowed.1, allowed.2.le⟩,
    pairMargin_price]
  have pos := sub_pos.mpr allowed.2
  have right := sub_pos.mpr (gamma_lt_one (order + 1))
  have size : (0 : ℝ) < ((order + 1 : ℕ) : ℝ) := by positivity
  have eq : ((order + 1 : ℕ) : ℝ) * unitPrice (order + 1) = 1 / (1 - gamma (order + 1)) := by
    unfold unitPrice lossValue
    field_simp
  rw [eq, show 1 + ratio / (1 - ratio) = 1 / (1 - ratio) by field_simp; ring,
    div_lt_div_iff₀ right pos]
  constructor <;> intro <;> linarith

end Excitation
