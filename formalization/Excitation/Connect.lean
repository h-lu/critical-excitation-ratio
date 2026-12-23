module

public import Excitation.Normalize
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Metric Real
namespace Excitation

abbrev Parameters (order : ℕ) :=
  Readout order × Readout order × ℝ × EndChain order × EndChain order

def family (order : ℕ) : Set (Parameters order) :=
  closedBall 0 1 ×ˢ directions order ×ˢ Icc (0 : ℝ) 1 ×ˢ sphere 0 1 ×ˢ sphere 0 1

theorem family_compact (order : ℕ) : IsCompact (family order) :=
  (isCompact_closedBall _ _).prod ((compact_directions _).prod (isCompact_Icc.prod
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _))))

variable {order : ℕ}

def response (time width : ℝ) (params : Parameters order) : EndChain order :=
  params.2.2.2.2 * pulse (drift params.1) (drift ((1 - params.2.2.1) • params.1 + params.2.1))
    time width * params.2.2.2.1

theorem response_continuous (order : ℕ) (time width : ℝ) :
    Continuous (response (order := order) time width) := by
  have off : Continuous (fun params : Parameters order => drift params.1) :=
    (continuous_drift _).comp continuous_fst
  have mixed : Continuous (fun params : Parameters order =>
      drift ((1 - params.2.2.1) • params.1 + params.2.1)) :=
    (continuous_drift _).comp (show Continuous (fun params : Parameters order =>
      (1 - params.2.2.1) • params.1 + params.2.1) by fun_prop)
  have first := (continuous_evolve _ time).comp off
  have middle := (continuous_evolve _ width).comp mixed
  have last := (continuous_evolve _ (1 - time - width)).comp off
  exact (continuous_snd.snd.snd.snd.mul ((last.mul middle).mul first)).mul
    continuous_snd.snd.snd.fst

def covered (order : ℕ) (tax : ℝ) : Set (Parameters order) :=
  {params | exp (-tax) < ‖params.1‖} ∪
  {params | ∃ time : Ioo (0 : ℝ) 1, ∃ width : Icc 0 (1 - time.val),
    exp (-tax) < ‖response time width params‖}

theorem covered_open (order : ℕ) (tax : ℝ) : IsOpen (covered order tax) := by
  apply (isOpen_lt continuous_const continuous_fst.norm).union
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro time
  rw [ofPred_exists]
  exact isOpen_iUnion fun width => isOpen_lt continuous_const (response_continuous _ _ _).norm

theorem covered_mono (order : ℕ) : Monotone (covered order) := by
  intro smaller larger le params member
  have bound := exp_le_exp.mpr (neg_le_neg le)
  rcases member with high | ⟨time, width, high⟩
  · exact Or.inl (bound.trans_lt high)
  · exact Or.inr ⟨time, width, bound.trans_lt high⟩

theorem family_covered (order : ℕ) : family order ⊆ ⋃ tax, covered order tax := by
  rintro ⟨perturb, direction, level, first, last⟩ ⟨_, member, _, left, right⟩
  apply mem_iUnion.mpr
  by_cases zero : perturb = 0
  · have leftUnit : ‖first‖ = 1 := by simpa [mem_sphere] using left
    have rightUnit : ‖last‖ = 1 := by simpa [mem_sphere] using right
    obtain ⟨time, inside, width, fits, nonzero⟩ := pulse_nonzero (direction_visible member)
      (show first ≠ 0 by intro eq; simp [eq] at leftUnit)
      (show last ≠ 0 by intro eq; simp [eq] at rightUnit)
    have positive := norm_pos_iff.mpr nonzero
    have drift_zero : drift (0 : Readout order) = shift order := by
      ext point : 1
      simp [drift_apply]
    refine ⟨1 - log ‖last * pulse (shift order) (drift direction) time width * first‖,
      Or.inr ⟨⟨time, inside⟩, ⟨width, fits⟩, ?_⟩⟩
    simp only [response, zero, smul_zero, zero_add, drift_zero]
    rw [← lt_log_iff_exp_lt positive]
    linarith
  · refine ⟨1 - log ‖perturb‖, Or.inl ?_⟩
    change exp _ < ‖perturb‖
    rw [← lt_log_iff_exp_lt (norm_pos_iff.mpr zero)]
    linarith

theorem uniform_connections (order : ℕ) : ∃ tax : ℝ, ∀ perturb row : Readout order,
    ‖perturb‖ ≤ min 1 (exp (-tax)) →
    (∀ root, (characteristic row).IsRoot root → 1 ≤ ‖root‖) →
      Connects (drift perturb) (drift row) tax := by
  obtain ⟨tax, covers⟩ := (family_compact order).elim_directed_cover (covered order)
    (covered_open order) (family_covered order) (covered_mono order).directed_le
  refine ⟨tax, fun perturb row small outside => connects_normalize ?_⟩
  intro first last left right
  obtain ⟨level, allowed, normalized⟩ := normalize_poles outside
  let params : Parameters order := (perturb, level • row, level, first, last)
  have member : params ∈ family order := ⟨mem_closedBall_zero_iff.mpr (le_min_iff.mp small).1,
    normalized, allowed, by simp [params, left], by simp [params, right]⟩
  obtain ⟨time, width, high⟩ := (covers member).resolve_left (le_min_iff.mp small).2.not_gt
  refine ⟨_, _, pulse_runs _ _ allowed time.property width.property, ?_⟩
  rw [mix_drift]
  exact high.le

end Excitation
