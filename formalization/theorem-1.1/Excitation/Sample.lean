module

public import Excitation.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Real
namespace Excitation

variable {order target : ℕ} {root newRoot ceiling damp : ℝ} {gain : Readout order}
  {newGain : Readout target} {measure : Gauge (Chain order)}

abbrev rim := sphere (0 : ℂ) 1
abbrev disk := closedBall (0 : ℂ) 1

def Safe (root : ℝ) (gain : Readout order) (damp : ℝ) : Prop :=
  ∀ freq ∈ disk, denom root gain (damp * freq) ≠ 0

def sample (response : ℂ → ℂ) (degree : ℕ) : ℂ :=
  circleAverage (fun freq => freq⁻¹ ^ degree * response freq) 0 1

theorem rim_norm {freq : ℂ} (member : freq ∈ rim) : ‖freq‖ = 1 := mem_sphere_zero_iff_norm.mp member

theorem rim_nz {freq : ℂ} (member : freq ∈ rim) : freq ≠ 0 :=
  norm_pos_iff.mp ((rim_norm member).symm ▸ zero_lt_one : (0 : ℝ) < ‖freq‖)

theorem scaled_inside (hd : damp ∈ Ico (0 : ℝ) 1) {freq : ℂ} (member : freq ∈ disk) :
    ‖(damp : ℂ) * freq‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.1]
  exact (mul_le_of_le_one_right hd.1 (mem_closedBall_zero_iff.mp member)).trans_lt hd.2

theorem Accepts.safe (good : Accepts root ceiling gain measure) (hd : damp ∈ Ico (0 : ℝ) 1) :
    Safe root gain damp := fun _ member => good.den_ne (scaled_inside hd member)

theorem Safe.output (safe : Safe root gain damp) (row : Readout order) :
    DifferentiableOn ℂ (fun freq => outputAt root gain row (damp * freq)) disk := by
  have diff : Differentiable ℂ (fun freq : ℂ => (damp : ℂ) * freq) := by fun_prop
  exact ((diff_liftRow root row).comp diff).differentiableOn.div
    ((diff_denom root gain).comp diff).differentiableOn safe

theorem Safe.response (safe : Safe root gain damp) :
    DifferentiableOn ℂ (fun freq => transfer root gain (damp * freq)) disk := by
  have diff : Differentiable ℂ (fun freq : ℂ => (damp : ℂ) * freq) := by fun_prop
  have num : Differentiable ℂ (fun freq : ℂ =>
      (1 - (root : ℂ) * ((damp : ℂ) * freq)) ^ (order + 1)) := by fun_prop
  exact num.differentiableOn.div ((diff_denom root gain).comp diff).differentiableOn safe

theorem disk_mean {response : ℂ → ℂ} (diff : DifferentiableOn ℂ response disk) :
    circleAverage response 0 1 = response 0 := by
  apply DiffContOnCl.circleAverage
  apply DifferentiableOn.diffContOnCl
  rw [abs_one, closure_ball _ one_ne_zero]
  exact diff

theorem invpow_cont (degree : ℕ) : ContinuousOn (fun freq : ℂ => freq⁻¹ ^ degree) rim :=
  (continuousOn_id.inv₀ (fun _ member => rim_nz member)).pow degree

theorem invpow_mean (degree : ℕ) :
    circleAverage (fun freq : ℂ => freq⁻¹ ^ (degree + 1)) 0 1 = 0 := by
  rw [circleAverage_zero_one_congr_inv (f := fun freq : ℂ => freq ^ (degree + 1))]
  rw [disk_mean (by fun_prop)]
  simp

theorem sample_succ {prior next : ℂ → ℂ} {value scale : ℂ}
    (cont : ContinuousOn next rim)
    (recurrence : ∀ freq ∈ rim, prior freq = value + scale * freq * next freq)
    (degree : ℕ) : sample prior (degree + 1) = scale * sample next degree := by
  have piece : EqOn (fun freq : ℂ => freq⁻¹ ^ (degree + 1) * prior freq)
      (fun freq => value • (freq⁻¹ ^ (degree + 1)) + scale • (freq⁻¹ ^ degree * next freq))
      (sphere 0 |(1 : ℝ)|) := by
    rw [abs_one]
    intro freq member
    dsimp only
    rw [recurrence freq member, smul_eq_mul, smul_eq_mul, pow_succ]
    have nz := rim_nz member
    field_simp
  rw [sample, circleAverage_congr_sphere piece, circleAverage_fun_add,
    circleAverage_fun_smul, circleAverage_fun_smul, invpow_mean, smul_zero, zero_add]
  · rfl
  · exact ((invpow_cont (degree + 1)).circleIntegrable zero_le_one).const_smul (a := value)
  · exact (((invpow_cont degree).mul cont).circleIntegrable zero_le_one).const_smul (a := scale)

theorem Safe.output_sample (safe : Safe root gain damp) (degree : ℕ) (row : Readout order) :
    sample (fun freq => outputAt root gain row (damp * freq)) degree =
    (damp : ℂ) ^ degree * (row ((fixed root gain ^ degree) (actuator order)) : ℂ) := by
  induction degree generalizing row with
  | zero =>
    simp [sample, disk_mean (safe.output row)]
  | succ degree ih =>
    rw [sample_succ (value := (row (actuator order) : ℂ)) (scale := (damp : ℂ))
      (((safe.output (row.comp (fixed root gain))).continuousOn).mono sphere_subset_closedBall)
      (fun freq member => outputAt_rec row (safe freq (sphere_subset_closedBall member))), ih]
    simp only [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    ring

theorem Safe.transfer_sample (safe : Safe root gain damp) (delay : ℕ) :
    sample (fun freq => transfer root gain (damp * freq)) (delay + 1) =
      -((damp : ℂ) ^ (delay + 1) * impulse root gain delay) := by
  have step (freq : ℂ) (member : freq ∈ rim) :
      transfer root gain (damp * freq) = 1 + (-(damp : ℂ)) * freq *
        outputAt root gain gain (damp * freq) := by
    rw [transfer_eq (safe freq (sphere_subset_closedBall member))]
    ring
  rw [sample_succ ((safe.output gain).continuousOn.mono sphere_subset_closedBall) step,
    safe.output_sample, pow_succ, impulse]
  ring

theorem sample_lipschitz {left right : ℂ → ℂ}
    (hl : ContinuousOn left rim) (hr : ContinuousOn right rim) (degree : ℕ) :
    ‖sample left degree - sample right degree‖ ≤
      circleAverage (fun freq => ‖left freq - right freq‖) 0 1 := by
  rw [sample, sample, ← circleAverage_fun_sub]
  rotate_left
  · exact ((invpow_cont degree).mul hl).circleIntegrable zero_le_one
  · exact ((invpow_cont degree).mul hr).circleIntegrable zero_le_one
  refine norm_circleAverage_le_circleAverage_norm.trans_eq (circleAverage_congr_sphere ?_)
  rw [abs_one]
  intro freq member
  dsimp only
  rw [← mul_sub, norm_mul, norm_pow, norm_inv, rim_norm member, inv_one, one_pow, one_mul]

theorem Safe.impulse_error (safe : Safe root gain damp) (other : Safe newRoot newGain 1)
    (delay : ℕ) :
    |impulse newRoot newGain delay - damp ^ (delay + 1) * impulse root gain delay| ≤
      circleAverage (fun freq => ‖transfer newRoot newGain freq -
        transfer root gain (damp * freq)‖) 0 1 := by
  have bound := sample_lipschitz (other.response.continuousOn.mono sphere_subset_closedBall)
    (safe.response.continuousOn.mono sphere_subset_closedBall) (delay + 1)
  rw [other.transfer_sample, safe.transfer_sample, neg_sub_neg, norm_sub_rev] at bound
  simpa only [Complex.ofReal_one, one_pow, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using bound

end Excitation
