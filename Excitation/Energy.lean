module

public import Excitation.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Real
namespace Excitation

variable {order : ℕ} {root ceiling damp : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)}

def energy (response : ℂ → ℂ) : ℝ := circleAverage (fun freq => ‖response freq‖ ^ 2) 0 1

theorem on_rim {response : ℂ → ℂ} (diff : DifferentiableOn ℂ response disk) :
    ContinuousOn response rim := diff.continuousOn.mono sphere_subset_closedBall

theorem average_le {response : ℂ → ℝ} {bound : ℝ} (cont : ContinuousOn response rim)
    (le : ∀ freq ∈ rim, response freq ≤ bound) : circleAverage response 0 1 ≤ bound := by
  refine (circleAverage_mono (cont.circleIntegrable zero_le_one)
    ((continuousOn_const (c := bound)).circleIntegrable zero_le_one) ?_).trans_eq
    (circleAverage_const _ _ _)
  rwa [abs_one]

theorem disk_mean_re {response : ℂ → ℂ} (diff : DifferentiableOn ℂ response disk) :
    circleAverage (fun freq => (response freq).re) 0 1 = (response 0).re := by
  rw [← disk_mean diff]
  exact Complex.reCLM.circleAverage_comp_comm ((on_rim diff).circleIntegrable zero_le_one)

theorem energy_step {prior next : ℂ → ℂ} {value : ℝ}
    (diff : DifferentiableOn ℂ prior disk) (cont : ContinuousOn next rim)
    (init : prior 0 = value)
    (recurrence : ∀ freq ∈ rim, prior freq = value + (damp : ℂ) * freq * next freq) :
    energy prior = value ^ 2 + damp ^ 2 * energy next := by
  have eq : EqOn (fun freq => ‖prior freq‖ ^ 2)
      (fun freq => ((2 * value) • (prior freq).re - value ^ 2) + damp ^ 2 • ‖next freq‖ ^ 2)
      (sphere 0 |(1 : ℝ)|) := by
    rw [abs_one]
    intro freq member
    dsimp only
    have ident : ‖prior freq - value‖ ^ 2 = damp ^ 2 * ‖next freq‖ ^ 2 := by
      rw [recurrence freq member, add_sub_cancel_left, norm_mul, norm_mul, rim_norm member,
        Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at ident
    rw [smul_eq_mul, smul_eq_mul]
    linarith
  have recont : ContinuousOn (fun freq => (prior freq).re) rim :=
    Complex.continuous_re.comp_continuousOn (on_rim diff)
  rw [energy, circleAverage_congr_sphere eq, circleAverage_fun_add, circleAverage_fun_sub,
    circleAverage_fun_smul, circleAverage_const, disk_mean_re diff, init, Complex.ofReal_re,
    circleAverage_fun_smul, smul_eq_mul, smul_eq_mul, energy]
  · ring
  · exact (recont.const_smul (2 * value)).circleIntegrable zero_le_one
  · exact continuousOn_const.circleIntegrable zero_le_one
  · exact ((recont.const_smul (2 * value)).sub
      (continuousOn_const (c := value ^ 2))).circleIntegrable zero_le_one
  · exact ((cont.norm.pow 2).const_smul (damp ^ 2)).circleIntegrable zero_le_one

def kernelAt (factor : ℝ) (freq : ℂ) := (1 - (factor : ℂ) * freq)⁻¹

theorem kernel_diff (hd : damp ∈ Ico (0 : ℝ) 1) : DifferentiableOn ℂ (kernelAt damp) disk := by
  have nonzero (freq : ℂ) (member : freq ∈ disk) : 1 - (damp : ℂ) * freq ≠ 0 := by
    intro zero
    have small := scaled_inside hd member
    rw [← sub_eq_zero.mp zero, norm_one] at small
    exact lt_irrefl _ small
  exact DifferentiableOn.inv (by fun_prop) nonzero

theorem kernel_energy (hd : damp ∈ Ico (0 : ℝ) 1) : energy (kernelAt damp) = 1 / (1 - damp ^ 2) := by
  have step := energy_step (value := 1) (damp := damp) (kernel_diff hd)
    (on_rim (kernel_diff hd)) (by simp [kernelAt]) (fun freq member => by
      have small := scaled_inside hd (sphere_subset_closedBall member)
      have nz : 1 - (damp : ℂ) * freq ≠ 0 := by
        intro eq
        rw [← sub_eq_zero.mp eq, norm_one] at small
        exact lt_irrefl _ small
      rw [kernelAt, Complex.ofReal_one]
      field_simp
      ring)
  have small : damp ^ 2 < 1 := by nlinarith [hd.1, hd.2]
  rw [eq_div_iff (sub_pos.mpr small).ne']
  linarith

theorem Accepts.output_energy (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) (hd : damp ∈ Ico (0 : ℝ) 1) :
    energy (fun freq => outputAt root gain gain (damp * freq)) ≤ 9 / (1 - damp ^ 2) := by
  let rows := runners gain (fixed root gain)
  let family := fun delay (freq : ℂ) => outputAt root gain (rows delay) (damp * freq)
  have diff := fun delay => (good.safe hd).output (rows delay)
  have bounded : BddAbove (range fun delay => energy (family delay)) := by
    refine ⟨(3 / (1 - damp)) ^ 2, ?_⟩
    rintro _ ⟨delay, rfl⟩
    refine average_le ((on_rim (diff delay)).norm.pow 2) ?_
    intro freq member
    have bound := good.orbit_le hc (scaled_inside hd (sphere_subset_closedBall member)) delay
    rw [norm_mul, rim_norm member, Complex.norm_real, Real.norm_of_nonneg hd.1, mul_one] at bound
    exact pow_le_pow_left₀ (norm_nonneg _) bound _
  have step (delay : ℕ) :
      1 * energy (family delay) ≤ 9 + damp ^ 2 * energy (family (delay + 1)) := by
    have sub : family delay 0 = (Excitation.impulse root gain delay : ℂ) := by
      simp [family, rows, runners, Excitation.impulse]
    have recu (freq : ℂ) (member : freq ∈ rim) :
        family delay freq = (Excitation.impulse root gain delay : ℂ) +
        (damp : ℂ) * freq * family (delay + 1) freq := by
      unfold family rows
      rw [runners_succ, outputAt_rec _ (good.safe hd freq (sphere_subset_closedBall member))]
      rfl
    rw [one_mul, energy_step (diff delay) (on_rim (diff (delay + 1))) sub recu]
    have ind := (good.impulse delay).trans (show ceiling + 1 ≤ 3 by linarith)
    have sq := pow_le_pow_left₀ (abs_nonneg _) ind 2
    rw [sq_abs] at sq
    exact add_le_add_left (by linarith) _
  have small : damp ^ 2 < 1 := by nlinarith [hd.1, hd.2]
  simpa [family, rows] using tail_bound bounded (sq_nonneg damp) small step 0

theorem Accepts.energy (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) (hd : damp ∈ Ico (0 : ℝ) 1) :
    Excitation.energy (fun freq => transfer root gain (damp * freq)) ≤ 10 / (1 - damp ^ 2) := by
  have step := energy_step (value := 1) (damp := -damp) (good.safe hd).response
    (on_rim ((good.safe hd).output gain)) (by simp [transfer]) (fun freq member => by
      rw [transfer_eq (good.safe hd freq (sphere_subset_closedBall member)),
        Complex.ofReal_one, Complex.ofReal_neg]
      ring)
  have small : damp ^ 2 < 1 := by nlinarith [hd.1, hd.2]
  rw [step, neg_sq]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (good.output_energy hc hd)
    (sq_nonneg _)) _).trans ?_
  rw [← mul_div_assoc, add_div' _ _ _ (sub_pos.mpr small).ne']
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr small).le
  linarith

end Excitation
