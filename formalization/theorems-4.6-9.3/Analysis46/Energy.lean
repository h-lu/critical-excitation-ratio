module

public import Analysis46.Counting
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
open scoped FourierTransform SchwartzMap ContDiff
variable {f : ℝ → ℂ}

/-- The integral Fourier transform agrees almost everywhere with the Hilbert space isometry. -/
theorem integral_isometry_ae (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) := by
  have con : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq con.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g smooth comp
  have gc : HasCompactSupport (Complex.ofRealCLM ∘ g) := comp.comp_left rfl
  have gs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := gc.toSchwartzMap gs
  have sw : (∫ x, 𝓕 G x • f x) = ∫ x, G x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner G.integrable hf
  calc
    _ = ∫ x, G x • 𝓕 f x := by simp [G]
    _ = ∫ x, 𝓕 G x • f x := sw.symm
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕 G) := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x h using by rw [h]
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) G := by
      rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply]
    _ = _ := by simp [G]

theorem energy_eq (hf : Integrable f) (sq : Integrable (fun x => ‖f x‖^2)) :
    Integrable (fun x => ‖𝓕 f x‖^2) ∧ (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have h₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr sq
  let F := h₂.toLp f
  have m : MemLp (𝓕 f) 2 := (Lp.memLp _).ae_eq (integral_isometry_ae hf h₂).symm
  refine ⟨(memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m,?_⟩
  have lp := Lp.inner_fourier_eq F F
  rw [L2.inner_def,L2.inner_def] at lp
  simp_rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at lp
  rw [integral_ofReal,integral_ofReal] at lp
  calc
    _ = ∫ x, ‖(𝓕 F) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [integral_isometry_ae hf h₂] with x he using by rw [he]
    _ = ∫ x, ‖F x‖^2 := RCLike.ofReal_injective lp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x he using by rw [show F x = f x from he]

variable {h : ℝ → ℝ} {M a : ℝ}

theorem causal_energy (hh : Kernel h) (bound : ∀ t ≥ 0, |h t| ≤ M) (ha : 0 < a) :
    Integrable (fun t => ‖causal a h t‖^2) ∧ (∫ t, ‖causal a h t‖^2) ≤ M^2/a := by
  let major := (Ioi (0:ℝ)).indicator (fun t => exp (-a*t) * M^2)
  have mi : Integrable major :=
    IntegrableOn.integrable_indicator ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const (M^2))
      measurableSet_Ioi
  have ok : Integrable (causal a h) :=
    (hh.lap_int (z := a) ha).integrable_indicator measurableSet_Ioi
  have le (t : ℝ) : ‖causal a h t‖^2 ≤ major t := by
    by_cases ht : t ∈ Ioi (0:ℝ)
    · have p : 0 ≤ t := le_of_lt ht
      rw [causal,indicator_of_mem ht,lapIntegrand_norm,Complex.ofReal_re,mul_pow,
        show major t = _ from indicator_of_mem ht _]
      exact mul_le_mul (by rw [sq]; exact mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) p)))
        (pow_le_pow_left₀ (abs_nonneg _) (bound _ p) _) (by positivity) (exp_pos _).le
    simp [causal,major,ht]
  have i : Integrable (fun t => ‖causal a h t‖^2) := mi.mono' (ok.norm.aestronglyMeasurable.pow 2)
    (ae_of_all _ (fun t => by change ‖‖causal a h t‖^2‖ ≤ _; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le t))
  refine ⟨i,(integral_mono i mi le).trans_eq ?_⟩
  unfold major
  rw [integral_indicator measurableSet_Ioi,integral_mul_const,
    integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp [div_eq_mul_inv,mul_comm]

theorem Kernel.energy (hh : Kernel h) :
    ∃ K : ℝ, 0 < K ∧ ∀ a > (0:ℝ), Integrable (fun y => ‖laplace h (line a y)‖^2) ∧
      (∫ y, ‖laplace h (line a y)‖^2) ≤ K/a := by
  obtain ⟨M,b⟩ := hh.2
  refine ⟨2*π*(M^2+1),by positivity,fun a ha => ?_⟩
  have ok : Integrable (causal a h) :=
    (hh.lap_int (z := a) ha).integrable_indicator measurableSet_Ioi
  obtain ⟨sq,le⟩ := causal_energy hh b ha
  obtain ⟨di,eq⟩ := energy_eq ok sq
  have p := pi_pos
  have e : (fun y => ‖laplace h (line a y)‖^2) =
      (fun y => ‖𝓕 (causal a h) ((2*π)⁻¹*y)‖^2) := by
    ext y
    rw [causal_fourier,mul_inv_cancel_left₀ (by positivity)]
  rw [e]
  refine ⟨di.comp_mul_left' (by positivity),?_⟩
  rw [Measure.integral_comp_mul_left (fun y => ‖𝓕 (causal a h) y‖^2),
    inv_inv,abs_of_pos (by positivity : 0 < 2*π),smul_eq_mul,eq,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le.trans (div_le_div_of_nonneg_right (by linarith) ha.le))
    (by positivity)

end Pricing
