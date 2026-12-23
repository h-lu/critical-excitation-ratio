module

public import Analysis46.TrialExtension
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Pricing

open Real
open scoped FourierTransform

variable {a b t : ℝ} {h : ℝ → ℝ} {U F : ℂ → ℂ} {E : Finset ℕ} {L : List Block}

/-- The angular frequency convention used in (4.2). -/
def invertLine (D : ℝ → ℂ) (t : ℝ) :=
  ((2 * π)⁻¹ : ℝ) • ∫ y : ℝ, Complex.exp (↑(y*t) * Complex.I) * D y

theorem invertLine_fourier (D : ℝ → ℂ) (t : ℝ) :
    invertLine D t = 𝓕 (fun y => D (2*π*y)) (-t) := by
  rw [fourier_eq',invertLine,← abs_of_pos (by positivity : 0 < (2 * π)⁻¹),
    ← Measure.integral_comp_mul_left (fun y : ℝ => Complex.exp (↑(y*t) * Complex.I) * D y)]
  congr 1
  funext y
  simp only [smul_eq_mul,inner_apply]
  ring_nf

theorem invertLine_cont {D : ℝ → ℂ} (hd : Integrable D) : Continuous (invertLine D) := by
  have h : Continuous (𝓕 (fun y => D (2 * π * y))) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar (innerSL ℝ).continuous₂
      (hd.comp_mul_left' (by positivity))
  exact (show invertLine D = fun t => 𝓕 (fun y => D (2*π*y)) (-t) from
    funext (invertLine_fourier D)) ▸ h.comp continuous_neg

theorem invertLine_decay (D : ℝ → ℂ) : Tendsto (invertLine D) atTop (𝓝 0) := by
  rw [show invertLine D = fun t => 𝓕 (fun y => D (2*π*y)) (-t) from funext (invertLine_fourier D)]
  exact (zero_at_infty_fourier _).comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

theorem Kernel.line_identity (hh : Kernel h) (ha : 0 < a) (ht : 0 < t)
    (hi : Integrable (fun y => laplace h (line a y))) :
    invertLine (fun y => laplace h (line a y)) t = lapIntegrand h a t := by
  have hi' : Integrable (𝓕 (causal a h)) := by
    rw [show 𝓕 (causal a h) = fun y => laplace h (line a (2 * π * y))
      from funext (causal_fourier a h)]
    exact hi.comp_mul_left' (by positivity)
  have hc : ContinuousAt (causal a h) t := by
    have hct := (continuousWithinAt_iff_continuousAt (Ici_mem_nhds ht)).mp
      (hh.1 t (le_of_lt ht))
    have cont : ContinuousAt (lapIntegrand h a) t := by unfold lapIntegrand; fun_prop
    apply cont.congr
    filter_upwards [lt_mem_nhds ht] with x hx
    exact (indicator_of_mem (show x ∈ Ioi 0 from hx) _).symm
  have ok := (hh.lap_int (z := a) ha).integrable_indicator measurableSet_Ioi
  have inv := ok.fourierInv_fourier_eq hi' hc
  rw [fourierInv_eq_fourier_neg] at inv
  change 𝓕 (𝓕 (causal a h)) (-t) = causal a h t at inv
  rw [invertLine_fourier, ← show 𝓕 (causal a h) = fun y => laplace h (line a (2 * π * y))
      from funext (causal_fourier a h), inv]
  exact indicator_of_mem (show t ∈ Ioi 0 from ht) _

theorem Regular.invertLine_limit (hu : Regular U) (t : ℝ) :
    Tendsto (fun a => invertLine (fun y => -rem U (line a y)) t)
      (𝓝[>] 0) (𝓝 (invertLine (fun y => -rem U (line 0 y)) t)) := by
  obtain ⟨C,_,b⟩ := hu.inc
  unfold invertLine
  apply Tendsto.const_smul
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun a y => Complex.exp (↑(y*t) * Complex.I) * -rem U (line a y))
    (f := fun y => Complex.exp (↑(y*t) * Complex.I) * -rem U (line 0 y))
    (fun y => C * (1+y^2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (show Continuous (fun y : ℝ => Complex.exp (↑(y*t) * Complex.I)) by
      fun_prop).aestronglyMeasurable.mul (hu.integrable (le_of_lt ha)).neg.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    apply ae_of_all
    intro y
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_neg]
    exact b a (le_of_lt ha) y
  · have nz : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with y hy using (hu.edge hy).neg.const_mul _

theorem Tracks.invert_line (tr : Tracks U h) (hu : Regular U) (ht : 0 < t) :
    (correction U h t : ℂ) = invertLine (fun y => -rem U (line 0 y)) t := by
  have lim : Tendsto (fun a : ℝ => lapIntegrand (correction U h) a t)
      (𝓝[>] 0) (𝓝 (correction U h t : ℂ)) := by
    have hc : Continuous (fun a : ℝ => lapIntegrand (correction U h) a t) := by
      unfold lapIntegrand
      fun_prop
    simpa [lapIntegrand] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine tendsto_nhds_unique_of_eventuallyEq lim (hu.invertLine_limit t) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have eq : (fun y => laplace (correction U h) (line a y)) =
      fun y => -rem U (line a y) := by
    funext y
    exact tr.correction_lap hu (by rw [line_re]; exact ha)
  rw [← eq]
  exact ((corr_kernel tr.1 U).line_identity ha ht (eq.symm ▸ (hu.integrable (le_of_lt ha)).neg)).symm

theorem Tracks.inversion (tr : Tracks U h) (hu : Regular U) (ht : 0 ≤ t) :
    (h t : ℂ) = -deriv U 0 * Complex.exp (-(t : ℂ)) +
      invertLine (fun y => -rem U (line 0 y)) t := by
  have eq : (correction U h t : ℂ) = invertLine (fun y => -rem U (line 0 y)) t := by
    rcases ht.eq_or_lt with rfl | pos
    · have l : Tendsto (fun t => (correction U h t : ℂ)) (𝓝[>] 0) (𝓝 (correction U h 0 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (((corr_kernel tr.1 U).1 0 le_rfl).mono Ioi_subset_Ici_self).tendsto
      have r := (invertLine_cont (hu.integrable (a := 0) le_rfl).neg).continuousWithinAt
        (x := 0) (s := Ioi 0)
      exact tendsto_nhds_unique_of_eventuallyEq l r.tendsto
        (eventually_mem_nhdsWithin.mono fun t ht => tr.invert_line hu ht)
    exact tr.invert_line hu pos
  rw [← eq]
  simp only [correction,Pi.sub_apply,damp,neg_mul,one_mul,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_exp,tr.deriv_real hu]
  ring

theorem Tracks.decay (tr : Tracks U h) (hu : Regular U) : Tendsto h atTop (𝓝 0) := by
  have lim : Tendsto (fun t : ℝ => (h t : ℂ)) atTop (𝓝 0) := by
    have d := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_exp_neg_atTop_nhds_zero).const_mul (-deriv U 0)
    have c := d.add (invertLine_decay (fun y => -rem U (line 0 y)))
    simp only [Complex.ofReal_zero,mul_zero,zero_add,Function.comp_def,Complex.ofReal_exp,
      Complex.ofReal_neg] at c
    exact c.congr' ((eventually_ge_atTop 0).mono fun t ht => (tr.inversion hu ht).symm)
  simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp lim

theorem IsTrial.zero (v : IsTrial a b E L F) (d : Data a b E L) : F 0 = 1 := by
  have ph : (0 : ℂ) ∈ half := by simp [half]
  obtain ⟨_,_,q⟩ := d.regular.band
  rw [v.value d ph,← inv_inv (trial a b E L 0), ← d.source_eq ph,q.zero,inv_one]

theorem IsTrial.regular (v : IsTrial a b E L F) (d : Data a b E L) : Regular F⁻¹ := by
  apply of_origin (Origin.const _ (v.zero d) v.1).inv
  · apply v.1.continuous.continuousOn.inv₀
    intro z hz
    rw [v.value d hz]
    exact d.trial_ne hz
  obtain ⟨M,hm⟩ := d.regular.bounded
  exact ⟨M,fun z hz => by rw [v.value d hz,← d.source_eq hz]; exact hm z hz⟩

theorem IsTrial.inversion (v : IsTrial a b E L F) (d : Data a b E L) (inv : Inverse F h) :
    FromFormula F h ∧ Integrable (boundary F) ∧ Tendsto h atTop (𝓝 0) := by
  have tr : Tracks F⁻¹ h := inv
  have reg := v.regular d
  have slope : deriv F⁻¹ 0 = -deriv F 0 := by
    rw [deriv_inv'' (v.1 0) (by simp [v.zero d]),v.zero d,one_pow,div_one]
  have eq : boundary F = fun y => -rem F⁻¹ (line 0 y) := by
    funext y
    simp only [boundary,rem,Pi.inv_apply,line,Complex.ofReal_zero,zero_add,slope]
    ring
  refine ⟨fun t ht => ?_,eq.symm ▸ (reg.integrable (a := 0) le_rfl).neg,tr.decay reg⟩
  rw [eq,tr.inversion reg ht,slope,neg_neg]
  rfl

theorem IsTrial.formula_iff (v : IsTrial a b E L F) (d : Data a b E L) :
    FromFormula F h ↔ Inverse F h := by
  refine ⟨fun i => ?_,fun r => (v.inversion d r).1⟩
  obtain ⟨g,t⟩ := d.kernel
  have inv := (v.inverse_iff d).mpr (d.tracks.mp t)
  have p := v.inversion d inv
  have eq : EqOn h g (Ici 0) := fun x hx =>
    Complex.ofReal_injective ((i _ hx).trans (p.1 _ hx).symm)
  obtain ⟨M,bound⟩ := inv.1.2
  refine ⟨⟨inv.1.1.congr eq, M, fun x hx => (eq hx).symm ▸ bound x hx⟩,fun z hz => ?_⟩
  rw [← inv.2 z hz]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [eq (show x ∈ Ici 0 from le_of_lt hx)]

end Pricing
