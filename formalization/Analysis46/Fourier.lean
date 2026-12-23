module

public import Analysis46.Laplace
public import Analysis46.ResponseLimit
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped FourierTransform
open Real

variable {h g : ℝ → ℝ} {t a K : ℝ} {z : ℂ}

def line (a y : ℝ) : ℂ := a + (y : ℂ) * Complex.I

@[simp] theorem line_re (a y : ℝ) : (line a y).re = a := by simp [line]
@[simp] theorem line_im (a y : ℝ) : (line a y).im = y := by simp [line]

theorem Kernel.sub (hh : Kernel h) (hg : Kernel g) : Kernel (h-g) := by
  obtain ⟨A,b⟩ := hh.2
  obtain ⟨B,d⟩ := hg.2
  exact ⟨hh.1.sub hg.1,A+B,fun i hi => (abs_sub _ _).trans (add_le_add (b i hi) (d i hi))⟩

theorem laplace_sub (hh : Kernel h) (hg : Kernel g) (hz : 0 < z.re) :
    laplace (h-g) z = laplace h z - laplace g z := by
  rw [← show (∫ t in Ioi (0:ℝ), lapIntegrand h z t - lapIntegrand g z t) =
    laplace h z - laplace g z from integral_sub (hh.lap_int hz) (hg.lap_int hz)]
  simp only [laplace,lapIntegrand,Pi.sub_apply,Complex.ofReal_sub,mul_sub]

def causal (a : ℝ) (h : ℝ → ℝ) := (Ioi (0:ℝ)).indicator (lapIntegrand h a)

theorem causal_fourier (a : ℝ) (h : ℝ → ℝ) (y : ℝ) :
    𝓕 (causal a h) y = laplace h (line a (2 * π * y)) := by
  rw [fourier_eq',laplace,← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases ht : t ∈ Ioi (0:ℝ)
  · simp only [causal,indicator_of_mem ht,lapIntegrand,smul_eq_mul,inner_apply,
      ← mul_assoc,← Complex.exp_add, line]
    push_cast
    ring_nf
  simp [causal,ht]

theorem Kernel.inversion (hh : Kernel h) (ha : 0 < a) (ht : 0 < t)
    (hi : Integrable (fun y => laplace h (line a y))) :
    exp (-a*t) * |h t| ≤ (2 * π)⁻¹ * ∫ y, ‖laplace h (line a y)‖ := by
  have hi' : Integrable (𝓕 (causal a h)) := by
    simp_rw [show 𝓕 (causal a h) = fun y => laplace h (line a (2 * π * y))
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
  have b := (norm_fourier_le_integral_norm (𝓕 (causal a h)) (-t))
  change 𝓕 (𝓕 (causal a h)) (-t) = causal a h t at inv
  rw [inv, show causal a h t = lapIntegrand h a t from indicator_of_mem
    (show t ∈ Ioi 0 from ht) _,lapIntegrand_norm,
    Complex.ofReal_re] at b
  simp_rw [causal_fourier] at b
  rw [Measure.integral_comp_mul_left (fun y => ‖laplace h (line a y)‖),
    abs_of_pos (by positivity : 0 < (2*π)⁻¹),smul_eq_mul] at b
  exact b

theorem Kernel.inversion_bound (hh : Kernel h)
    (hi : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (fun y => laplace h (line a y)) ∧
      (∫ y, ‖laplace h (line a y)‖) ≤ K) :
    ∀ t ≥ 0, |h t| ≤ (2 * π)⁻¹ * K := by
  have b (t : ℝ) (ht : 0 < t) : |h t| ≤ (2 * π)⁻¹ * K := by
    have hc : Continuous (fun a => exp (-a*t) * |h t|) := by fun_prop
    have lim : Tendsto (fun a => exp (-a*t) * |h t|) (𝓝[>] 0) (𝓝 |h t|) := by
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    refine le_of_tendsto lim ?_
    filter_upwards [hi, self_mem_nhdsWithin] with a hia ha
    exact (hh.inversion ha ht hia.1).trans (mul_le_mul_of_nonneg_left hia.2 (by positivity))
  intro t ht
  rcases ht.eq_or_lt with rfl | lt
  · have lim : Tendsto h (𝓝[>] (0:ℝ)) (𝓝 (h 0)) :=
      (hh.1 _ le_rfl).mono Ioi_subset_Ici_self
    exact le_of_tendsto lim.abs (eventually_mem_nhdsWithin.mono fun t ht => b t ht)
  exact b t lt

theorem laplace_unique (hh : Kernel h) (hg : Kernel g)
    (eq : ∀ z : ℂ, 0 < z.re → laplace h z = laplace g z) : EqOn h g (Ici 0) := by
  have le := (hh.sub hg).inversion_bound (K := 0) (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ze : (fun y => laplace (h-g) (line a y)) = fun _ => 0 := by
      funext y
      have pos : 0 < (line a y).re := by rw [line_re]; exact ha
      rw [laplace_sub hh hg pos,eq _ pos,sub_self]
    rw [ze]
    simp [show ∀ y, laplace (h-g) (line a y) = 0 from fun y => congrFun ze y])
  intro t ht
  simpa [sub_eq_zero] using le t ht

theorem Inverse.unique {f : ℂ → ℂ} (h₁ : Inverse f h) (h₂ : Inverse f g) :
    EqOn h g (Ici 0) :=
  laplace_unique h₁.1 h₂.1 fun z hz =>
    sub_right_injective ((h₁.2 z hz).trans (h₂.2 z hz).symm)

theorem Shifted.unique {f : ℂ → ℂ} (h₁ : Shifted f a h) (h₂ : Shifted f a g) :
    EqOn h g (Ici 0) :=
  laplace_unique h₁.1 h₂.1 fun z hz =>
    sub_right_injective ((h₁.2 z hz).trans (h₂.2 z hz).symm)

theorem Shifted.cost_eq {f : ℂ → ℂ} (h₁ : Shifted f a h) : shiftedCost f a = cost h := by
  have eq : {c | ∃ g, Shifted f a g ∧ c = cost g} = {cost h} := by
    ext c
    constructor
    · rintro ⟨g,h₂,rfl⟩
      exact cost_congr h₂.1 h₁.1 (h₂.unique h₁)
    · rintro (rfl : c = cost h)
      exact ⟨h,h₁,rfl⟩
  rw [shiftedCost,eq,csInf_singleton]

end Pricing
