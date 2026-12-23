module

public import Analysis46.Edge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {U V W : ℂ → ℂ} {h g : ℝ → ℝ} {a t : ℝ} {z : ℂ}

theorem Kernel.real_lap (hh : Kernel h) (ha : 0 < a) : (laplace h a).im = 0 := by
  change Complex.imCLM (∫ t in Ioi (0:ℝ), lapIntegrand h a t) = _
  rw [← Complex.imCLM.integral_comp_comm (hh.lap_int (z := a) ha)]
  simp [lapIntegrand,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp]

theorem Tracks.real (tr : Tracks U h) (ha : 0 < a) : (U a).im = 0 := by
  have eq := tr.2 ↑(a⁻¹) (inv_pos.mpr ha)
  rw [Complex.ofReal_inv,inv_inv] at eq
  rw [← eq,← Complex.ofReal_inv, Complex.sub_im,Complex.one_im,tr.1.real_lap (inv_pos.mpr ha),
    sub_zero]

theorem Tracks.deriv_real (tr : Tracks U h) (hu : Regular U) :
    ((deriv U 0).re : ℂ) = deriv U 0 := by
  obtain ⟨r,M,b⟩ := hu.band
  have hd : HasDerivAt U (deriv U 0) 0 :=
    (b.diff.differentiableAt (Metric.ball_mem_nhds _ b.radius)).hasDerivAt
  have d : HasDerivAt (fun t : ℝ => U t) (deriv U 0) 0 := by
    apply HasDerivAt.comp_ofReal
    rwa [Complex.ofReal_zero]
  have lim := Complex.continuous_im.continuousAt.tendsto.comp d.tendsto_slope_zero_right
  have eq : (deriv U 0).im = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [b.zero, Complex.real_smul, tr.real (show 0 < x from hx)]
  simpa [eq] using Complex.re_add_im (deriv U 0)

def correction (U : ℂ → ℂ) (h : ℝ → ℝ) := h - damp 1 (fun _ => -(deriv U 0).re)

theorem const_kernel (c : ℝ) : Kernel (fun _ => c) :=
  ⟨continuousOn_const, |c|, fun _ _ => le_rfl⟩

theorem corr_kernel (hh : Kernel h) (U : ℂ → ℂ) : Kernel (correction U h) :=
  hh.sub ((const_kernel _).damp zero_le_one)

theorem Tracks.correction_lap (tr : Tracks U h) (hu : Regular U) (hz : 0 < z.re) :
    laplace (correction U h) z = -rem U z := by
  rw [correction,laplace_sub tr.1 ((const_kernel _).damp zero_le_one) hz,
    laplace_damp,rem,← tr.2 z hz]
  have eq (c : ℝ) : laplace (fun _ => c) (z + (↑(1:ℝ) : ℂ)) = (c:ℂ) / (1+z) := by
    rw [laplace, integral_mul_const, integral_exp_mul_complex_Ioi
      (show (-(z+(↑(1:ℝ) : ℂ))).re < 0 by simp; linarith)]
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq]
    rw [add_comm z]
    ring
  rw [eq,Complex.ofReal_neg,tr.deriv_real hu, neg_div]
  ring

/-- The explicit uniform error bound, including the subtracted first coefficient. -/
def tube (U V : ℂ → ℂ) := ‖deriv U 0 - deriv V 0‖ + (2 * π)⁻¹ * errorMass U V 0

theorem tube_nonneg (U V : ℂ → ℂ) : 0 ≤ tube U V := by
  have b : 0 ≤ errorMass U V 0 := integral_nonneg fun _ => norm_nonneg _
  unfold tube
  positivity

theorem tube_symm (U V : ℂ → ℂ) : tube U V = tube V U := by
  unfold tube errorMass
  simp only [norm_sub_rev (deriv U 0),norm_sub_rev (rem U _)]

theorem tube_triangle (hu : Regular U) (hv : Regular V) (hw : Regular W) :
    tube U W ≤ tube U V + tube V W := by
  have second : errorMass U W 0 ≤ errorMass U V 0 + errorMass V W 0 := by
    have a := hu.integrable (le_refl 0)
    have b := hv.integrable (le_refl 0)
    have c := hw.integrable (le_refl 0)
    unfold errorMass
    erw [← integral_add (a.sub b).norm (b.sub c).norm]
    exact integral_mono (a.sub c).norm ((a.sub b).norm.add (b.sub c).norm)
      (fun y => norm_sub_le_norm_sub_add_norm_sub _ _ _)
  unfold tube
  rw [add_add_add_comm,← mul_add]
  exact add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    (mul_le_mul_of_nonneg_left second (by positivity))

theorem Tracks.bound (tr : Tracks U h) (tr' : Tracks V g)
    (hu : Regular U) (hv : Regular V) (ht : 0 ≤ t) : |h t - g t| ≤ tube U V := by
  have first := corr_kernel tr.1 U
  have second := corr_kernel tr'.1 V
  have le : |(correction U h - correction V g) t| ≤ (2*π)⁻¹ * errorMass U V 0 := by
    have lim : Tendsto (fun x => (2*π)⁻¹ * x) (𝓝[>] (errorMass U V 0))
        (𝓝 ((2*π)⁻¹ * errorMass U V 0)) := (continuous_const.mul continuous_id).continuousWithinAt
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    refine (first.sub second).inversion_bound ?_ t ht
    filter_upwards [self_mem_nhdsWithin, (hu.edge_mass hv).eventually (gt_mem_nhds hK)]
      with a ha small
    have eq : (fun y => laplace (correction U h - correction V g) (line a y)) =
        fun y => -(rem U (line a y) - rem V (line a y)) := by
      funext y
      have hp : 0 < (line a y).re := by rw [line_re]; exact ha
      rw [laplace_sub first second hp, tr.correction_lap hu hp,tr'.correction_lap hv hp]
      abel
    refine ⟨eq.symm ▸ ((hu.integrable (le_of_lt ha)).sub (hv.integrable (le_of_lt ha))).neg,?_⟩
    simp_rw [show ∀ y, laplace (correction U h - correction V g) (line a y) =
      -(rem U (line a y) - rem V (line a y)) from fun y => congrFun eq y,norm_neg]
    exact (le_of_lt small)
  have aux : h t - g t = -exp (-t) * ((deriv U 0).re - (deriv V 0).re) +
      (correction U h - correction V g) t := by
    simp [correction,damp]; ring
  rw [aux]
  refine (abs_add_le _ _).trans (add_le_add ?_ le)
  rw [abs_mul,abs_neg,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans (Complex.abs_re_le_norm (deriv U 0 - deriv V 0))

end Pricing
