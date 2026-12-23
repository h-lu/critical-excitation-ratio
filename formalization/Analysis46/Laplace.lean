module

public import Analysis46.Scale
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {h g : ℝ → ℝ} {a M : ℝ} {z : ℂ}

def lapIntegrand (h : ℝ → ℝ) (z : ℂ) (t : ℝ) := Complex.exp (-z * t) * (h t : ℂ)

theorem lapIntegrand_norm (h : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    ‖lapIntegrand h z t‖ = Real.exp (-z.re * t) * |h t| := by
  simp [lapIntegrand,Complex.norm_exp]

theorem Kernel.lap_int (hh : Kernel h) (hz : 0 < z.re) :
    IntegrableOn (lapIntegrand h z) (Ioi 0) := by
  obtain ⟨M,hM⟩ := hh.2
  have hc : ContinuousOn (lapIntegrand h z) (Ioi 0) :=
    ContinuousOn.mul (by fun_prop)
      (Complex.continuous_ofReal.comp_continuousOn (hh.1.mono Ioi_subset_Ici_self))
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mul_const M).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [lapIntegrand_norm]
  exact mul_le_mul_of_nonneg_left (hM _ (le_of_lt ht)) (Real.exp_pos _).le

theorem laplace_bound (hb : ∀ t ≥ 0, |h t| ≤ M) (hz : 0 < z.re) :
    ‖laplace h z‖ ≤ M / z.re := by
  have le : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖lapIntegrand h z t‖ ≤ Real.exp (-z.re*t) * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [lapIntegrand_norm]
    exact mul_le_mul_of_nonneg_left (hb _ (le_of_lt ht)) (Real.exp_pos _).le
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mul_const M) le).trans_eq ?_)
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos hz)]
  simp [div_eq_mul_inv, mul_comm]

theorem laplace_damp (h : ℝ → ℝ) (a : ℝ) (z : ℂ) :
    laplace (damp a h) z = laplace h (z+a) := by
  unfold laplace damp
  congr 1
  funext t
  rw [Complex.ofReal_mul,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

theorem laplace_dilate (h : ℝ → ℝ) (ha : 0 < a) (z : ℂ) :
    laplace (dilate a h) z = laplace h (z/a) := by
  have eq := integral_comp_mul_left_Ioi' (lapIntegrand h (z/a)) 0 ha
  rw [mul_zero] at eq
  refine Eq.trans ?_ eq
  rw [laplace,← integral_smul]
  congr 1
  funext t
  simp only [lapIntegrand,dilate,Complex.ofReal_mul,Complex.real_smul]
  have nz : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [show -(z / (a:ℂ)) * ((a:ℂ) * t) = -z * t by field_simp]
  ring

theorem Kernel.lap_decay (hh : Kernel h) (hz : 0 < z.re) :
    Tendsto (lapIntegrand h z) atTop (𝓝 0) := by
  obtain ⟨M,b⟩ := hh.2
  have le : Tendsto (fun t => Real.exp (-z.re * t) * M) atTop (𝓝 0) := by
    have large : Tendsto (fun t => -z.re*t) atTop atBot :=
      tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hz) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp large).mul_const M
  refine squeeze_zero_norm' ?_ le
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [lapIntegrand_norm]
  exact mul_le_mul_of_nonneg_left (b _ ht) (Real.exp_pos _).le

theorem laplace_deriv (hh : Kernel h) (hg : Kernel g) (hd : ∀ t, HasDerivAt h (g t) t)
    (hz : 0 < z.re) : z * laplace h z = h 0 + laplace g z := by
  have step (t : ℝ) : HasDerivAt (lapIntegrand h z)
      (lapIntegrand g z t - z * lapIntegrand h z t) t := by
    have d : HasDerivAt (fun x : ℝ => -z * x) (-z) t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul (-z))
    convert d.cexp.mul (hd t).ofReal_comp using 1
    · rfl
    unfold lapIntegrand
    ring
  have i := hh.lap_int hz
  have j := hg.lap_int hz
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => step t)
    (j.sub (i.const_mul z)) (hh.lap_decay hz)
  rw [integral_sub j (i.const_mul z), integral_const_mul,
    show lapIntegrand h z 0 = ↑(h 0) by simp [lapIntegrand]] at eq
  change z * (∫ t in Ioi (0:ℝ), lapIntegrand h z t) =
    ↑(h 0) + (∫ t in Ioi (0:ℝ), lapIntegrand g z t)
  linear_combination -eq

theorem laplace_limit {ι : Type} {p : Filter ι} [p.IsCountablyGenerated]
    {k : ι → ℝ → ℝ} (hz : 0 < z.re)
    (good : ∀ᶠ i in p, Kernel (k i) ∧ ∀ x ≥ 0, |k i x| ≤ M)
    (loc : ∀ x ≥ 0, Tendsto (fun i => k i x) p (𝓝 (h x))) :
    Tendsto (fun i => laplace (k i) z) p (𝓝 (laplace h z)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i => lapIntegrand (k i) z) (f := lapIntegrand h z)
    (fun t => Real.exp (-z.re*t) * M) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).mul_const M) ?_
  · filter_upwards [good] with i hi using (hi.1.lap_int hz).aestronglyMeasurable
  · filter_upwards [good] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [lapIntegrand_norm]
    exact mul_le_mul_of_nonneg_left (hi.2 _ (le_of_lt ht)) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (loc _ (le_of_lt ht))).const_mul _

end Pricing
