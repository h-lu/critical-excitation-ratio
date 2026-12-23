module

public import Analysis46.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation
variable {U V : ℂ → ℂ} {r M a y : ℝ}

theorem line_half (ha : 0 ≤ a) (y : ℝ) : line a y ∈ half := by simpa [half] using ha

theorem line_norm (a y : ℝ) : |y| ≤ ‖line a y‖ := by
  simpa using Complex.abs_im_le_norm (line a y)

theorem line_zero_norm (y : ℝ) : ‖line 0 y‖ = |y| := by simp [line]

theorem rem_meas (hc : ContinuousOn U half) (ha : 0 ≤ a) :
    Measurable (fun y => rem U (line a y)) := by
  have ml : Measurable (line a) := by unfold line; fun_prop
  have mu : Measurable (fun y => U (line a y)⁻¹) :=
    hc.domRestrict.measurable.comp (ml.inv.subtype_mk (h := fun y => in_half_inv (line_half ha y)))
  exact (mu.sub measurable_const).sub (measurable_const.div (measurable_const.add ml))

theorem Band.line_bound (b : Band U r M) (ha : 0 ≤ a) (bound : ‖U (line a y)⁻¹‖ ≤ M) :
    ‖rem U (line a y)‖ ≤ bandConst r M * (1 + y^2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (norm_nonneg _)).trans
    (b.remainder (line_half ha y) bound)
  rw [← sq_abs y]
  exact pow_le_pow_left₀ (abs_nonneg _) (line_norm _ _) _

theorem Regular.global (hu : Regular U) :
    ∃ r M, Band U r M ∧ ∀ z ∈ half, ‖U z‖ ≤ M := by
  obtain ⟨r,K,b⟩ := hu.band
  obtain ⟨L,h⟩ := hu.bounded
  exact ⟨r,max K L,b.larger b.radius le_rfl (le_max_left ..),fun z hz =>
    (h _ hz).trans (le_max_right ..)⟩

theorem Regular.inc (hu : Regular U) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 0, ∀ y, ‖rem U (line a y)‖ ≤ C * (1+y^2)⁻¹ := by
  obtain ⟨r,M,b,h⟩ := hu.global
  exact ⟨bandConst r M,b.const_pos,fun a ha y =>
    b.line_bound ha (h _ (in_half_inv (line_half ha y)))⟩

theorem Regular.integrable (hu : Regular U) (ha : 0 ≤ a) :
    Integrable (fun y => rem U (line a y)) := by
  obtain ⟨C,_,b⟩ := hu.inc
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (rem_meas hu.continuous ha).aestronglyMeasurable (ae_of_all _ (b a ha))

theorem Regular.edge (hu : Regular U) (hy : y ≠ 0) :
    Tendsto (fun a => rem U (line a y)) (𝓝[>] 0) (𝓝 (rem U (line 0 y))) := by
  have lin : Tendsto (fun a => line a y) (𝓝[>] 0) (𝓝 (line 0 y)) :=
    (show Continuous (fun a => line a y) by unfold line; fun_prop).continuousWithinAt
  have hp := line_half (le_refl 0) y
  have lin' : Tendsto (fun a => (line a y)⁻¹) (𝓝[>] 0) (𝓝[half] (line 0 y)⁻¹) := by
    have nz : line 0 y ≠ 0 := by intro eq; exact hy (by simpa using congrArg Complex.im eq)
    refine tendsto_nhdsWithin_iff.mpr ⟨lin.inv₀ nz,?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha using in_half_inv (line_half (le_of_lt ha) y)
  exact (((hu.continuous _ (in_half_inv hp)).tendsto.comp lin').sub_const _).sub
    (tendsto_const_nhds.div (lin.const_add 1) (one_plus_ne hp))

def errorMass (U V : ℂ → ℂ) (a : ℝ) :=
  ∫ y, ‖rem U (line a y) - rem V (line a y)‖

theorem Regular.edge_mass (hu : Regular U) (hv : Regular V) :
    Tendsto (errorMass U V) (𝓝[>] 0) (𝓝 (errorMass U V 0)) := by
  obtain ⟨C,_,b⟩ := hu.inc
  obtain ⟨D,_,d⟩ := hv.inc
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun a y => ‖rem U (line a y) - rem V (line a y)‖)
    (f := fun y => ‖rem U (line 0 y) - rem V (line 0 y)‖)
    (fun y => (C+D) * (1+y^2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul (C+D)) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact ((hu.integrable (le_of_lt ha)).sub (hv.integrable (le_of_lt ha))).norm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    apply ae_of_all
    intro y
    rw [norm_norm,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (b a (le_of_lt ha) y) (d a (le_of_lt ha) y))
  · have nonzero : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
    filter_upwards [nonzero] with y hy using ((hu.edge hy).sub (hv.edge hy)).norm

end Pricing
