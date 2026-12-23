module

public import Analysis46.Tube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {U : ℂ → ℂ} {r M : ℝ} {ι : Type} {p : Filter ι} {G : ι → ℂ → ℂ}

theorem Band.quotient (b : Band U r M) {x : ℝ} (hx : 0 < x) (small : x < r) :
    dist ((U x - 1) / (x:ℂ)) (deriv U 0) ≤ (2*(M+1)/r^2) * x := by
  have nx : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.le]
  have nz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [dist_eq_norm,div_sub' nz,norm_div,nx,div_le_iff₀ hx, mul_assoc _ x x,← sq]
  rw [mul_comm (x:ℂ)]
  simpa only [nx] using b.quadratic (nx.trans_lt small)

theorem band_deriv_limit (b : Band U r M) (good : ∀ᶠ i in p, Band (G i) r M)
    (point : ∀ z ∈ half, Tendsto (fun i => G i z) p (𝓝 (U z))) :
    Tendsto (fun i => deriv (G i) 0) p (𝓝 (deriv U 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let C := 2*(M+1)/r^2
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), x < r ∧ 2 * (C*x) < ε / 2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (eventually_lt_nhds b.radius).and
      ((show Continuous (fun x => 2 * (C*x)) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos he)))
  obtain ⟨x,⟨xr,xe⟩,hx⟩ := (small.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from
    self_mem_nhdsWithin)).exists
  have limit := ((point x (show 0 ≤ (x:ℂ).re from hx.le)).sub_const 1).div_const (x:ℂ)
  filter_upwards [good,Metric.tendsto_nhds.mp limit _ (half_pos he)] with i hi le
  refine (dist_triangle4 _ ((G i x - 1) / (x:ℂ)) ((U x - 1) / (x:ℂ)) _).trans_lt ?_
  linarith [(dist_comm _ _).trans_le (hi.quotient hx xr), b.quotient hx xr]

theorem tube_limit_aux [p.IsCountablyGenerated] (hu : Regular U) (b : Band U r M)
    (ub : ∀ z : ℂ, z.re = 0 → ‖U z‖ ≤ M)
    (good : ∀ᶠ i in p, Regular (G i) ∧ Band (G i) r M ∧ ∀ z : ℂ, z.re = 0 → ‖G i z‖ ≤ M)
    (point : ∀ z ∈ half, Tendsto (fun i => G i z) p (𝓝 (U z))) :
    Tendsto (fun i => tube (G i) U) p (𝓝 0) := by
  have slope := band_deriv_limit b (good.mono fun _ hi => hi.2.1) point
  have rems (y : ℝ) : Tendsto (fun i => rem (G i) (line 0 y)) p (𝓝 (rem U (line 0 y))) :=
    ((point _ (in_half_inv (line_half le_rfl y))).sub_const _).sub (slope.div_const _)
  have mass : Tendsto (fun i => errorMass (G i) U 0) p (𝓝 (∫ _y : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun i y => ‖rem (G i) (line 0 y) - rem U (line 0 y)‖) (f := fun _ => 0)
      (fun y => (bandConst r M + bandConst r M) * (1+y^2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul _) ?_
    · filter_upwards [good] with i hi
      exact ((hi.1.integrable le_rfl).sub (hu.integrable le_rfl)).norm.aestronglyMeasurable
    · filter_upwards [good] with i hi
      apply ae_of_all
      intro y
      rw [norm_norm,add_mul]
      have eq : (line 0 y)⁻¹.re = 0 := by simp [Complex.inv_re]
      exact (norm_sub_le _ _).trans (add_le_add
        (hi.2.1.line_bound le_rfl (hi.2.2 _ eq)) (b.line_bound le_rfl (ub _ eq)))
    · exact ae_of_all _ fun y => tendsto_iff_norm_sub_tendsto_zero.mp (rems y)
  rw [integral_zero] at mass
  simpa only [tube,mul_zero,add_zero] using
    (tendsto_iff_norm_sub_tendsto_zero.mp slope).add (mass.const_mul (2*π)⁻¹)

theorem tube_limit [p.IsCountablyGenerated] (hu : Regular U)
    (good : ∀ᶠ i in p, Regular (G i))
    (bands : ∃ r M, ∀ᶠ i in p, Band (G i) r M)
    (edge : ∃ K, ∀ᶠ i in p, ∀ z : ℂ, z.re = 0 → ‖G i z‖ ≤ K)
    (point : ∀ z ∈ half, Tendsto (fun i => G i z) p (𝓝 (U z))) :
    Tendsto (fun i => tube (G i) U) p (𝓝 0) := by
  rcases eq_or_neBot p with rfl | hn
  · simp
  obtain ⟨r,M,b,h⟩ := hu.global
  obtain ⟨s,N,v⟩ := bands
  obtain ⟨K,bd⟩ := edge
  have hs := v.exists.choose_spec.radius
  have pos := lt_min b.radius hs
  exact tube_limit_aux hu
    (b.larger pos (min_le_left ..) (le_max_left M (max N K)))
    (fun z hz => (h z (show 0 ≤ z.re by rw [hz])).trans (le_max_left ..))
    (by
      filter_upwards [good,v,bd] with i hi bi bi'
      exact ⟨hi,bi.larger pos (min_le_right ..) (le_max_of_le_right (le_max_left ..)),
        fun z hz => (bi' _ hz).trans (le_max_of_le_right (le_max_right ..))⟩) point

end Pricing
