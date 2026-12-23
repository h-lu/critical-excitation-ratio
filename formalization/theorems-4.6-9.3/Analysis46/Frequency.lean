module

public import Analysis46.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {U V : ℂ → ℂ} {h : ℝ → ℝ} {t a y C M : ℝ}

abbrev rightZero := 𝓝[>] (0:ℝ)
theorem right_pos : ∀ᶠ t in rightZero, 0 < t := self_mem_nhdsWithin
theorem right_small : ∀ᶠ t in rightZero, 0 < t ∧ t ≤ 1 :=
  right_pos.and (eventually_nhdsWithin_of_eventually_nhds
    ((eventually_lt_nhds zero_lt_one).mono fun _ h => h.le))

theorem right_zero : Tendsto (fun t => t) rightZero (𝓝 0) := nhdsWithin_le_nhds

def bell (t y : ℝ) := chart ((t^51)⁻¹*y)

theorem bell_int (ht : 0 < t) :
    Integrable (bell t) ∧ (∫ y, bell t y) = t^51 * (∫ y, chart y) := by
  have i : Integrable chart := integrable_inv_one_add_sq
  refine ⟨i.comp_mul_left' (by positivity),?_⟩
  unfold bell
  rw [Measure.integral_comp_mul_left,inv_inv,abs_of_pos (by positivity),smul_eq_mul]

theorem bell_small (ht : 0 < t) (hy : |y| ≤ t^51) : 1/2 ≤ bell t y := by
  have q : |(t^51)⁻¹*y| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (t^51)⁻¹),inv_mul_le_iff₀ (by positivity)]
    simpa
  rw [bell,chart,one_div]
  exact (inv_le_inv₀ (by norm_num) (by positivity)).mpr (by nlinarith [sq_abs ((t^51)⁻¹*y),pow_le_pow_left₀ (abs_nonneg _) q 2])

theorem bell_large (ht : 0 < t) (hy : t^51 ≤ |y|) :
    t^190 * (|y|⁻¹)^3 ≤ 2*t^37 * bell t y := by
  have yp := (pow_pos ht 51).trans_le hy
  rw [bell,chart,mul_pow,← sq_abs y,inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ t^51) hy 3,
    mul_le_mul_of_nonneg_right hy (sq_nonneg |y|)]

theorem young_weight (ht : 0 < t) (sm : t ≤ 1) (y M : ℝ) :
    2*t^37 * bell t y * (1+M) ≤ 3*(t^39)⁻¹ * bell t y + t^113*M^2 := by
  have j : bell t y ∈ unitRange := chart_mem _
  have base : 2*t^37*(1+M) ≤ 3*(t^39)⁻¹ + t^113*M^2 := by
    field_simp
    have p : t^76 ≤ 1 := pow_le_one₀ ht.le sm
    nlinarith [sq_nonneg (1-t^76*M)]
  calc
    _ = (2*t^37*(1+M)) * bell t y := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right base j.1).trans (by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) j.2))

theorem Regular.lim_slope (hu : Regular U) :
    Tendsto (fun x : ℝ => (U x - 1)/(x:ℂ)) rightZero (𝓝 (deriv U 0)) := by
  obtain ⟨r,M,b⟩ := hu.band
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun x => 2*(M+1)/r^2*x) rightZero (𝓝 0) by
        simpa using right_zero.const_mul (2*(M+1)/r^2)))
  filter_upwards [right_pos,right_zero.eventually (gt_mem_nhds b.radius)] with x hx hr
  exact b.quotient hx hr

theorem same_slope (hu : Regular U) (hv : Regular V) (ht : 0 < t)
    (matchBound : ∀ z ∈ half, ‖z‖ ≤ (t^51)⁻¹ →
      ‖U z - V z‖ ≤ C*t^190 * ‖z‖^3 * ‖V z‖) :
    deriv U 0 = deriv V 0 := by
  obtain ⟨K,b⟩ := hv.bounded
  have kp := (norm_nonneg _).trans (b 0 (by simp [half]))
  have pos : 0 < (t^51)⁻¹ := by positivity
  have lim := (hu.lim_slope.sub hv.lim_slope).norm
  have zero : Tendsto (fun x => |C| *t^190*x^2*K) rightZero (𝓝 0) := by
    simpa using ((right_zero.pow 2).const_mul (|C| *t^190)).mul_const K
  rw [← sub_eq_zero,← norm_eq_zero]
  apply tendsto_nhds_unique lim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ zero
  filter_upwards [right_pos,right_zero.eventually (gt_mem_nhds pos)] with x hx sm
  have hz : (x:ℂ) ∈ half := hx.le
  have nx : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.le]
  rw [← sub_div,sub_sub_sub_cancel_right,norm_div,nx,div_le_iff₀ hx]
  refine (matchBound _ hz (nx.trans_le sm.le)).trans ?_
  rw [nx]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self C) (by positivity)) (by positivity)) (b _ hz) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end Pricing
