module

public import Analysis46.Fourier
public import Excitation.Harnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric Excitation

def half := {z : ℂ | 0 ≤ z.re}

/-- A local analytic estimate in the reciprocal variable. -/
structure Band (U : ℂ → ℂ) (r M : ℝ) : Prop where
  radius : 0 < r
  pos : 0 < M
  zero : U 0 = 1
  diff : DifferentiableOn ℂ U (ball 0 r)
  bound : ∀ z, ‖z‖ < r → ‖U z‖ ≤ M

/-- The reciprocal transform is bounded even at the edge of the half-plane. -/
structure Regular (U : ℂ → ℂ) : Prop where
  continuous : ContinuousOn U half
  bounded : ∃ M : ℝ, ∀ z ∈ half, ‖U z‖ ≤ M
  band : ∃ r M, Band U r M

/-- Transfer data in the reciprocal variable. -/
def Tracks (U : ℂ → ℂ) (h : ℝ → ℝ) : Prop :=
  Kernel h ∧ ∀ z : ℂ, 0 < z.re → 1 - laplace h z = U z⁻¹

def rem (U : ℂ → ℂ) (w : ℂ) := U w⁻¹ - 1 - deriv U 0 / (1+w)

variable {h : ℝ → ℝ} {U : ℂ → ℂ} {r M : ℝ} {z : ℂ}

theorem in_half_inv (hz : z ∈ half) : z⁻¹ ∈ half := by
  change 0 ≤ z⁻¹.re
  rw [Complex.inv_re]
  exact div_nonneg hz (Complex.normSq_nonneg _)

theorem Band.larger (b : Band U r M) {s K : ℝ} (hs : 0 < s) (sr : s ≤ r) (mk : M ≤ K) :
    Band U s K :=
  ⟨hs,b.pos.trans_le mk,b.zero,b.diff.mono (ball_subset_ball sr),
    fun _ hz => (b.bound _ (hz.trans_le sr)).trans mk⟩

theorem Band.slope (b : Band U r M) : ‖deriv U 0‖ ≤ (M+1) / r := by
  refine Complex.norm_deriv_le_div_of_mapsTo_ball b.diff ?_ b.radius
  intro z hz
  rw [mem_closedBall,dist_eq_norm,b.zero]
  exact (norm_sub_le _ _).trans (add_le_add (b.bound _ (mem_ball_zero_iff.mp hz)) (norm_one.le))

theorem Band.quadratic (b : Band U r M) (small : ‖z‖ < r) :
    ‖U z - 1 - deriv U 0 * z‖ ≤ (2*(M+1)/r^2) * ‖z‖^2 := by
  let G (z : ℂ) := U z - 1 - deriv U 0 * z
  have gz : G 0 = 0 := by simp [G,b.zero]
  have diff : DifferentiableOn ℂ G (ball 0 r) :=
    (b.diff.sub (differentiableOn_const _)).sub (by fun_prop)
  have maps : MapsTo G (ball 0 r) (closedBall (G 0) (2*(M+1))) := by
    intro w hw
    rw [mem_closedBall,gz,dist_zero_right]
    have ww := mem_ball_zero_iff.mp hw
    have bd : ‖deriv U 0 * w‖ ≤ M+1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left ww.le (norm_nonneg _)).trans
        ((le_div_iff₀ b.radius).mp b.slope)
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (b.bound _ ww) norm_one.le)) bd).trans_eq (by ring))
  have hd : HasDerivAt U (deriv U 0) 0 :=
    (b.diff.differentiableAt (ball_mem_nhds _ b.radius)).hasDerivAt
  have tiny : (fun x => G x - G 0) =o[𝓝 0] fun w => ‖w-(0:ℂ)‖ ^ 1 := by
    simp only [gz,sub_zero,pow_one,G]
    simpa only [b.zero,sub_zero,smul_eq_mul,mul_comm] using hd.isLittleO.norm_right
  have est := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO diff maps tiny
    (mem_ball_zero_iff.mpr small)
  rw [gz,dist_zero_right,dist_zero_right] at est
  exact est.trans_eq (by ring)

def bandConst (r M : ℝ) :=
  (M+1+(M+1)/r) * (1+(1/r)^2) + (2*(M+1)/r^2 + (M+1)/r) * (1+r^2)

theorem Band.const_pos (b : Band U r M) : 0 < bandConst r M := by
  have := b.radius
  have := b.pos
  unfold bandConst
  positivity

theorem Band.remainder (b : Band U r M) (hz : z ∈ half) (bound : ‖U z⁻¹‖ ≤ M) :
    ‖rem U z‖ * (1+‖z‖^2) ≤ bandConst r M := by
  have hp := b.pos
  have hr := b.radius
  have one := norm_one_add_ge hz
  have big : ‖z‖ ≤ ‖1+z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_one_add_sq]
    linarith [show 0 ≤ z.re from hz]
  have nz : 1 + z ≠ 0 := one_plus_ne hz
  unfold bandConst
  rcases le_or_gt ‖z‖ (1/r) with le | gt
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    apply mul_le_mul _ (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) le 2) _) (by positivity)
      (by positivity)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add bound norm_one.le)) ?_)
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) one).trans b.slope
  have zp : 0 < ‖z‖ := (by positivity : 0 < 1/r).trans gt
  have zn := norm_pos_iff.mp zp
  have short : ‖z⁻¹‖ < r := by
    rw [norm_inv,← one_div,div_lt_iff₀ zp,mul_comm]
    exact (div_lt_iff₀ hr).mp gt
  have le : ‖rem U z‖ ≤ (2*(M+1)/r^2 + (M+1)/r) * ‖z⁻¹‖^2 := by
    have eq : rem U z = U z⁻¹ - 1 - deriv U 0 * z⁻¹ + deriv U 0 * z⁻¹ / (1+z) := by
      unfold rem
      field_simp
      ring
    rw [eq, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (b.quadratic short) ?_)
    rw [norm_div,norm_mul,norm_inv,sq,← mul_assoc,← div_eq_mul_inv]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right b.slope (by positivity)) zp big
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ 1+‖z‖^2)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_one,← mul_pow,← norm_mul,inv_mul_cancel₀ zn,norm_one,one_pow,add_comm]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) short.le 2) _

end Pricing
