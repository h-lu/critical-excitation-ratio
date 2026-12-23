module

public import Analysis46.Resolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real
variable {m : ℕ} {a R : ℝ} {k : Gain m}

def Hurwitz (a : ℝ) (k : Gain m) : Prop :=
  ∀ p : ℂ, (characteristic (-k)).IsRoot p → a + p.re < 0

theorem Hurwitz.nonzero (good : Hurwitz a k) (z : ℂ) (hz : 0 ≤ z.re) :
    denom a k z ≠ 0 := by
  by_cases ze : z = 0
  · simp [ze,denom]
  rw [denom_characteristic a k ze]
  apply mul_ne_zero (pow_ne_zero _ ze)
  intro root
  have bad := good _ root
  rw [Complex.sub_re,Complex.ofReal_re,Complex.inv_re] at bad
  linarith [div_nonneg hz (Complex.normSq_nonneg z)]

theorem Hurwitz.safe (good : Hurwitz a k) :
    ∃ R : ℝ, 0 < R ∧ Safe (a+R) k R⁻¹ := by
  obtain ⟨poles,hit,prod,_⟩ := gain_spectrum k
  have large : ∀ᶠ R : ℝ in atTop, ∀ i, ‖((a+R:ℝ):ℂ) + poles i‖ < R := by
    rw [eventually_all]
    intro i
    let w : ℂ := a + poles i
    have neg : w.re < 0 := by simpa [w] using good _ (hit i)
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop
      (‖w‖^2/(-2*w.re))] with R hr le
    rw [div_lt_iff₀ (by nlinarith : 0 < -2 * w.re)] at le
    rw [Complex.ofReal_add,add_right_comm,← sq_lt_sq₀ (norm_nonneg _) hr.le,
      Complex.sq_norm,Complex.normSq_add,Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re, Complex.normSq_ofReal,Complex.normSq_eq_norm_sq]
    change ‖w‖^2 + R*R + 2 * (w.re*R-w.im*0) < R^2
    nlinarith
  obtain ⟨R,hr,le⟩ := ((eventually_gt_atTop 0).and large).exists
  refine ⟨R,hr,fun z hz => ?_⟩
  rw [denom_product (a+R) k poles prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  intro eq
  have lt : ‖(((a+R:ℝ):ℂ)+poles i) * (↑R⁻¹*z)‖ < 1 := by
    rw [← mul_assoc,norm_mul,norm_mul,Complex.ofReal_inv,norm_inv, Complex.norm_real,Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hz)).trans_lt ?_
    rw [← div_eq_mul_inv,div_lt_one hr]
    exact le i
  rw [← eq,norm_one] at lt
  exact (lt_irrefl _) lt

theorem impulse_series (D : Op m) (b : X m) (k : Gain m) (t : ℝ) :
    HasSum (fun n : ℕ => t^n / n.factorial * k ((D^n) b)) (impulse D b k t) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op m)
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • D)
  have value := (h.mapL ((ContinuousLinearMap.apply ℝ (X m)) b)).mapL k
  convert value using 1
  funext i
  simp [smul_pow,div_eq_mul_inv]
  ring
  rfl

theorem poisson_bound {D : Op m} {b : X m} {K t : ℝ}
    (hr : 0 < R) (ht : 0 ≤ t)
    (powers : ∀ n : ℕ, |R⁻¹ ^ n * k (((D + R • (1 : Op m))^n) b)| ≤ K) :
    |impulse D b k t| ≤ K := by
  let G := D + R • (1 : Op m)
  have eq := impulse_series G b k t
  have value : impulse G b k t = exp (R*t) * impulse D b k t := by
    rw [impulse,show G = _ from rfl,evolve_plus,smul_apply,map_smul,smul_eq_mul]
    rfl
  rw [value] at eq
  have upper := (NormedSpace.expSeries_div_hasSum_exp (R*t)).mul_right K
  rw [← exp_eq_exp_ℝ] at upper
  have bound (n : ℕ) : |t^n / n.factorial * k ((G^n) b)| ≤
      (R*t)^n / n.factorial * K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (powers n) (by positivity))
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^n / (n.factorial:ℝ)),
      abs_mul,abs_of_pos (by positivity : 0 < R⁻¹ ^ n),mul_pow,inv_pow]
    change _ ≤ _ * (_ * |k ((G^n) b)|)
    field_simp
    exact le_rfl
  have fin := abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (bound i)).1) upper.neg eq,
    hasSum_le (fun i => (abs_le.mp (bound i)).2) eq upper⟩
  rw [abs_mul,abs_of_pos (exp_pos _)] at fin
  exact le_of_mul_le_mul_left fin (exp_pos _)

theorem Hurwitz.orbit (good : Hurwitz a k) : OrbitBound (fixed a k) (actuator m) := by
  obtain ⟨R,hR,safe⟩ := good.safe
  intro r
  let U (z : ℂ) := outputAt (a+R) k r (↑(R⁻¹) * z)
  have cont : ContinuousOn U rim := on_rim (safe.output r)
  refine ⟨(impulse_cont ..).continuousOn,circleAverage (fun z => ‖U z‖) 0 1,fun t ht =>
    poisson_bound hR ht fun n => ?_⟩
  have same : fixed a k + R • (1 : Op m) = fixed (a+R) k := by
    ext x i
    simp [fixed_apply,free_apply]
    ring
  have le := sample_lipschitz cont (continuousOn_const (c := 0)) n
  have ze : sample (fun _ => 0) n = 0 := by simp [sample,circleAverage_const]
  rw [ze,sub_zero] at le
  simp only [sub_zero] at le
  rw [same,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [← safe.output_sample]
  exact le

theorem Hurwitz.inverse (good : Hurwitz a k) :
    Inverse (fun z => denom a k z / (1 - (a:ℂ)*z)^(m+1)) (finiteKernel a k) := by
  refine ⟨good.orbit _,fun z hz => ?_⟩
  dsimp only
  rw [finite_lap good.orbit hz (good.nonzero _ (re_inv_pos hz).le),inv_div]
  rfl

end Pricing
