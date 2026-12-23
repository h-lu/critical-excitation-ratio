module

public import Excitation.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Excitation

def horizon (scale : ℕ) := scale ^ 2000 * 3 ^ (scale ^ 700)

theorem tall_horizon (scale : ℕ) : Tall scale (horizon scale) := by
  unfold Tall horizon
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bound : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have eq : (scale : ℝ) ^ 700 = ((scale ^ 700 : ℕ) : ℝ) * 1 := by rw [Nat.cast_pow, mul_one]
  rw [eq, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le bound _

theorem loss_cauchy : CauchySeq lossValue := by
  rw [Metric.cauchySeq_iff]
  intro tol pos
  obtain ⟨scale, large⟩ := exists_nat_gt (max (10 ^ 30) (7040 / tol))
  have high : Huge scale := (le_max_left _ _).trans large.le
  have small : 7040 / (scale : ℝ) < tol := by
    have le := (le_max_right _ _).trans_lt large
    rw [div_lt_iff₀ pos] at le
    rwa [div_lt_iff₀ high.pos, mul_comm tol]
  exact ⟨horizon scale, fun _ first _ last => (loss_comparison high
    ((tall_horizon _).mono first) ((tall_horizon _).mono last)).trans_lt small⟩

def lossLimit := Classical.choose (cauchySeq_tendsto_of_complete loss_cauchy)

theorem loss_limit : Tendsto lossValue atTop (𝓝 lossLimit) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete loss_cauchy)

theorem loss_gt_one : 1 < lossLimit := by
  have positive : 0 < priceCap := by norm_num [priceCap]
  refine lt_of_lt_of_le ((one_lt_inv₀ positive).mpr
    (show priceCap < 1 by norm_num [priceCap])) (ge_of_tendsto loss_limit ?_)
  filter_upwards [eventually_ge_atTop 2] with dim two
  rw [inv_le_comm₀ positive (lossValue_pos (show 0 < dim by omega))]
  exact unitPrice_cap two

theorem loss_modulus {scale dim : ℕ} (high : Huge scale) (many : horizon scale ≤ dim) :
    dist (lossValue dim) lossLimit ≤ 7040 / (scale : ℝ) := by
  apply le_of_tendsto (tendsto_const_nhds.dist loss_limit)
  filter_upwards [eventually_ge_atTop (horizon scale)] with target large
  exact loss_comparison high ((tall_horizon _).mono many) ((tall_horizon _).mono large)

theorem loss_tail {scale : ℕ} (high : Huge scale) :
    0 < horizon scale ∧ dist lossLimit (lossValue (horizon scale)) ≤ 7040 / (scale : ℝ) ∧
    ∀ dim ≥ horizon scale, dist (lossValue dim) (lossValue (horizon scale)) ≤ 7040 / (scale : ℝ) := by
  refine ⟨(tall_horizon scale).positive high, ?_, fun _ large =>
    loss_comparison high ((tall_horizon _).mono large) (tall_horizon _)⟩
  rw [dist_comm]
  exact loss_modulus high le_rfl

end Excitation
