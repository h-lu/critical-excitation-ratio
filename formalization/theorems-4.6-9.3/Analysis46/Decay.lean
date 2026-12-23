module

public import Analysis46.GrowthBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Metric
variable {L : ℕ → Block} {h : ℝ → ℝ} {a D t C K u : ℝ} {z : ℂ}

theorem floor_far (ht : 0 < t) (ts : t ≤ 1) (hk : 0 < K)
    (tiny : t^52 ≤ 1/(16*K*256^128)) (big : (t^51)⁻¹ ≤ u) :
    K * (1+u)^4 ≤ (t^100/256*u^2)^128 := by
  have lo : 1 ≤ u := ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ ht.le ts)).trans big
  have pos := zero_lt_one.trans_le lo
  have hi : 16*K*t^52*256^128 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at tiny
    exact (by ring : 16*K*t^52*256^128 = t^52*(16*K*256^128)).trans_le tiny
  have bound : 16*K*t^52*256^128 ≤ (t^51*u)^252 :=
    hi.trans (one_le_pow₀ (by
      have := (inv_le_iff_one_le_mul₀ (by positivity)).mp big
      simpa [mul_comm] using this))
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add lo (le_refl u)) 4) hk.le).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < t^52*256^128 by positivity)
  calc
    _ = 16*K*t^52*256^128 * u^4 := by ring
    _ ≤ (t^51*u)^252 * u^4 := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by rw [mul_pow (t^100/256),div_pow]; field_simp

theorem StrictPair.altered_far (g : StrictPair a D L h) :
    ∀ᶠ t in rightZero, ∀ z ∈ half, (t^51)⁻¹ ≤ ‖z‖ →
    ‖altered a L t z‖ * (1+‖z‖)^2 ≤ 1 := by
  obtain ⟨K,hk,bd⟩ := g.bound
  obtain ⟨C,_,ev⟩ := g.settings
  filter_upwards [ev,right_pow_lt (n := 52) (by decide)
    (by positivity : 0 < 1/(16*K*256^128))] with t e tiny
  intro z hz big
  have p := norm_pos_iff.mpr (factor_ne_half (by exact e.ins_pos :
    0 < (insertion a L t:ℂ).re) hz)
  apply le_of_mul_le_mul_right _ (pow_pos p (copies t))
  rw [one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (e.altered_le (bd _ hz) hk hz) (sq_nonneg _)).trans ?_
  rw [mul_assoc,← pow_add]
  exact (floor_far e.pos e.small hk tiny.le big).trans (e.insert_floor hz)

theorem half_closed : IsClosed half := isClosed_le continuous_const Complex.continuous_re

theorem StrictPair.decays (g : StrictPair a D L h) :
    ∀ᶠ t in rightZero, Decays (a-debit a L t) (D-a) (amended a L t) := by
  obtain ⟨C,_,ev⟩ := g.settings
  filter_upwards [ev,g.altered_far,g.debit_limit.eventually
    (gt_mem_nhds (sub_pos.mpr g.large))] with t e far d
  refine ⟨by linarith [(lt_min_iff.mp e.debit_lt).2],e.amended_valid,
    sub_nonneg.mpr (g.valid.type_ge g.growth),by linarith,g.amended_density e,?_⟩
  let U := fun z => ‖altered a L t z‖ * (1+‖z‖)^2
  have con : ContinuousOn (altered a L t) half :=
    (e.amended_valid.entire _).continuous.continuousOn.inv₀
      (fun _ h => e.amended_valid.closed_ne _ h)
  have hc : ContinuousOn U half := con.norm.mul (by fun_prop)
  obtain ⟨K,b⟩ := ((isCompact_closedBall (0:ℂ) (t^51)⁻¹).inter_right half_closed).exists_bound_of_continuousOn
      (hc.mono inter_subset_right)
  refine ⟨max K 1,by positivity,fun z hz => ?_⟩
  rcases le_total ‖z‖ (t^51)⁻¹ with l|l
  · exact (le_abs_self (U z)).trans ((b z ⟨mem_closedBall_zero_iff.mpr l,hz⟩).trans (le_max_left ..))
  exact (far z hz l).trans (le_max_right ..)

end Pricing
