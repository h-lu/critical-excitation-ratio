module

public import Analysis46.PoleLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {x a D u : ℝ} {w : Block} {b : Bool}

theorem gap_limit (hp : 0 ≤ w.1.re) :
    Tendsto (fun x : ℝ => logGap w x / x) atTop (𝓝 0) := by
  by_cases e : w.1 = 0
  · have b (x : ℝ) (hx : 0 < x) := gap_bound hp hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact le_antisymm ((b x hx).2.trans_eq (by simp [mass,e])) (b x hx).1
  have t : Tendsto (fun x => 1 + amount w x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_id.const_mul_atTop (norm_pos_iff.mpr e)))
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop (a := 2*mass w) t)
  · filter_upwards [eventually_gt_atTop 0] with x hx using (gap_bound hp hx).1
  filter_upwards [eventually_gt_atTop 0] with x hx using (gap_bound hp hx).2

theorem Valid.gap_limit (v : Valid b L) :
    Tendsto (fun x : ℝ => ∑' j, logGap (L j) x / x) atTop (𝓝 0) := by
  have le : ∀ᶠ x in atTop, ∀ j, ‖logGap (L j) x / x‖ ≤ 2*Pricing.mass (L j) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    intro j
    have h := gap_bound (v.re j) hx
    rw [Real.norm_of_nonneg h.1]
    exact h.2.trans (div_le_self (mul_nonneg (by norm_num) (mass_nonneg (v.re j)))
      (le_add_of_nonneg_right (amount_nn _ _)))
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (v.mass.mul_left 2) (g := fun _ => (0:ℝ)) (fun j => Pricing.gap_limit (v.re j)) le

def logScale (L : ℕ → Block) (u x : ℝ) := (∑' j, logTerm (L j) u x)/x

theorem Valid.logScale_one (v : Valid b L) (t : TypeLimit (product a L) D) :
    Tendsto (logScale L 1) atTop (𝓝 (2*(D-a))) := by
  have lim := (((t.sub_const a).const_mul 2).sub v.gap_limit)
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have g := (((v.log_sum a hx).mul_left 2).sub
    (v.log_terms zero_le_one x).hasSum).div_const x
  have eq : (∑' j, logGap (L j) x / x) = _ := g.tsum_eq
  rw [eq,logScale]
  field_simp
  ring

theorem logScale_scale (L : ℕ → Block) (hu : 0 < u) (x : ℝ) :
    logScale L u x = √u * logScale L 1 (√u*x) := by
  have ep (j : ℕ) : logTerm (L j) 1 (√u*x) = logTerm (L j) u x := by
    unfold logTerm amount
    rw [one_mul,mul_pow,mul_pow,mul_pow,sq_sqrt hu.le]
    ring_nf
  unfold logScale
  simp_rw [ep]
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (sqrt_pos.mpr hu).ne']

theorem Valid.logScale (v : Valid b L) (t : TypeLimit (product a L) D) (hu : 0 < u) :
    Tendsto (Pricing.logScale L u) atTop (𝓝 (2*(D-a)*√u)) := by
  have lim := (v.logScale_one t).comp (tendsto_id.const_mul_atTop (sqrt_pos.mpr hu))
  rw [mul_comm]
  exact (lim.const_mul _).congr fun x => (logScale_scale L hu x).symm

theorem Valid.type_ge (v : Valid b L) (t : TypeLimit (product a L) D) : a ≤ D := by
  have n : 0 ≤ 2*(D-a) := by
    apply ge_of_tendsto (v.logScale_one t)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (tsum_nonneg fun _ => (log_term_bound _ zero_le_one _).1) hx.le
  linarith

end Pricing
