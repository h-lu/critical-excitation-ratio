module

public import Analysis46.PacketLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {ι : Type} {p : Filter ι} {s : ℝ} {D : ι → ℕ} {y : ι → ℂ} {z : ℂ}

theorem small_power (sm : Tendsto y p (𝓝 0))
    (lim : Tendsto (fun i => (D i:ℂ)*y i) p (𝓝 z)) :
    Tendsto (fun i => (1+y i)^(D i)) p (𝓝 (Complex.exp z)) := by
  have ev := sm.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1/2 by norm_num))
  have err := lim.norm.mul sm.norm
  rw [norm_zero,mul_zero] at err
  have l : Tendsto (fun i => (D i:ℂ)*Complex.log (1+y i)) p (𝓝 z) := by
    apply lim.congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ err
    filter_upwards [ev] with i hi
    rw [dist_comm,dist_eq_norm,← mul_sub,norm_mul,norm_mul,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (log_linear hi.le) (norm_nonneg _)
  apply l.cexp.congr'
  filter_upwards [ev] with i hi
  have nz : 1+y i ≠ 0 := by
    simpa using one_minus_ne (term := -y i) (by rw [norm_neg]; exact hi.le)
  rw [Complex.exp_nat_mul,Complex.exp_log nz]

theorem reach_large (s : ℝ) : Tendsto (fun m => reach m s) atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_ge_atTop (r+s))] with m hm
  exact le_sub_iff_add_le.mpr hm

theorem reach_limit (s : ℝ) :
    Tendsto (fun m => ((m+1:ℕ):ℝ)/reach m s) atTop (𝓝 1) := by
  have lim : Tendsto (fun m => 1 + s / reach m s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop (reach_large s) (a := s)).const_add 1
  apply lim.congr'
  filter_upwards [(reach_large s).eventually (eventually_gt_atTop 0)] with m hm
  field_simp
  rw [reach]
  ring

theorem reach_power (s : ℝ) (hd : Tendsto D p atTop) (hy : Tendsto y p (𝓝 z)) :
    Tendsto (fun i => (1+y i/(reach (D i) s:ℂ))^(D i+1)) p (𝓝 (Complex.exp z)) := by
  have sm := ((tendsto_inv_atTop_zero.comp (reach_large s)).comp hd).ofReal
  apply small_power
  · simpa [Function.comp_def,div_eq_mul_inv] using hy.mul sm
  have lim := ((reach_limit s).ofReal.comp hd).mul hy
  simp only [Complex.ofReal_one,one_mul] at lim
  apply lim.congr
  intro i
  simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem advance_limit (s : ℝ) : Joint atTop (fun m => advance m s)
    (fun z => Complex.exp (-z)) := by
  intro α l i w z hi hw
  simpa only [advance,neg_div,sub_eq_add_neg] using reach_power s hi hw.neg

end Pricing
