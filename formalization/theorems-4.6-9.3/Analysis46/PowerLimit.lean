module

public import Analysis46.Rational
public import Analysis46.Price
public import Excitation.PowerError
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation

def width (D m : ℕ) := m+1-D
def step (m : ℕ) (x : ℝ) (z : ℂ) := 1 + (x : ℂ) * d m * z
def raised (D m : ℕ) (x : ℝ) (z : ℂ) := step m x z ^ width D m

theorem d_zero : Tendsto d atTop (𝓝 0) := by
  unfold d
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem d_zeroC : Tendsto (fun m => (d m:ℂ)) atTop (𝓝 0) := by
  simpa using d_zero.ofReal

theorem width_large (D : ℕ) : Tendsto (width D) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k + D)] with m hm
  unfold width
  omega

theorem width_pos (D : ℕ) : ∀ᶠ m in atTop, 0 < width D m :=
  (width_large D).eventually (eventually_gt_atTop 0)

theorem width_mul (D : ℕ) : Tendsto (fun m => (width D m:ℝ)*d m) atTop (𝓝 1) := by
  have lim : Tendsto (fun m => 1 - (D:ℝ) * d m) atTop (𝓝 1) := by
    simpa using (d_zero.const_mul (D:ℝ)).const_sub 1
  apply lim.congr'
  filter_upwards [eventually_ge_atTop D] with m hm
  rw [width,Nat.cast_sub (by omega),sub_mul,dim_d]

theorem step_diff (m : ℕ) (x : ℝ) : Differentiable ℂ (step m x) := by
  unfold step
  fun_prop

theorem raised_diff (D m : ℕ) (x : ℝ) : Differentiable ℂ (raised D m x) :=
  (step_diff m x).pow _

theorem step_limit (x : ℝ) (z : ℂ) : Tendsto (fun m => step m x z) atTop (𝓝 1) := by
  simpa [step] using ((d_zeroC.const_mul (x:ℂ)).mul_const z).const_add 1

theorem raised_limit (D : ℕ) (x : ℝ) (z : ℂ) :
    Tendsto (fun m => raised D m x z) atTop (𝓝 (Complex.exp (x*z))) := by
  have full : Tendsto (fun m => step m x z ^ (m+1)) atTop (𝓝 (Complex.exp (x*z))) := by
    apply ((Complex.tendsto_one_add_div_pow_exp (x*z)).comp (tendsto_add_atTop_nat 1)).congr
    intro m
    simp only [Function.comp_apply,step,d,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast]
    congr 2
    ring
  have sub := full.div ((step_limit x z).pow D) (pow_ne_zero D one_ne_zero)
  rw [one_pow,div_one] at sub
  apply sub.congr'
  filter_upwards [eventually_ge_atTop D,(step_limit x z).eventually_ne one_ne_zero] with m hm ne
  rw [Pi.div_apply,div_eq_iff (pow_ne_zero D ne),raised,← pow_add,width,Nat.sub_add_cancel (by omega)]

theorem raised_origin (D : ℕ) (x : ℝ) :
    Origin atTop (fun m => raised D m x) := by
  refine ⟨Eventually.of_forall (by simp [raised,step]),
    Eventually.of_forall (fun _ => raised_diff ..),?_⟩
  have lim : Tendsto (fun t : ℕ × ℂ => (width D t.1:ℝ) * ‖(x:ℂ) * d t.1 * t.2‖)
      (atTop ×ˢ 𝓝 0) (𝓝 0) := by
    have l := (((width_mul D).comp (tendsto_fst (g := 𝓝 (0:ℂ)))).mul_const ‖(x:ℂ)‖).mul
      tendsto_snd.norm
    simp only [norm_zero,mul_zero] at l
    apply l.congr
    intro t
    simp only [Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (d_pos _).le]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l := lim.const_mul 3
  rw [mul_zero] at l
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [tendsto_fst.eventually (width_pos D),
    lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t pos small
  exact power_linear pos small.le

end Pricing
