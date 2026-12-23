module

public import Analysis46.ShiftUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-- Growth on the positive real axis (9.5). These products are positive there. -/
def TypeLimit (f : ℂ → ℂ) (D : ℝ) : Prop :=
  Tendsto (fun x : ℝ => Real.log ‖f x‖ / x) atTop (𝓝 D)

open Excitation Real
variable {f g : ℂ → ℂ} {K D s : ℝ} {b : ℂ}

theorem TypeLimit.translate (h : TypeLimit f D) (s : ℝ) (nb : b ≠ 0)
    (ne : ∀ᶠ x : ℝ in atTop, f (x+s) ≠ 0)
    (e : ∀ x : ℝ, g x = f (x+s) / b) : TypeLimit g D := by
  unfold TypeLimit at *
  have big := tendsto_atTop_add_const_right atTop s (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have scale : Tendsto (fun x : ℝ => (x+s)/x) atTop (𝓝 1) := by
    have a : Tendsto (fun x : ℝ => 1 + s/x) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := s)).div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).const_add 1
    apply a.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
  have c : Tendsto (fun x : ℝ => log ‖b‖ / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have l := ((h.comp big).mul scale).sub c
  rw [mul_one,sub_zero] at l
  apply l.congr'
  filter_upwards [big.eventually (eventually_gt_atTop 0),ne] with x pos nz
  change 0 < x+s at pos
  simp only [Function.comp_apply,id_eq,Complex.ofReal_add,e,norm_div,
    log_div (norm_ne_zero_iff.mpr nz) (norm_ne_zero_iff.mpr nb)]
  rw [← mul_div_assoc,div_mul_cancel₀ _ pos.ne',sub_div]

def barrier (K : ℝ) (f : ℂ → ℂ) (z : ℂ) := log (K * ‖1+z‖^2 * ‖f z‖)

theorem barrier_limit (hK : 0 < K) (ne : ∀ z : ℂ, 0 < z.re → f z ≠ 0) :
    Tendsto (fun x : ℝ => barrier K f x / x - log ‖f x‖ / x) atTop (𝓝 0) := by
  have l : Tendsto (fun x : ℝ => log (1+x) / x) atTop (𝓝 0) := by
    simpa [Function.comp_def,add_assoc] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  have h : Tendsto (fun x : ℝ => log K / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim := h.add (l.const_mul 2)
  rw [mul_zero,add_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have e : ‖1+(x:ℂ)‖ = 1+x := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [barrier,e,log_mul (by positivity) (norm_ne_zero_iff.mpr (ne _ hx)),
    log_mul hK.ne' (by positivity),log_pow]
  push_cast
  ring

theorem type_iff_barrier (hK : 0 < K) (ne : ∀ z : ℂ, 0 < z.re → f z ≠ 0) :
    TypeLimit f D ↔ Tendsto (fun x : ℝ => barrier K f x / x) atTop (𝓝 D) := by
  have lim := barrier_limit hK ne
  constructor
  · intro h
    simpa only [sub_add_cancel,zero_add] using lim.add h
  intro h
  simpa only [sub_sub_cancel,sub_zero,TypeLimit] using h.sub lim

theorem barrier_bright (hK : 0 < K) (d : Differentiable ℂ f)
    (h : ∀ z : ℂ, 0 < z.re → 1 < K * ‖1+z‖^2 * ‖f z‖) : Bright (barrier K f) := by
  let g (z : ℂ) := (K:ℂ)*(1+z)^2*f z
  have e (z : ℂ) : ‖g z‖ = K * ‖1+z‖^2 * ‖f z‖ := by
    unfold g
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hK.le]
  have eq : barrier K f = fun z => log ‖g z‖ := funext fun z => by rw [barrier,e]
  rw [eq]
  exact bright_log (g := g) (by unfold g; fun_prop) (fun z hz => by rw [e]; exact h z hz)

end Pricing
