module

public import Analysis46.LogType
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real
variable {f : ℂ → ℂ} {D s K : ℝ} {L : ℕ → Block} {a : ℝ}

/-- The lower bound on the modulus, stated first on the open half-plane. -/
def Lower (f : ℂ → ℂ) (D : ℝ) : Prop :=
  ∃ K > 0, ∀ z : ℂ, 0 < z.re → exp (D*z.re) ≤ K * ‖1+z‖^2 * ‖f z‖

theorem Lower.weaken (h : Lower f D) {t : ℝ} (le : t ≤ D) : Lower f t := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun z hz => (exp_le_exp.mpr (mul_le_mul_of_nonneg_right le hz.le)).trans (b z hz)⟩

theorem Lower.ne (h : Lower f D) (z : ℂ) (hz : 0 < z.re) : f z ≠ 0 := by
  obtain ⟨_,_,b⟩ := h
  intro e
  have le := b z hz
  rw [e,norm_zero,mul_zero] at le
  exact (exp_pos _).not_ge le

theorem Lower.bright (h : Lower f 0) (d : Differentiable ℂ f) :
    ∃ K > 0, Bright (barrier K f) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨2*K,by positivity,barrier_bright (by positivity) d ?_⟩
  intro z hz
  have bound := b z hz
  rw [zero_mul,exp_zero] at bound
  linarith

theorem Lower.type (h : Lower f D) (hd : 0 ≤ D) (d : Differentiable ℂ f) :
    ∃ d : ℝ, D ≤ d ∧ TypeLimit f d := by
  obtain ⟨K,hK,br⟩ := (h.weaken hd).bright d
  obtain ⟨d',lim⟩ := br.type
  have ty := (type_iff_barrier hK h.ne).mpr lim
  refine ⟨d',?_,ty⟩
  have ne := h.ne
  obtain ⟨M,hM,b⟩ := h
  apply ge_of_tendsto ((type_iff_barrier hM ne).mp ty)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [le_div_iff₀ hx,barrier]
  have bound := b x hx
  rw [Complex.ofReal_re] at bound
  exact le_log_iff_exp_le ((exp_pos _).trans_le bound) |>.mpr bound

theorem Lower.improve (h : Lower f 0) (d : Differentiable ℂ f) (t : TypeLimit f D) :
    Lower f D := by
  obtain ⟨K,hK,br⟩ := h.bright d
  refine ⟨K,hK,fun z hz => ?_⟩
  have b := br.density ((type_iff_barrier hK h.ne).mp t) hz
  exact (le_log_iff_exp_le (mul_pos (mul_pos hK (pow_pos (norm_pos_iff.mpr
    (one_plus_ne hz.le)) _)) (norm_pos_iff.mpr (h.ne z hz)))).mp b

theorem Lower.closed (h : Lower f D) (c : Continuous f) :
    ∃ K > 0, ∀ z ∈ half, exp (D*z.re) ≤ K * ‖1+z‖^2 * ‖f z‖ := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,fun z hz => ?_⟩
  have l : Tendsto (fun x : ℝ => (x:ℂ)+z) (𝓝[>] 0) (𝓝 z) := by
    simpa using! (Complex.continuous_ofReal.add (continuous_const (y := z))).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.continuousAt.tendsto.comp l).const_mul D).rexp
    ((((l.const_add 1).norm.pow 2).const_mul K).mul ((c.tendsto z).comp l).norm) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact b _ (add_pos_of_pos_of_nonneg (show 0 < (x:ℂ).re from hx) hz)

theorem Lower.inverse (h : Lower f D) (c : Continuous f) :
    ∃ K : ℝ, ∀ z ∈ half, ‖(f z)⁻¹‖ ≤ K*(1+‖z‖)^2 * exp (-D*z.re) := by
  obtain ⟨K,hK,b⟩ := h.closed c
  refine ⟨K,fun z hz => ?_⟩
  have bound := b z hz
  have nz : 0 < ‖f z‖ := pos_of_mul_pos_right ((exp_pos _).trans_le bound) (by positivity)
  rw [norm_inv,inv_le_iff_one_le_mul₀ nz,neg_mul,exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,
    one_le_div (exp_pos _)]
  exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_add_le (1:ℂ) z) _) hK.le)
    (norm_nonneg _))

theorem Candidate.type (h : Candidate f) : ∃ D, 2 ≤ D ∧ TypeLimit f D := by
  obtain ⟨s,a,L,hs,_,v,rfl,b⟩ := h.shifted
  have l : Lower (product a L) 2 := ⟨envelope s,hs.env_pos,b⟩
  obtain ⟨D,d,t⟩ := l.type (by norm_num) (v.entire a)
  have ne := v.open_ne a (show 0 < (1-(s:ℂ)).re by simp; linarith [hs.2])
  refine ⟨D,d,t.translate (-s) ne ?_ (fun x => by simp [center,sub_eq_add_neg])⟩
  filter_upwards [eventually_gt_atTop s] with x hx
  exact v.open_ne a (by simp; linarith)

end Pricing
