module

public import Analysis46.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation

variable {ι : Type} {p : Filter ι} {F G : ι → ℂ → ℂ} {U V : ℂ → ℂ}
    {u : ι → ℂ} {ξ z : ℂ}

theorem Controlled.one (p : Filter ι) : Controlled p (fun _ _ => 1) (fun _ => 1) :=
  ⟨Origin.one p, Eventually.of_forall (fun _ => continuousOn_const),
    ⟨1,zero_lt_one,Eventually.of_forall (fun _ _ _ => norm_one.le)⟩,
    fun _ _ => tendsto_const_nhds⟩

theorem Controlled.pow (f : Controlled p F U) (n : ℕ) :
    Controlled p (fun i z => (F i z)^n) (fun z => (U z)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Controlled.one p
  | succ n ih => simp only [pow_succ]; exact ih.mul f

theorem Controlled.prod {α : Type} (J : Finset α) {A : α → ι → ℂ → ℂ} {B : α → ℂ → ℂ}
    (h : ∀ j ∈ J, Controlled p (A j) (B j)) :
    Controlled p (fun i z => ∏ j ∈ J, A j i z) (fun z => ∏ j ∈ J, B j z) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Controlled.one p
  | @insert j J hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun k hk =>
      h _ (Finset.mem_insert_of_mem hk))

theorem Controlled.congr (f : Controlled p F U) (fg : ∀ᶠ i in p, F i = G i)
    (uv : U = V) : Controlled p G V := by
  subst V
  have ev : ∀ᶠ q in p ×ˢ 𝓝 (0:ℂ), F q.1 = G q.1 := tendsto_fst.eventually fg
  obtain ⟨K,hK,b⟩ := f.bounded
  refine ⟨⟨?_,?_,f.origin.lim.congr' (ev.mono fun q eq => congrFun eq _)⟩,
    ?_,⟨K,hK,?_⟩,fun z hz => (f.point z hz).congr' (fg.mono fun _ eq => congrFun eq _)⟩
  · filter_upwards [f.origin.zero,fg] with i hi eq; rwa [← eq]
  · filter_upwards [f.origin.diff,ev] with q hi eq; rwa [← eq]
  · filter_upwards [f.continuous,fg] with i hi eq; rwa [← eq]
  filter_upwards [b,fg] with i hi eq; rwa [← eq]

theorem origin_linear (hu : Tendsto u p (𝓝 ξ)) :
    Origin p (fun i z => 1 + u i * z) := by
  refine ⟨Eventually.of_forall (by simp),Eventually.of_forall (by intro; fun_prop),?_⟩
  simpa using (((hu.comp (tendsto_fst (g := 𝓝 (0:ℂ)))).mul tendsto_snd).const_add 1)

def straight (ξ z : ℂ) := (1 + ξ*z) / (1+z)

theorem straight_bound (hz : z ∈ half) (ξ : ℂ) : ‖straight ξ z‖ ≤ 1 + ‖ξ‖ := by
  have large : ‖z‖ ≤ ‖1+z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_one_add_sq]
    linarith [show 0 ≤ z.re from hz]
  have one := norm_one_add_ge hz
  rw [straight,norm_div,div_le_iff₀ (zero_lt_one.trans_le one),add_mul,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add one (mul_le_mul_of_nonneg_left large (norm_nonneg _))

theorem straight_control (hu : Tendsto u p (𝓝 ξ)) :
    Controlled p (fun i => straight (u i)) (straight ξ) := by
  refine ⟨(origin_linear hu).div (Origin.const (U := fun z => 1+z) p (by simp) (by fun_prop)),
    Eventually.of_forall (fun i => ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun _ hz => one_plus_ne hz)),⟨1+(‖ξ‖+1),by positivity,?_⟩,?_⟩
  · filter_upwards [hu.norm.eventually (gt_mem_nhds (lt_add_one _))] with i le
    exact fun z hz => (straight_bound hz _).trans (by linarith)
  intro z hz
  exact ((hu.mul_const z).const_add 1).div_const _

theorem inv_straight_bound (hp : 0 < ξ.re) (hz : z ∈ half) :
    ‖(straight ξ z)⁻¹‖ ≤ 1/ξ.re + ‖ξ‖⁻¹ * (ξ⁻¹.re)⁻¹ := by
  have ne : ξ ≠ 0 := by intro h; simp [h] at hp
  have zp : 0 < ξ⁻¹.re := by rw [Complex.inv_re]; exact div_pos hp (Complex.normSq_pos.mpr ne)
  have div : ‖(1 + ξ*z)⁻¹‖ ≤ ‖ξ‖⁻¹ * (ξ⁻¹.re)⁻¹ := by
    rw [show 1 + ξ*z = ξ*(ξ⁻¹+z) by rw [mul_add,mul_inv_cancel₀ ne],norm_inv,norm_mul,mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact one_div_le_one_div_of_le zp ((le_add_of_nonneg_right (show 0 ≤ z.re from hz)).trans
      (Complex.re_le_norm (ξ⁻¹+z))) |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])
  have small : ‖z / (1+ξ*z)‖ ≤ 1/ξ.re := by
    by_cases ze : z = 0
    · simp [ze,hp.le]
    rw [show z / (1+ξ*z) = 1/(z⁻¹+ξ) by
      rw [div_eq_div_iff (factor_ne_half hp hz) (show z⁻¹+ξ ≠ 0 from
        fun h => (add_pos_of_nonneg_of_pos (show 0 ≤ z⁻¹.re from in_half_inv hz)
          hp).ne (by simpa using congrArg Complex.re h.symm))]
      rw [mul_add,mul_inv_cancel₀ ze]; ring, norm_div,norm_one]
    exact one_div_le_one_div_of_le hp
      ((le_add_of_nonneg_left (show 0 ≤ z⁻¹.re from in_half_inv hz)).trans
        (Complex.re_le_norm (z⁻¹+ξ)))
  rw [straight,inv_div,add_comm (1:ℂ) z,add_div,one_div]
  exact (norm_add_le _ _).trans (add_le_add small
    div)

end Pricing
