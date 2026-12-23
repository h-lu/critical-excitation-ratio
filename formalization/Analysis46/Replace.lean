module

public import Analysis46.RetentionLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a b c α β K : ℝ} {r : ℕ → ℝ} {z : ℂ}

theorem retained_diff (L : ℕ → Block) (r s : ℝ) : Differentiable ℂ (retained L r s) :=
  Differentiable.fun_finsetProd (fun _ _ => factor_diff _)

theorem origin_joint {F : ℕ → ℂ → ℂ} {U : ℂ → ℂ}
    (lim : Joint atTop F U) (one : U 0 = 1)
    (zero : ∀ i, F i 0 = 1) (diff : ∀ i, Differentiable ℂ (F i)) : Origin atTop F :=
  ⟨Eventually.of_forall zero,Eventually.of_forall fun _ => diff _ _,
    one ▸ lim tendsto_fst tendsto_snd⟩

theorem block_zero (L : ℕ → Block) : blockProd L 0 = 1 := by simp [blockProd]

theorem Decays.joint (g : Decays a β L) (p : Radii b α c) (hr : Tendsto r atTop rightZero) :
    Joint atTop (fun i => added (additions L c (d i) (r i))) (blockProd L) := by
  have h := retained_limit g.valid g.density hr d_zero
    (Eventually.of_forall fun n => ⟨(d_pos n).le,d_le n⟩)
  have j := extra_joint g.valid (p.pos.trans p.gap) p.small hr
  intro τ l i w z hi hw
  simp_rw [additions_prod]
  simpa using (h hi hw).mul (j hi hw)

theorem Decays.exchange_origin (g : Decays a β L) (p : Radii b α c) (hr : Tendsto r atTop rightZero)
    (su : ∀ n, Suitable L a b α c K (d n) (r n)) :
    Origin atTop (fun i => exchange a b L α c (d i) (r i)) := by
  have inv := (Origin.const (atTop : Filter ℕ) (twin_zero a b) (twin_diff a b)).inv
  have num := origin_joint (model_retained p.model_nonneg p.pos hr) (block_zero _)
    (fun _ => by simp [retained]) (fun _ => retained_diff _ _ _)
  have den := origin_joint (g.joint p hr) (block_zero _)
    (fun _ => added_zero _) (fun _ => added_diff _)
  have base := (inv.mul num).mul den.inv
  have eq (i : ℕ) (z : ℂ) (ne : 1+z ≠ 0) :
      exchange a b L α c (d i) (r i) z = (twin a b z)⁻¹ * retained (model b) (α*r i) 0 z *
        (added (additions L c (d i) (r i)) z)⁻¹ := by
    rw [exchange,(su i).1.source_formula ne,erasures_prod]
  have near : ∀ᶠ z in 𝓝 (0:ℂ), 1+z ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.tendsto.eventually_ne (by simp)
  refine ⟨base.zero.mono (fun i e => (eq i 0 (by simp)).trans e),?_,base.lim.congr' ?_⟩
  · filter_upwards [base.diff,tendsto_snd.eventually (eventually_eventually_nhds.mpr near)]
      with q diff zne
    exact diff.congr_of_eventuallyEq (zne.mono fun _ h => eq _ _ h)
  filter_upwards [tendsto_snd.eventually near] with q h using (eq _ _ h).symm

theorem Decays.exchange_point (g : Decays a β L) (p : Radii b α c) (hr : Tendsto r atTop rightZero)
    (su : ∀ n, Suitable L a b α c K (d n) (r n)) (hz : z ∈ half) :
    Tendsto (fun i => exchange a b L α c (d i) (r i) z) atTop (𝓝 (product a L z)⁻¹) := by
  have num := (model_retained p.model_nonneg p.pos hr).point z
  have den := (g.joint p hr).point z
  have lim := (num.const_mul (twin a b z)⁻¹).mul (den.inv₀ (g.valid.block_ne hz))
  have ne := (model_valid p.model_nonneg).block_ne hz
  have eq : (twin a b z)⁻¹ * blockProd (model b) z * (blockProd L z)⁻¹ =
      (product a L z)⁻¹ := by
    rw [← model_twin a p.model_nonneg hz]
    change (Complex.exp (a*z)*blockProd (model b) z)⁻¹ * blockProd (model b) z *
      (blockProd L z)⁻¹ = (Complex.exp (a*z)*blockProd L z)⁻¹
    rw [mul_inv,mul_assoc _ (_⁻¹) _,inv_mul_cancel₀ ne,mul_one,mul_inv]
  rw [eq] at lim
  apply lim.congr
  intro i
  rw [exchange,(su i).1.source_formula (Excitation.one_plus_ne hz),erasures_prod]

theorem Decays.replace (g : Decays a β L) :
    ∃ (b α c : ℝ) (r : ℕ → ℝ), (∀ n, Data a b (eraseSet b α (r n)) (additions L c (d n) (r n))) ∧
      Tendsto (fun n => tube (exchange a b L α c (d n) (r n))
        (fun z => (product a L z)⁻¹)) atTop (𝓝 0) ∧
      ∀ z ∈ half, Tendsto (fun n => exchange a b L α c (d n) (r n) z) atTop
        (𝓝 (product a L z)⁻¹) := by
  obtain ⟨b,α,c,K,r,p,hr,su⟩ := g.sequence
  have lim := fun z hz => g.exchange_point p hr su (z := z) hz
  exact ⟨b,α,c,r,fun i => (su i).1,tube_limit g.regular
    (Eventually.of_forall fun i => (su i).1.regular) (g.exchange_origin p hr su).bands
      ⟨K,Eventually.of_forall fun i => (su i).2⟩ lim,lim⟩

end Pricing
