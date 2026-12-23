module

public import Analysis46.Retention
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a r s C : ℝ} {ι : Type} {p : Filter ι} {u y : ι → ℝ}

theorem kept_canon (v : Valid true L) (hr : Tendsto u p rightZero) (hs : Tendsto y p (𝓝 0))
    (sp : ∀ᶠ i in p, y i ∈ unitRange)
    {w : ι → ℂ} {z : ℂ} (hw : Tendsto w p (𝓝 z)) :
    Tendsto (fun i => ∏' j, canonical (kept L (u i) (y i) j) (w i)) p
      (𝓝 (∏' j, canonical (L j) z)) := by
  let B := 2*(1+squares L)
  let R := ‖z‖+1
  refine tprod_limit (v.squares.mul_right (4*canonBound B R)) (kept_term hr hs hw L) ?_
  filter_upwards [sp,hr.eventually right_pos,hw.norm.eventually
    (gt_mem_nhds (lt_add_one ‖z‖))] with i si ri le
  intro j
  have k := kept_valid v ri si.1
  have e := kept_le ri si L j
  have hb : ‖(kept L (u i) (y i) j).1‖ ≤ B :=
    e.trans (mul_le_mul_of_nonneg_left (valid_size v j) zero_le_two)
  exact ((k.exact j).canonical_le hb (show ‖w i‖ ≤ R from le.le)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e 2)
      (canon_pos B R)).trans_eq (by ring))

theorem canon_reverse (v : Valid true L) (z : ℂ) :
    (∏' j, canonical (L j) z) * Complex.exp (totalMass L*z) = blockProd L z := by
  rw [canon_value v,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  rfl

theorem retained_limit (v : Valid true L) (d : Density L C)
    (hr : Tendsto u p rightZero) (hs : Tendsto y p (𝓝 0))
    (sp : ∀ᶠ i in p, y i ∈ unitRange) :
    Joint p (fun i => retained L (u i) (y i * u i)) (blockProd L) := by
  intro α l i w z hi hw
  have sp' := hi.eventually sp
  have r' := hr.comp hi
  have lim := (kept_canon v r' (hs.comp hi) sp' hw).mul
    (((kept_mass_limit v d r' (hs.comp hi)).ofReal.mul hw).cexp)
  rw [canon_reverse v] at lim
  apply lim.congr'
  filter_upwards [r'.eventually right_pos,sp'] with j hj sj
  exact (canon_reverse (kept_valid v hj sj.1) _).trans (kept_prod v hj _ _)

theorem model_retained {b α : ℝ} (hb : 0 ≤ b) (hp : 0 < α) (hr : Tendsto u p rightZero) :
    Joint p (fun i => retained (model b) (α*u i) 0) (blockProd (model b)) := by
  simpa [Function.comp_def] using retained_limit (model_valid hb) (model_density hb)
    ((right_scale hp).comp hr) (tendsto_const_nhds (x := (0:ℝ)))
      (Eventually.of_forall (fun _ => ⟨le_rfl,zero_le_one⟩))

theorem extra_joint (v : Valid true L) {c : ℝ} (cp : 0 < c) (lt : c < 1)
    (hr : Tendsto u p rightZero) :
    Joint p (fun i z => (1+u i*z)^extraCount L c (u i)) (fun _ => 1) := by
  intro α l i w z hi hw
  have t := hr.comp hi
  have sm : Tendsto (fun j => (u (i j):ℂ)*w j) l (𝓝 0) := by
    simpa [Function.comp_def] using (right_zero.comp t).ofReal.mul hw
  have lim : Tendsto (fun j => (extraCount L c (u (i j)):ℂ)*((u (i j):ℂ)*w j)) l (𝓝 0) := by
    simpa [Function.comp_def,mul_assoc] using ((extra_limit v cp lt).comp t).ofReal.mul hw
  simpa only [Complex.exp_zero] using small_power sm lim

end Pricing
