module

public import Analysis46.ModelPoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a b r s A : ℝ} {z : ℂ}

theorem twin_upper (a : ℝ) (hb : 0 ≤ b) (hz : z ∈ half) :
    ‖twin a b z‖ ≤ exp ((a+b)*z.re) := by
  have qp := q_pos
  rw [twin,mixPair,norm_div,show ‖1+(q:ℂ)‖ = 1+q by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]]
  refine (div_le_iff₀ (by positivity)).mpr ((norm_add_le _ _).trans ?_)
  rw [norm_mul,Complex.norm_of_nonneg qp.le,Complex.norm_exp,Complex.norm_exp,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_add,mul_one,mul_comm _ q]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) hz)) qp.le)

theorem model_type (hb : 0 ≤ b) : TypeLimit (product 0 (model b)) b := by
  have lim : Tendsto (fun x : ℝ => b - log Q / x) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := log Q) |>.div_atTop (tendsto_id (α := ℝ))).const_sub b
  have h : ∀ᶠ x : ℝ in atTop, b-log Q/x ≤ log ‖product 0 (model b) x‖ / x ∧
      log ‖product 0 (model b) x‖ / x ≤ b := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hz : (x:ℂ) ∈ half := hx.le
    have p := norm_pos_iff.mpr (twin_ne (a := 0) hb hz)
    have upper := Real.log_le_log p (twin_upper 0 hb hz)
    have lower := Real.log_le_log (exp_pos _) (twin_le (a := 0) hb hz)
    rw [log_exp,zero_add,Complex.ofReal_re] at upper
    rw [log_exp,zero_add,Complex.ofReal_re,log_mul Q_pos.ne' p.ne'] at lower
    rw [model_twin 0 hb hz,le_div_iff₀ hx,div_le_iff₀ hx,sub_mul,div_mul_cancel₀ _ hx.ne']
    exact ⟨by linarith,upper⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (h.mono fun _ e => e.1) (h.mono fun _ e => e.2)

theorem model_density (hb : 0 ≤ b) : Density (model b) (2*b/π) := by
  simpa using (model_valid hb).density (model_type hb)

theorem model_count (hb : 0 ≤ b) (hr : 0 < r) :
    count (model b) r = 2*(cut (model b) r).card := by
  rw [(model_valid hb).count_eq hr]
  simp [model,mult,mul_comm]

theorem count_anti (v : Valid true L) (hr : 0 < r) (hs : r ≤ s) : count L s ≤ count L r := by
  apply (v.count_sum (hr.trans_le hs)).tsum_le_tsum _ (v.count_sum hr)
  intro j
  split
  next le => rw [ite_eq_left (hs.trans le)]
  split <;> positivity

theorem Density.global_bound (d : Density L A) (v : Valid true L) :
    ∃ B : ℝ, 0 < B ∧ ∀ r > (0:ℝ), r * count L r ≤ B := by
  obtain ⟨δ,p,sm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp d.bound
  have t : 0 < δ := p
  let R := 1+squares L
  have br (j : ℕ) : ‖(L j).1‖ ≤ R := by
    have q : ‖(L j).1‖^2 ≤ squares L := v.squares.le_tsum j (fun _ _ => sq_nonneg _)
    unfold R
    nlinarith [sq_nonneg (‖(L j).1‖-1)]
  refine ⟨max (|A|+1) (R*count L δ),by positivity,fun r hr => ?_⟩
  rcases lt_or_ge r δ with h|h
  · have q : r * count L r ≤ A+1 := sm ⟨hr,h.le⟩
    exact (q.trans (add_le_add (le_abs_self _) le_rfl)).trans (le_max_left ..)
  by_cases le : r ≤ R
  · exact (mul_le_mul le (count_anti v t h) (count_nonneg _ _) (hr.le.trans le)).trans
      (le_max_right ..)
  have e : count L r = 0 := by
    rw [v.count_eq hr]
    exact Finset.sum_eq_zero fun j hj => (le (((v.cut_mem hr).mp hj).trans (br j))).elim
  rw [e,mul_zero]
  positivity

end Pricing
