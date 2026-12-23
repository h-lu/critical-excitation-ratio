module

public import Analysis46.InnerProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L M : ℕ → Block} {r A D a b c s α β : ℝ}

theorem right_scale (p : 0 < α) : Tendsto (fun r => α*r) rightZero rightZero :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.const_mul α,
    right_pos.mono fun _ pr => mul_pos p pr⟩

theorem Density.scaled (d : Density L A) (p : 0 < α) :
    Tendsto (fun r => r * count L (α*r)) rightZero (𝓝 (A/α)) := by
  apply ((Tendsto.comp d (right_scale p)).div_const α).congr
  intro r
  simp only [Function.comp_apply]
  field_simp

/-- The multiplicity comparison is imposed at every intermediate cutoff. -/
def Separated (L M : ℕ → Block) (α c r : ℝ) :=
  count M (α*r) ≤ count L r ∧ ∀ x ∈ Ioc 0 (α*r),
    count M x - count M (α*r) ≤ count L (x/c) - count L r

theorem separate (d : Density L A) (e : Density M D) (ha : 0 < A)
    (p : 0 < α) (q : α < c) (gap : D < α*A) :
    ∀ᶠ r in rightZero, Separated L M α c r := by
  have pc := p.trans q
  have n : 0 < A-D/α := sub_pos.mpr ((div_lt_iff₀' p).mpr gap)
  have lim := (show Tendsto (fun r => r * count L r) rightZero (𝓝 A) from d).sub (e.scaled p)
  have lim' : Tendsto (fun x => x*count L (x/c) - x*count M x) rightZero (𝓝 (c*A-D)) := by
    have l := (d.scaled (inv_pos.mpr pc)).sub (show Tendsto (fun r => r*count M r)
      rightZero (𝓝 D) from e)
    simpa [div_inv_eq_mul,inv_mul_eq_div,mul_comm A c] using l
  obtain ⟨v,hv,vl⟩ := exists_between (show α*(A-D/α) < c*A-D by
    rw [mul_sub,mul_div_cancel₀ _ p.ne']; linarith [mul_lt_mul_of_pos_right q ha])
  obtain ⟨δ,hδ,sm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (lim'.eventually (lt_mem_nhds vl))
  filter_upwards [right_pos,(lim.const_mul α).eventually (gt_mem_nhds hv),
    lim.eventually (lt_mem_nhds n), (right_scale p).eventually
      (right_zero.eventually (gt_mem_nhds (show 0 < δ from hδ)))] with r hr b lo small
  have size : count M (α*r) ≤ count L r :=
    le_of_mul_le_mul_left (sub_nonneg.mp lo.le) hr
  refine ⟨size,fun x hx => ?_⟩
  have l : v < x * count L (x/c) - x * count M x := sm ⟨hx.1,hx.2.trans small.le⟩
  apply le_of_mul_le_mul_left _ hx.1
  linarith only [l,b,mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr size)]

theorem model_zero (hr : 0 < r) : count (model 0) r = 0 := by
  simp [count,model,mu,not_le.mpr hr]

theorem separate_zero (v : Valid true L) (p : 0 < α) (q : α < c) (hr : 0 < r) :
    Separated L (model 0) α c r := by
  have pc := p.trans q
  rw [Separated,model_zero (mul_pos p hr)]
  refine ⟨count_nonneg _ _,fun x hx => ?_⟩
  rw [model_zero hx.1,sub_zero,sub_nonneg]
  exact count_anti v (div_pos hx.1 pc) ((div_le_iff₀' pc).mpr
    (hx.2.trans (mul_le_mul_of_nonneg_right q.le hr.le)))

theorem inner_compare (v : Valid true L) (d : Density L A) (hb : 0 < b)
    (p : 0 < α) (q : α ≤ 1) (gap : 2*b/π < A) (hs : 0 < s) :
    ∀ᶠ r in rightZero, count (model b) (α*r) ≤ count L r →
      ∀ z : ℂ, z.re = 0 → 1 ≤ r*‖z‖ → ‖retained (model b) (α*r) 0 z‖ ≤ ‖retained L r (s*r) z‖ := by
  let B := log (s^2)
  have md := model_density hb.le
  have lim : Tendsto (fun r => r * count (model b) (α*r) * (surcharge B b*r))
      rightZero (𝓝 0) := by simpa using (md.scaled p).mul (right_zero.const_mul (surcharge B b))
  filter_upwards [right_pos,potential_gap v (model_valid hb.le) d md gap B,
    lim.eventually (gt_mem_nhds (half_pos (premium_pos gap B)))] with r pr g e
  intro size z hz big
  refine retained_compare v hb (mul_pos p pr) (mul_le_of_le_one_left pr.le q)
    hs size (fun u hu => ?_) hz big
  apply le_of_mul_le_mul_left _ pr
  rw [← mul_assoc]
  exact e.le.trans (g u hu).le

end Pricing
