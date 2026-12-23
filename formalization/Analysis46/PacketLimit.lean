module

public import Analysis46.Extract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {ι : Type} {p : Filter ι} {s T : ℝ} {H : ι → List Block} {L : ℕ → Block}

theorem canon_recover {a : ℝ} {b : Bool} (v : Valid b L) (z : ℂ) :
    Complex.exp (a*z) * (∏' j, canonical (L j) z) = product (a-totalMass L) L z := by
  rw [canon_value v,mul_left_comm,← Complex.exp_add,product,mul_comm,
    Complex.ofReal_sub,sub_mul,sub_eq_add_neg]

theorem canon_pad (hs : 0 < s) {K : List Block} (good : ChainBound s K) (z : ℂ) :
    Complex.exp (((K.map mass).sum:ℂ)*z) * (∏' j, canonical (pad K j) z) = added K z := by
  have m : totalMass (pad K) = (K.map mass).sum := (pad_mass K).tsum_eq
  rw [canon_recover (pad_valid hs good.valid),m,sub_self,product,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_mul,(pad_factors _ _).tprod_eq]

theorem Blocks.joint [p.NeBot] (b : Blocks p s H L T) :
    Joint p (fun i => added (H i)) (product (T-totalMass L) L) := by
  intro α l i w z hi hw
  let R := ‖z‖+1
  let C := cutoff s
  have bound := ((d_sq.mul_left (C^2)).mul_right (canonBound C R))
  have lim : Tendsto (fun t => ∏' j, canonical (pad (H (i t)) j) (w t)) l
      (𝓝 (∏' j, canonical (L j) z)) := by
    refine tprod_limit bound (fun j => canonical_limit ((b.terms j).comp hi) hw) ?_
    filter_upwards [hi.eventually b.good,hw.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))]
      with t good ht
    intro j
    refine ((pad_round good.valid j).1.canonical_le (good.norm b.small j)
      (show ‖w t‖ ≤ R from ht.le)).trans ?_
    rw [← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (good.decay j) 2) (canon_pos ..)
  rw [← canon_recover b.valid]
  apply ((((b.total.comp hi).ofReal.mul hw).cexp).mul lim).congr'
  filter_upwards [hi.eventually b.good] with t h
  exact canon_pad b.small.1 h _

end Pricing
