module

public import Analysis46.WarpLists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {w : Block} {L : ℕ → Block} {s a : ℝ} {x : ℂ} {b : Bool}

theorem linear_translation (ne : 1+s*x ≠ 0) (z : ℂ) :
    1 + x*(s+z) = (1+x*s) * (1+warp s x*z) := by
  rw [mul_comm x (s:ℂ),warp]
  rw [mul_add (1+(s:ℂ)*x),mul_one,← mul_assoc (1+(s:ℂ)*x),mul_div_cancel₀ _ ne]
  ring

theorem walk_factor (ne : 1+s*w.1 ≠ 0) (z : ℂ) :
    factor w (s+z) = factor w s * factor (walk s w) z := by
  have c : 1+s*conj w.1 ≠ 0 := by
    intro h
    apply ne
    simpa using congrArg conj h
  simp only [factor,walk,warp_conj,linear_translation ne,linear_translation c]
  split <;> ring

theorem Valid.translate (v : Valid b L) (hs : 0 < s) (a : ℝ) (z : ℂ) :
    product a L (s+z) = product a L s * product a (fun j => walk s (L j)) z := by
  simp only [product,mul_add,Complex.exp_add]
  rw [mul_mul_mul_comm (Complex.exp _)
    (∏' j, factor (L j) s) (Complex.exp _) (∏' j, factor (walk s (L j)) z),
    ← (v.multi s).tprod_mul ((v.forward hs).multi z)]
  apply congrArg
  exact tprod_congr fun j => walk_factor (warp_denom hs.le (v.re j)) z

def escaped (s : ℝ) (w : Block) := if 1 + (-s:ℝ) * w.1 = (0:ℂ) then mult w else 0

theorem infinity_eq (_hs : 0 < s) (h : 1+(-s:ℝ)*x = (0:ℂ)) : x = (s:ℂ)⁻¹ := by
  have eq : (s:ℂ)*x = 1 := by
    rw [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  exact eq_inv_of_mul_eq_one_right eq

theorem escape_cost (hs : 0 < s) (hw : 0 ≤ w.1.re) :
    (escaped s w:ℝ) ≤ s*mass w := by
  unfold escaped
  split
  · rename_i eq
    rw [mass,infinity_eq hs eq,← Complex.ofReal_inv,Complex.ofReal_re]
    exact le_of_eq (by field_simp)
  rw [Nat.cast_zero]
  exact mul_nonneg hs.le (mass_nonneg hw)

theorem back_factor (hs : 0 < s) (w : Block) (z : ℂ) :
    factor w (z-s) * factor (walk (-s) w) 1 =
      factor w (1-s) * (factor (walk (-s) w) z * z ^ escaped s w) := by
  have sub (x : ℂ) : x-s = ((-s:ℝ):ℂ)+x := by push_cast; ring
  unfold escaped
  split
  · rename_i eq
    have real : conj w.1 = w.1 := by rw [infinity_eq hs eq]; simp
    have zero : warp (-s) w.1 = 0 := by rw [warp,eq,div_zero]
    have lin (y : ℂ) : 1+w.1*(y-s) = w.1*y := by
      rw [infinity_eq hs eq,mul_sub,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
      ring
    simp only [factor,walk,real,zero,lin,map_zero,zero_mul,add_zero,ite_self,mul_one,one_mul,mult]
    split <;> ring
  · rename_i ne
    rw [sub z,sub 1,walk_factor ne z,walk_factor ne 1,pow_zero]
    ring

end Pricing
