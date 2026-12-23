module

public import Analysis46.LayerLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L M : ℕ → Block} {r A B D u δ : ℝ}

def premium (A D B : ℝ) := (A-D)*(B+log (1+exp (-B)))
def allowance (B : ℝ) := ∫ v in Ioi B, slowExp v

theorem premium_pos (gap : D < A) (B : ℝ) : 0 < premium A D B := by
  have h : -B < log (1+exp (-B)) :=
    (lt_log_iff_exp_lt (by positivity)).mpr (lt_add_of_pos_left _ zero_lt_one)
  exact mul_pos (sub_pos.mpr gap) (by linarith)

theorem potential_lower (l : Valid true L) (m : Valid true M)
    (d : Density L A) (e : Density M D) (gap : D < A) (hp : 0 < δ) (B : ℝ) :
    ∀ᶠ r in rightZero, ∀ u ∈ unitRange,
      B*(r*count L r - r*count M r)+(A-D)*log (1+exp (-B))-2*δ*allowance B ≤
        r * (potential L r B u - potential M r B u) := by
  filter_upwards [layer_lower l m d e gap hp,right_pos] with r b hr
  intro u hu
  have left := (logistic_int B).1.const_mul (A-D)
  have right := (slow_int B).const_mul (2*δ)
  obtain ⟨i,ei⟩ := layer_formula l hr B u
  obtain ⟨j,ej⟩ := layer_formula m hr B u
  have val := integral_mono (left.sub right) ((i.sub j).const_mul r) (b u hu)
  simp only [Pi.sub_apply,integral_sub left right,integral_const_mul,integral_sub i j,ei,ej,(logistic_int B).2]
    at val
  unfold allowance
  linarith

theorem potential_gap (l : Valid true L) (m : Valid true M)
    (d : Density L A) (e : Density M D) (gap : D < A) (B : ℝ) :
    ∀ᶠ r in rightZero, ∀ u ∈ unitRange,
      premium A D B / 2 < r * (potential L r B u - potential M r B u) := by
  have pos := premium_pos gap B
  have small : ∀ᶠ δ in rightZero, premium A D B / 2 <
      B*(A-D)+(A-D)*log (1+exp (-B))-2*δ*allowance B := by
    refine eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_)
    change premium A D B / 2 < B*(A-D)+(A-D)*log (1+exp (-B))-2*0*allowance B
    unfold premium at *
    linarith
  obtain ⟨δ,hδ,k⟩ := (right_pos.and small).exists
  unfold Density at d e
  have lim := (((d.sub e).const_mul B).add_const ((A-D)*log (1+exp (-B)))).sub_const
    (2*δ*allowance B)
  filter_upwards [potential_lower l m d e gap hδ B,lim.eventually (lt_mem_nhds k)] with r b h
  exact fun u hu => lt_of_lt_of_le h (b u hu)

end Pricing
