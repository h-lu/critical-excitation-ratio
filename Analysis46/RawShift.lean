module

public import Analysis46.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {s a D : ℝ} {w : Block} {L : ℕ → Block} {f : ℂ → ℂ} {p : ℕ} {h : ℝ → ℝ}

def front (w : Block) (L : ℕ → Block) : ℕ → Block
  | 0 => w
  | j+1 => L j

theorem Valid.cons (v : Valid true L) (pos : Positive w) : Valid true (front w L) := by
  constructor
  · rintro (_ | j)
    · exact ⟨⟨pos.1.le,fun _ _ => pos.1⟩,pos.2⟩
    exact v.1 j
  exact (summable_nat_add_iff 1).mp v.2

theorem Valid.front (v : Valid true L) (pos : Positive w) (a : ℝ) (z : ℂ) :
    product a (Pricing.front w L) z = factor w z * product a L z := by
  have eq : ∏' j, factor (Pricing.front w L j) z = (∏' j, factor (L j) z) * factor w z := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((v.cons pos).multi z).hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1))
      ((v.multi z).hasProd.tendsto_prod_nat.mul_const (factor w z)) ?_
    exact Eventually.of_forall fun n =>
      Finset.prod_range_succ' (fun j => factor (Pricing.front w L j) z) n
  rw [product,eq,product]
  ring

def sectionAt (f : ℂ → ℂ) (s : ℝ) (z : ℂ) := f (s+z) / f s

theorem Represents.shiftProduct (r : Represents f p a L) (hs : 0 < s) :
    ∃ K, Valid true K ∧ sectionAt f s = product a K := by
  have v := r.2.2.1
  let K := fun j => walk s (L j)
  have valid : Valid true K := v.forward hs
  have sb := v.open_ne a (show 0 < (s:ℂ).re from hs)
  have ob := v.open_ne a (show 0 < (1:ℂ).re from zero_lt_one)
  have sn := Complex.ofReal_ne_zero.mpr hs.ne'
  have eq (z : ℂ) : sectionAt f s z = (1+(s:ℂ)⁻¹*z)^p * product a K z := by
    rw [sectionAt,r.2.2.2,r.2.2.2,div_div_div_cancel_right₀ ob,v.translate hs,
      show (s:ℂ)+z = s*(1+(s:ℂ)⁻¹*z) by rw [mul_add,mul_one,← mul_assoc,
        mul_inv_cancel₀ sn,one_mul],mul_pow]
    change (_ * _) * (_ * product a K z) / _ = _
    field_simp
  have le := r.1
  rcases (show p = 0 ∨ p = 1 by omega) with h|h
  · exact ⟨K,valid,funext fun z => by rw [eq,h,pow_zero,one_mul]⟩
  have pos : Positive ((s:ℂ)⁻¹,false) := by
    rw [← Complex.ofReal_inv]
    simp [Positive,Exact,hs]
  exact ⟨_,valid.cons pos,funext fun z => by rw [eq,h,pow_one,valid.front pos];simp [factor]⟩

theorem Represents.shiftType (r : Represents f p a L) (hs : 0 < s) (t : TypeLimit f D) :
    TypeLimit (sectionAt f s) D := by
  apply t.translate s (r.ne (show 0 < (s:ℂ).re from hs))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact r.ne (add_pos hx hs)
  exact fun x => by rw [sectionAt,add_comm]

theorem shifted_tracks (t : Shifted f s h) :
    Tracks (fun z => f s / f (s+z)) h := t

theorem shifted_inv (t : Shifted f s h) :
    Inverse (sectionAt f s) h := by
  refine ⟨t.1,fun z hz => ?_⟩
  rw [t.2 _ hz,sectionAt,inv_div]

end Pricing
