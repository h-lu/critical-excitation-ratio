module

public import Analysis46.Infinity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {L : ℕ → Block} {s a : ℝ} {b : Bool}

theorem Valid.escapes (v : Valid b L) (hs : 0 < s) (le : s*totalMass L < 2) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ z : ℂ, HasProd (fun j => z^escaped s (L j)) (z^p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (v.denom (-s))
  let J := Finset.range N
  refine ⟨∑ j ∈ J, escaped s (L j),?_,?_⟩
  · have e : ((∑ j ∈ J, escaped s (L j) : ℕ):ℝ) < 2 := by
      rw [Nat.cast_sum]
      refine lt_of_le_of_lt ?_ le
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (v.mass.sum_le_tsum J (fun j _ => mass_nonneg (v.re j))) hs.le)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => escape_cost hs (v.re j)
    exact Nat.le_of_lt_succ (by exact_mod_cast e)
  intro z
  rw [← Finset.prod_pow_eq_pow_sum]
  apply hasProd_prod_of_ne_finset_one
  intro j hj
  have ne := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (hN j (by simpa [J] using hj)))
  rw [escaped,ite_eq_right ne,pow_zero]

def center (s : ℝ) (g : ℂ → ℂ) (z : ℂ) := g (z-s) / g (1-s)

theorem Valid.unshift (v : Valid true L) (hs : Small s) (h : ∀ j, Round s (L j).1)
    (le : s*totalMass L < 2) (ha : 1 ≤ a) :
    ∃ p, Represents (center s (product a L)) p a (fun j => walk (-s) (L j)) := by
  obtain ⟨p,hp,pow⟩ := v.escapes hs.1 le
  let R := fun j => walk (-s) (L j)
  have vr : Valid false R := v.back hs.1 h
  refine ⟨p,hp,ha,vr,fun z => ?_⟩
  have ne : product a L (1-s) ≠ 0 := v.open_ne _ (by simp; linarith [hs.2])
  have ne' := vr.open_ne a (show 0 < (1:ℂ).re from zero_lt_one)
  have eq : (∏' j, factor (L j) (z-s)) * (∏' j, factor (R j) 1) =
      (∏' j, factor (L j) (1-s)) * ((∏' j, factor (R j) z) * z^p) := by
    rw [← (v.multi _).tprod_mul (vr.multi _),
      ← ((v.multi _).hasProd.mul ((vr.multi _).hasProd.mul (pow z))).tprod_eq]
    exact tprod_congr fun j => back_factor hs.1 _ _
  change center s (product a L) z = z^p * product a R z / product a R 1
  rw [center,div_eq_div_iff ne ne']
  have e : Complex.exp (a*(z-(s:ℂ))) * Complex.exp ((a:ℂ)*1) =
      Complex.exp (a*(1-(s:ℂ))) * Complex.exp (a*z) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  simp only [product]
  rw [mul_mul_mul_comm,e,eq]
  ring

theorem select_small :
    ∃ s, Small s ∧ s*(shiftBound s limitPrice - 1) < 2 := by
  have cont : ContinuousAt (fun s => raisedPrice s limitPrice) 0 := by
    unfold raisedPrice
    fun_prop (disch := norm_num)
  have hi : raisedPrice 0 limitPrice < 1 := by simpa [raisedPrice] using limit_lt_one
  have h : ∀ᶠ s in 𝓝[>] (0:ℝ), raisedPrice s limitPrice < 1 ∧ s < 1/4 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((cont.tendsto.eventually (gt_mem_nhds hi)).and (eventually_lt_nhds (by norm_num)))
  obtain ⟨s,sp,b,sm⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and h).exists
  have hs : Small s := ⟨sp,sm⟩
  have gap : 0 < 1-s*limitPrice := by
    linarith [hs.gap (show limitPrice ≤ 2 by linarith [limit_lt_one])]
  have eq : s*(shiftBound s limitPrice - 1) = 2 - s*(1-raisedPrice s limitPrice) := by
    unfold shiftBound raisedPrice
    field_simp
    ring
  exact ⟨s,hs,by rw [eq]; exact sub_lt_self _ (mul_pos sp (sub_pos.mpr b))⟩

end Pricing
