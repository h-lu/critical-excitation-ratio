module

public import Analysis46.LogLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {x a D u v : ℝ} {w : Block} {b : Bool}

def stTerm (w : Block) (u x : ℝ) := (mult w:ℝ)*amount w x/(1+u*amount w x)
def stieltjes (L : ℕ → Block) (u x : ℝ) := (∑' j, stTerm (L j) u x)/x

theorem st_nonneg (w : Block) (hu : 0 ≤ u) (x : ℝ) : 0 ≤ stTerm w u x := by
  unfold stTerm amount
  positivity

theorem Valid.st_sum (ok : Valid b L) (hu : 0 ≤ u) (x : ℝ) :
    Summable (fun j => stTerm (L j) u x) := by
  apply (ok.squares.mul_right (2*x^2)).of_nonneg_of_le (fun j => st_nonneg _ hu _)
  intro j
  have nn := amount_nn (L j) x
  refine (div_le_self (mul_nonneg (Nat.cast_nonneg _) nn)
    (le_add_of_nonneg_right (mul_nonneg hu nn))).trans ?_
  exact (mul_le_mul_of_nonneg_right (mult_le _) nn).trans_eq (by unfold amount; ring)

theorem tangent (hu : 0 < u) (hv : 0 < v) (x : ℝ) (w : Block) :
    logTerm w v x - logTerm w u x ≤ (v-u)*stTerm w u x := by
  have hn := amount_nn w x
  have hp : 0 < 1+u*amount w x := by positivity
  have hq : 0 < 1+v*amount w x := by positivity
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  rw [logTerm,logTerm,← mul_sub]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
  unfold stTerm
  field_simp
  ring

theorem Valid.tangent (ok : Valid b L) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) :
    Pricing.logScale L v x - Pricing.logScale L u x ≤ (v-u)*stieltjes L u x := by
  rw [Pricing.logScale,Pricing.logScale,← sub_div,stieltjes,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hx.le
  exact hasSum_le (fun j => Pricing.tangent hu hv x (L j)) ((ok.log_terms hv.le x).hasSum.sub
    (ok.log_terms hu.le x).hasSum) ((ok.st_sum hu.le x).hasSum.mul_left _)

theorem secant_limit (ok : Valid b L) (t : TypeLimit (product a L) D)
    (hu : 0 < u) (hv : 0 < v) (ne : v ≠ u) :
    Tendsto (fun x => (logScale L v x - logScale L u x)/(v-u)) atTop
      (𝓝 (2*(D-a)/(√v+√u))) := by
  have eq : (2*(D-a)*√v - 2*(D-a)*√u)/(v-u) = 2*(D-a)/(√v+√u) := by
    have e := sub_ne_zero.mpr ne
    rw [div_eq_div_iff e (by positivity)]
    calc
      _ = 2*(D-a)*((√v)^2-(√u)^2) := by ring
      _ = _ := by rw [sq_sqrt hv.le,sq_sqrt hu.le]
  rw [← eq]
  exact ((ok.logScale t hv).sub (ok.logScale t hu)).div_const _

theorem stieltjes_limit (ok : Valid b L) (t : TypeLimit (product a L) D) (hu : 0 < u) :
    Tendsto (stieltjes L u) atTop (𝓝 ((D-a)/√u)) := by
  have e : Tendsto (fun v => 2*(D-a)/(√v+√u)) (𝓝 u) (𝓝 ((D-a)/√u)) := by
    have h : ContinuousAt (fun v => 2*(D-a)/(√v+√u)) u := by fun_prop (disch := positivity)
    have id : 2*(D-a)/(√u+√u) = (D-a)/√u := by field_simp; ring
    rw [← id]
    exact h.tendsto
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨v,hv,l⟩ := ((show ∀ᶠ v in 𝓝[>] u, u < v from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (e.eventually (lt_mem_nhds hd)))).exists
    have val := secant_limit ok t hu (hu.trans hv) hv.ne'
    filter_upwards [eventually_gt_atTop (0:ℝ),val.eventually (lt_mem_nhds l)] with x hx hi
    exact lt_of_lt_of_le hi ((div_le_iff₀' (sub_pos.mpr hv)).mpr (ok.tangent hu (hu.trans hv) hx))
  intro d hd
  obtain ⟨v,⟨hp,hv⟩,l⟩ := ((show ∀ᶠ v in 𝓝[<] u, v ∈ Ioo 0 u from Ioo_mem_nhdsLT hu).and
    (eventually_nhdsWithin_of_eventually_nhds (e.eventually (gt_mem_nhds hd)))).exists
  have val := secant_limit ok t hu hp hv.ne
  filter_upwards [eventually_gt_atTop (0:ℝ),val.eventually (gt_mem_nhds l)] with x hx hi
  exact lt_of_le_of_lt ((le_div_iff_of_neg' (sub_neg.mpr hv)).mpr (ok.tangent hu hp hx)) hi

end Pricing
