module

public import Analysis46.Decay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {s a r : ℝ} {z : ℂ}

def blockProd (L : ℕ → Block) (z : ℂ) := ∏' j, factor (L j) z
def retained (L : ℕ → Block) (r s : ℝ) (z : ℂ) :=
  ∏ j ∈ cut L r, factor (pushReal s (L j)) z
def degree (L : ℕ → Block) (r : ℝ) := ∑ j ∈ cut L r, mult (L j)

theorem Valid.degree (v : Valid true L) (hr : 0 < r) :
    (Pricing.degree L r:ℝ) = count L r := by
  rw [v.count_eq hr,Pricing.degree,Nat.cast_sum]

theorem Valid.split_move (v : Valid true L) (hr : 0 < r) (s : ℝ) (z : ℂ) :
    blockProd (Pricing.relocate L r s) z =
    retained L r s z * blockProd (Pricing.rest L r) z := by
  let f := fun j => if r ≤ ‖(L j).1‖ then factor (pushReal s (L j)) z else 1
  have h : HasProd f (retained L r s z) := by
    have eq : retained L r s z = ∏ j ∈ cut L r, f j :=
      Finset.prod_congr rfl fun _ hj => (ite_eq_left ((v.cut_mem hr).mp hj)).symm
    rw [eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hj => ite_eq_right (mt (v.cut_mem hr).mpr hj))
  refine Eq.trans (tprod_congr ?_) (h.mul ((v.rest hr).multi z).hasProd).tprod_eq
  intro j
  unfold f Pricing.relocate Pricing.rest
  split <;> simp_all only [factor_empty,mul_one,one_mul]

theorem Valid.split_old (v : Valid true L) (hr : 0 < r) (z : ℂ) :
    blockProd L z = retained L r 0 z * blockProd (Pricing.rest L r) z := by
  rw [← v.split_move hr]
  rw [show Pricing.relocate L r 0 = L from by funext j; simp [Pricing.relocate,pushReal]]

theorem factor_warp (hs : 0 ≤ s) (hz : z ∈ half) (w : Block) :
    factor w (warp s z) * (1+s*z)^mult w = factor (pushReal s w) z := by
  have ne := warp_denom hs hz
  have step (x : ℂ) : (1+x*warp s z)*(1+s*z) = 1+(x+s)*z := by
    rw [add_mul 1 (x*_),mul_assoc x,warp,div_mul_cancel₀ _ ne]
    ring
  rcases w with ⟨x,_|_⟩
  · simpa [factor,pushReal,mult] using step x
  simp only [factor,pushReal,mult,ite_true,map_add,Complex.conj_ofReal,sq]
  rw [mul_mul_mul_comm,step,step]

theorem retained_warp (L : ℕ → Block) (r : ℝ) (hs : 0 ≤ s) (hz : z ∈ half) :
    retained L r 0 (warp s z) * (1+s*z)^degree L r = retained L r s z := by
  rw [retained,degree,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [show pushReal 0 (L j) = L j by simp [pushReal],factor_warp hs hz]

theorem Valid.warp_transfer (v : Valid true L) (hr : 0 < r) (hs : 0 ≤ s) (hz : z ∈ half) :
    blockProd L (warp s z) * (1+s*z)^Pricing.degree L r =
      retained L r s z * blockProd (Pricing.rest L r) (warp s z) := by
  rw [v.split_old hr,mul_right_comm,retained_warp L _ hs hz]

theorem Valid.ne_factor (v : Valid true L) (hz : z ∈ half) (j : ℕ) :
    factor (L j) z ≠ 0 := by
  by_cases n : (L j).1 = 0
  · simp [factor,n]
  exact Positive.ne ⟨(v.1 j).1.2 rfl n,v.exact j⟩ hz

theorem Valid.ne_single (v : Valid true L) (hz : z ∈ half) (j : ℕ) : 1+(L j).1*z ≠ 0 :=
  left_ne_zero_of_mul (v.ne_factor hz j)

theorem Valid.ne_conj (v : Valid true L) (hz : z ∈ half) (j : ℕ) : 1+conj (L j).1*z ≠ 0 := by
  by_cases n : (L j).1 = 0
  · simp [n]
  exact factor_ne_half (by simpa using (v.1 j).1.2 rfl n) hz

end Pricing
