module

public import Excitation.Displace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count : ℕ} {params : Fin dim → ℂ} {point : ℂ}
  {eps extra rate newRate : ℝ}

def fraction (dim : ℕ) (rate : ℝ) (poly : ℂ → ℂ) (point : ℂ) : ℂ :=
  (1 - (rate : ℂ) * point) ^ dim / poly point

def normalized (dim : ℕ) (rate : ℝ) (poly : ℂ → ℂ) (point : ℂ) : ℂ :=
  fraction dim rate poly point / fraction dim rate poly 1

def packetChange (params : Fin dim → ℂ) (eps : ℝ) (count : ℕ) (point : ℂ) :=
  ∑ idx ∈ smallSet params count, logChange (params idx) point (displace eps point)

def correction (params : Fin dim → ℂ) (rate newRate eps : ℝ) (count : ℕ)
    (extra : ℝ) (point : ℂ) : ℂ :=
  ((dim + count : ℕ) : ℂ) * Complex.log (1 - (newRate : ℂ) * point) -
    (dim : ℂ) * Complex.log (1 - (rate : ℂ) * displace eps point) +
    packetChange params eps count point -
    ((bigSet params count).card : ℂ) * Complex.log (1 + (eps : ℂ) * point) -
    (count : ℂ) * Complex.log (1 + (extra : ℂ) * point)

theorem packetChange_exp (soft : ∀ idx, Soft (params idx)) (he : 0 ≤ eps)
    (hp : 0 ≤ point.re) (count : ℕ) :
    Complex.exp (packetChange params eps count point) =
      (∏ idx ∈ smallSet params count, (1 + params idx * displace eps point)) /
      ∏ idx ∈ smallSet params count, (1 + params idx * point) := by
  rw [packetChange, Complex.exp_sum, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun idx _ => logChange_exp ((soft idx).factor_ne hp)
    ((soft idx).factor_ne (displace_right he hp)))

theorem subpacket_ne (soft : ∀ idx, Soft (params idx)) (hp : 0 ≤ point.re)
    (terms : Finset (Fin dim)) : (∏ idx ∈ terms, (1 + params idx * point)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun idx _ => (soft idx).factor_ne hp)

theorem packet_ratio (soft : ∀ idx, Soft (params idx)) (he : 0 ≤ eps)
    (hp : 0 ≤ point.re) (count : ℕ) (extra : ℝ) :
    Complex.exp (packetChange params eps count point) /
      (1 + (eps : ℂ) * point) ^ (bigSet params count).card /
      (1 + (extra : ℂ) * point) ^ count / packet params (displace eps point) =
      1 / adjustedPacket params eps count extra point := by
  rw [packetChange_exp soft he hp, packet_split params count, adjustedPacket,
    changed_split_moved params count he hp]
  have nz := subpacket_ne soft (displace_right he hp) (smallSet params count)
  simp only [div_eq_mul_inv, mul_inv_rev]
  let small := ∏ idx ∈ smallSet params count, (1 + params idx * displace eps point)
  have cancel : small * small⁻¹ = 1 := mul_inv_cancel₀ nz
  calc
    _ = (small * small⁻¹) * (((1 + (extra : ℂ) * point) ^ count)⁻¹ *
        ((∏ idx ∈ smallSet params count, (1 + params idx * point))⁻¹ *
        ((∏ idx ∈ bigSet params count, (1 + params idx * displace eps point))⁻¹ *
        ((1 + (eps : ℂ) * point) ^ (bigSet params count).card)⁻¹))) := by unfold small; ring
    _ = _ := by rw [cancel]

theorem correction_exp (soft : ∀ idx, Soft (params idx)) (he : 0 ≤ eps) (hl : 0 ≤ extra)
    (hp : 0 ≤ point.re) (count : ℕ)
    (left : 1 - (newRate : ℂ) * point ≠ 0)
    (right : 1 - (rate : ℂ) * displace eps point ≠ 0) :
    fraction (dim + count) newRate (adjustedPacket params eps count extra) point =
      Complex.exp (correction params rate newRate eps count extra point) *
      fraction dim rate (packet params) (displace eps point) := by
  rw [correction, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_sub,
    Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Complex.exp_log left, Complex.exp_log right, Complex.exp_log (realFactor_ne he hp),
    Complex.exp_log (realFactor_ne hl hp)]
  let num := (1 - (newRate : ℂ) * point) ^ (dim + count)
  let den := (1 - (rate : ℂ) * displace eps point) ^ dim
  have cancel : den⁻¹ * den = 1 := inv_mul_cancel₀ (pow_ne_zero dim right)
  calc
    _ = num * (den⁻¹ * den) *
        (Complex.exp (packetChange params eps count point) /
        (1 + (eps : ℂ) * point) ^ (bigSet params count).card /
        (1 + (extra : ℂ) * point) ^ count / packet params (displace eps point)) := by
      rw [cancel, mul_one, packet_ratio soft he hp, ← mul_div_assoc, mul_one]; rfl
    _ = _ := by unfold fraction num den; simp only [div_eq_mul_inv]; ring

theorem one_minus_ne {term : ℂ} (bound : ‖term‖ ≤ 1 / 2) : 1 - term ≠ 0 := by
  intro eq
  rw [← sub_eq_zero.mp eq, norm_one] at bound
  norm_num at bound

theorem packetChange_le (paired : Paired params) (he : 0 ≤ eps) (hp : 0 ≤ point.re)
    (short : eps * (1 + ‖point‖) ≤ 1)
    (small : 4 * (1 + ‖point‖) ≤ (count : ℝ)) :
    ‖packetChange params eps count point -
      (residualMass params count : ℂ) * (displace eps point - point)‖ ≤
      6 * eps * (1 + ‖point‖) ^ 3 *
      ∑ idx ∈ smallSet params count, ‖params idx‖ ^ 2 := by
  rw [packetChange, residualMass_eq paired, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro idx member
  apply logChange_bound he (by linarith : ‖point‖ ≤ 1 + ‖point‖) (displace_near he hp) short
  have cut := (Finset.mem_filter.mp member).2
  linarith [mul_le_mul_of_nonneg_left small (norm_nonneg (params idx))]

structure MatchedRates (params : Fin dim → ℂ) (rate newRate eps : ℝ) (count : ℕ)
    (extra : ℝ) : Prop where
  first : ((dim + count : ℕ) : ℝ) * newRate = dim * rate -
    (bigSet params count).card * eps - count * extra
  second : (count : ℝ) * extra ^ 2 =
    2 * eps * (dim * rate + residualMass params count) - (bigSet params count).card * eps ^ 2

theorem MatchedRates.expand (matchRate : MatchedRates params rate newRate eps count extra)
    (point : ℂ) :
    let moved := displace eps point
    let large := (bigSet params count).card
    let rest := residualMass params count
    correction params rate newRate eps count extra point =
      (((dim + count : ℕ) : ℂ) * Complex.log (1 - (newRate : ℂ) * point) +
        ((dim + count : ℕ) : ℂ) * newRate * point) -
      ((dim : ℂ) * Complex.log (1 - (rate : ℂ) * moved) + (dim : ℂ) * rate * moved) +
      (packetChange params eps count point - (rest : ℂ) * (moved - point)) -
      ((large : ℂ) * Complex.log (1 + (eps : ℂ) * point) -
        (large : ℂ) * ((eps : ℂ) * point - ((eps : ℂ) * point) ^ 2 / 2)) -
      ((count : ℂ) * Complex.log (1 + (extra : ℂ) * point) -
        (count : ℂ) * ((extra : ℂ) * point - ((extra : ℂ) * point) ^ 2 / 2)) +
      (((dim : ℝ) * rate + rest : ℝ) : ℂ) * (moved - point + (eps : ℂ) * point ^ 2) := by
  have first := congrArg Complex.ofReal matchRate.first
  have second := congrArg Complex.ofReal matchRate.second
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat] at first second
  simp only [correction, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
  linear_combination -point * first + (point ^ 2 / 2) * second

theorem MatchedRates.bound (matchRate : MatchedRates params rate newRate eps count extra)
    (good : Profile params rate) (pos : 0 ≤ rate) (newPos : 0 ≤ newRate)
    (he : eps ∈ Set.Icc (0 : ℝ) 1) (hl : 0 ≤ extra) (hp : 0 ≤ point.re)
    (oldSmall : rate * (1 + ‖point‖) ≤ 1 / 2)
    (newSmall : newRate * (1 + ‖point‖) ≤ 1 / 2)
    (short : eps * (1 + ‖point‖) ≤ 1 / 2)
    (thin : extra * (1 + ‖point‖) ≤ 1 / 2)
    (small : 4 * (1 + ‖point‖) ≤ (count : ℝ)) :
    let width := 1 + ‖point‖
    ‖correction params rate newRate eps count extra point‖ ≤
      ((dim + count : ℕ) : ℝ) * newRate ^ 2 * width ^ 2 + dim * rate ^ 2 * width ^ 2 +
      6 * eps * width ^ 3 * (∑ idx ∈ smallSet params count, ‖params idx‖ ^ 2) +
      (bigSet params count).card * eps ^ 3 * width ^ 3 + count * extra ^ 3 * width ^ 3 +
      ((dim : ℝ) * rate + residualMass params count) * (eps + eps ^ 2 * width ^ 3) := by
  have here : ‖point‖ ≤ 1 + ‖point‖ := by linarith
  have nonneg : 0 ≤ (dim : ℝ) * rate + residualMass params count :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) pos) (residualMass_bounds good count).1
  rw [matchRate.expand]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (log_quadratic_scaled count hl here thin))
    refine (norm_sub_le _ _).trans (add_le_add ?_ (log_quadratic_scaled _ he.1 here short))
    refine (norm_add_le _ _).trans (add_le_add ?_
      (packetChange_le good.paired he.1 hp (by linarith) small))
    exact (norm_sub_le _ _).trans (add_le_add (log_linear_scaled _ newPos here newSmall)
      (log_linear_scaled _ pos (displace_size he hp) oldSmall))
  · rw [norm_mul, Complex.norm_of_nonneg nonneg]
    exact mul_le_mul_of_nonneg_left (displace_error he.1 hp) nonneg

end Excitation
