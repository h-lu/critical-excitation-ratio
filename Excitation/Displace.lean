module

public import Excitation.LogTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
open scoped ComplexConjugate
namespace Excitation

def dampBy (eps : ℝ) := (1 - eps) / (1 + eps)
def displace (eps : ℝ) (point : ℂ) := (point + eps) / (1 + (eps : ℂ) * point)

variable {point : ℂ} {eps : ℝ} {dim : ℕ} {params : Fin dim → ℂ}

theorem dampBy_mem (he : eps ∈ Ioc (0 : ℝ) 1) : dampBy eps ∈ Ico (0 : ℝ) 1 := by
  have pos := he.1
  refine ⟨div_nonneg (sub_nonneg.mpr he.2) (by positivity), ?_⟩
  rw [dampBy, div_lt_iff₀ (by positivity : 0 < 1 + eps)]
  linarith

theorem dampBy_gap (he : eps ∈ Ioc (0 : ℝ) 1) : eps ≤ 1 - dampBy eps ^ 2 := by
  have le := (dampBy_mem he)
  have one : eps ≤ 1 - dampBy eps := by
    have pos := he.1
    unfold dampBy
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 1 + eps)]
    nlinarith [he.2]
  nlinarith [le.1, le.2]

theorem displace_re (eps : ℝ) (point : ℂ) :
    (displace eps point).re = ((1 + eps ^ 2) * point.re + eps * (1 + ‖point‖ ^ 2)) /
      ‖1 + (eps : ℂ) * point‖ ^ 2 := by
  rw [displace, Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem displace_right (he : 0 ≤ eps) (hp : 0 ≤ point.re) : 0 ≤ (displace eps point).re := by
  rw [displace_re]
  positivity

theorem displace_back (he : 0 ≤ eps) (hp : 0 ≤ point.re) :
    toDisk (displace eps point) = (dampBy eps : ℂ) * toDisk point := by
  have base := realFactor_ne he hp
  have one := plus_one_ne hp
  have epsOne := one_plus_ne (point := eps) (by simpa using he)
  have den : displace eps point + 1 =
      ((point + 1) * (1 + (eps : ℂ))) / (1 + (eps : ℂ) * point) := by
    unfold displace
    rw [div_add' _ _ _ base]
    congr 1
    ring
  rw [toDisk, den, toDisk, displace, div_sub' base, div_div_div_cancel_right₀ base]
  simp only [dampBy, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add]
  field_simp
  ring

theorem displace_one (he : 0 ≤ eps) : displace eps 1 = 1 := by
  rw [displace, mul_one, div_self (one_plus_ne (point := eps) (by simpa using he))]

theorem displace_size (he : eps ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ point.re) :
    ‖displace eps point‖ ≤ 1 + ‖point‖ := by
  rw [displace, norm_div]
  refine (div_le_self (norm_nonneg _) (realFactor_ge he.1 hp)).trans
    ((norm_add_le _ _).trans ?_)
  rw [Complex.norm_of_nonneg he.1]
  linarith [he.2]

theorem displace_sub (he : 0 ≤ eps) (hp : 0 ≤ point.re) :
    displace eps point - point = (eps : ℂ) * (1 - point ^ 2) / (1 + (eps : ℂ) * point) := by
  have nz := realFactor_ne he hp
  unfold displace
  rw [div_sub' nz]
  congr 1
  ring

theorem displace_near (he : 0 ≤ eps) (hp : 0 ≤ point.re) :
    ‖displace eps point - point‖ ≤ eps * (1 + ‖point‖) ^ 2 := by
  rw [displace_sub he hp, norm_div]
  refine (div_le_self (norm_nonneg _) (realFactor_ge he hp)).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg he]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) he
  rw [norm_one, norm_pow]
  linarith [norm_nonneg point]

theorem displace_error (he : 0 ≤ eps) (hp : 0 ≤ point.re) :
    ‖displace eps point - point + (eps : ℂ) * point ^ 2‖ ≤
      eps + eps ^ 2 * (1 + ‖point‖) ^ 3 := by
  have nz := realFactor_ne he hp
  have ident : displace eps point - point + (eps : ℂ) * point ^ 2 =
      ((eps : ℂ) + (eps : ℂ) ^ 2 * point ^ 3) / (1 + (eps : ℂ) * point) := by
    rw [displace_sub he hp]
    field_simp
    ring
  rw [ident, norm_div]
  refine (div_le_self (norm_nonneg _) (realFactor_ge he hp)).trans
    ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg he]
  gcongr
  linarith

def residualMass (params : Fin dim → ℂ) (count : ℕ) :=
  ∑ idx ∈ smallSet params count, (params idx).re

theorem residualMass_bounds {rate : ℝ} (good : Profile params rate) (count : ℕ) :
    residualMass params count ∈ Icc (0 : ℝ) 6 :=
  ⟨Finset.sum_nonneg (fun idx _ => (good.soft idx).nonneg),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun idx _ _ =>
      (good.soft idx).nonneg).trans good.trace⟩

theorem residualMass_eq (paired : Paired params) (count : ℕ) :
    (residualMass params count : ℂ) = ∑ idx ∈ smallSet params count, params idx := by
  rw [residualMass, ← Complex.re_sum, ← Complex.conj_eq_iff_re]
  have eq := paired.sum (fun value => if ‖value‖ * (count : ℝ) < 1 then value else 0)
  simpa only [smallSet, Finset.sum_filter, map_sum, apply_ite conj, map_zero,
    Complex.norm_conj] using eq

def changedFactor (eps : ℝ) (count : ℕ) (param point : ℂ) : ℂ :=
  if 1 ≤ ‖param‖ * (count : ℝ) then
    1 + param * eps + (param + eps) * point
  else 1 + param * point

def adjustedPacket (params : Fin dim → ℂ) (eps : ℝ) (count : ℕ) (extra : ℝ) (point : ℂ) : ℂ :=
  (∏ idx, changedFactor eps count (params idx) point) * (1 + (extra : ℂ) * point) ^ count

theorem packet_split (params : Fin dim → ℂ) (count : ℕ) (point : ℂ) :
    packet params point =
      (∏ idx ∈ bigSet params count, (1 + params idx * point)) *
      ∏ idx ∈ smallSet params count, (1 + params idx * point) := by
  simpa only [bigSet, smallSet, not_le, packet] using
    (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun idx => 1 ≤ ‖params idx‖ * (count : ℝ)) (fun idx => 1 + params idx * point)).symm

theorem changed_split (params : Fin dim → ℂ) (count : ℕ) (eps : ℝ) (point : ℂ) :
    (∏ idx, changedFactor eps count (params idx) point) =
      (∏ idx ∈ bigSet params count, (1 + params idx * eps + (params idx + eps) * point)) *
      ∏ idx ∈ smallSet params count, (1 + params idx * point) := by
  unfold changedFactor
  rw [Finset.prod_ite]
  simp only [bigSet, smallSet, not_le]

theorem changed_split_moved (params : Fin dim → ℂ) (count : ℕ) (he : 0 ≤ eps)
    (hp : 0 ≤ point.re) :
    (∏ idx, changedFactor eps count (params idx) point) =
      ((1 + (eps : ℂ) * point) ^ (bigSet params count).card *
        ∏ idx ∈ bigSet params count, (1 + params idx * displace eps point)) *
      ∏ idx ∈ smallSet params count, (1 + params idx * point) := by
  rw [changed_split, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro idx _
  have nz := realFactor_ne he hp
  unfold displace
  field_simp
  ring

end Excitation
