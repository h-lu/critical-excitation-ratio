module

public import Excitation.LocalError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
open scoped ComplexConjugate
namespace Excitation

variable {dim count : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate : ℝ}
  {point param : ℂ}

theorem realFactor_lower {scalar : ℝ} (hs : 0 ≤ scalar) (hp : 0 ≤ point.re) :
    scalar * ‖point‖ ≤ ‖1 + (scalar : ℂ) * point‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [realFactor_sq, mul_pow]
  linarith [mul_nonneg hs hp]

theorem realFactor_upper {scalar : ℝ} (hs : 0 ≤ scalar) (point : ℂ) :
    ‖1 + (scalar : ℂ) * point‖ ≤ 1 + scalar * ‖point‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_one, norm_mul, Complex.norm_of_nonneg hs]

theorem shift_increases (hs : 0 ≤ param.re) (he : 0 ≤ eps) (hp : 0 ≤ point.re) :
    ‖1 + param * point‖ ≤ ‖1 + (param + eps) * point‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have first : (param * point).re ≤ ((param + eps) * point).re := by
    rw [add_mul, Complex.add_re, Complex.re_ofReal_mul]
    exact le_add_of_nonneg_right (mul_nonneg he hp)
  have second : ‖param‖ ^ 2 ≤ ‖param + eps‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
    linarith [Complex.normSq_nonneg (eps : ℂ), mul_nonneg hs he]
  rw [norm_one_add_sq, norm_one_add_sq, norm_mul, norm_mul, mul_pow, mul_pow]
  gcongr

theorem changed_lower (soft : Soft param) (he : 0 ≤ eps) (hp : 0 ≤ point.re) :
    (1 - eps) * ‖1 + param * point‖ ≤ ‖1 + param * eps + (param + eps) * point‖ := by
  have loss := mul_le_mul_of_nonneg_right (soft.factor_le hp) he
  have old := shift_increases soft.nonneg he hp
  have le := norm_sub_norm_le (1 + (param + eps) * point) (-(param * (eps : ℂ)))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_of_nonneg he,
    add_right_comm (1 : ℂ)] at le
  linarith

theorem adjusted_ne (soft : ∀ idx, Soft (params idx)) (he : 0 ≤ eps) (hl : 0 ≤ extra)
    (hp : 0 ≤ point.re) (count : ℕ) : adjustedPacket params eps count extra point ≠ 0 := by
  rw [adjustedPacket, changed_split_moved params count he hp]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (realFactor_ne he hp))
      (subpacket_ne soft (displace_right he hp) _)) (subpacket_ne soft hp _))
    (pow_ne_zero _ (realFactor_ne hl hp))

theorem adjusted_lower (soft : ∀ idx, Soft (params idx)) (he : eps ∈ Icc (0 : ℝ) 1)
    (hp : 0 ≤ point.re) (loss : (bigSet params count).card * eps ≤ 1 / 2) (extra : ℝ) :
    ‖packet params point‖ * ‖1 + (extra : ℂ) * point‖ ^ count ≤
      2 * ‖adjustedPacket params eps count extra point‖ := by
  let large := bigSet params count
  have lower : 1 / 2 ≤ (1 - eps) ^ large.card := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [he.2] : -2 ≤ -eps) large.card)
    unfold large
    linarith
  have prod := Finset.prod_le_prod₀ (s := large)
    (fun idx _ => mul_nonneg (sub_nonneg.mpr he.2) (norm_nonneg (1 + params idx * point)))
    (fun idx _ => changed_lower (soft idx) he.1 hp)
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod, ← norm_prod] at prod
  rw [adjustedPacket, changed_split, packet_split params count, norm_mul, norm_mul, norm_mul,
    norm_pow, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have bound := (mul_le_mul_of_nonneg_right lower (norm_nonneg _)).trans prod
  unfold large at bound
  linarith

def cutoff (dim : ℕ) (point : ℂ) : ℝ := min ‖point‖ (dim : ℝ)

theorem cutoff_nonneg (dim : ℕ) (point : ℂ) : 0 ≤ cutoff dim point :=
  le_min (norm_nonneg _) (Nat.cast_nonneg _)

theorem Profile.envelope (good : Profile params rate) (hp : 0 ≤ point.re) :
    ‖1 + (rate : ℂ) * point‖ ^ dim ≤
      4 * (1 + cutoff dim point) ^ 2 * ‖packet params point‖ := by
  rcases min_choice ‖point‖ (dim : ℝ) with eq | eq
  · apply (good.weight point hp).trans
    rw [cutoff, eq]
    gcongr
    rw [add_comm (1 : ℝ), ← norm_one (α := ℂ)]
    exact norm_add_le _ _
  · apply (good.flat point hp).trans
    rw [cutoff, eq]
    gcongr
    linarith

def attenuation (newRate extra : ℝ) (point : ℂ) :=
  ‖1 + (newRate : ℂ) * point‖ / ‖1 + (extra : ℂ) * point‖

variable (change : Adjustment base params rate newRate eps count extra)
include change

theorem Adjustment.increase : 2 * newRate ≤ extra := by
  have high := change.spec.high
  have pos := high.pos
  refine (mul_le_mul_of_nonneg_left change.tiny (by norm_num : (0 : ℝ) ≤ 2)).trans
    (le_trans ?_ change.extraRange.1)
  field_simp
  linarith [high.big (expon := 404) (by decide)]

theorem Adjustment.attenuation_mem (hp : 0 ≤ point.re) :
    attenuation newRate extra point ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  rw [attenuation, div_le_iff₀ (norm_pos_iff.mpr (realFactor_ne change.thin.le hp)), one_mul]
  exact realFactor_mono change.positive.le (by linarith [change.increase, change.positive]) hp

theorem Adjustment.envelope (hp : 0 ≤ point.re) :
    ‖1 + (newRate : ℂ) * point‖ ^ (dim + count) ≤
      8 * (1 + cutoff dim point) ^ 2 * attenuation newRate extra point ^ count *
      ‖adjustedPacket params eps count extra point‖ := by
  have pos := change.spec.high.pos
  have fee := (change.spec.allowance change.profile).trans
    (show 1 / base ≤ 1 / 2 from one_div_le_one_div_of_le (by norm_num)
      (by have big := change.spec.high; unfold Huge at big; linarith))
  have lower := adjusted_lower change.profile.soft
    ⟨change.spec.damp.1.le, change.spec.damp.2⟩ hp fee extra
  have left := (pow_le_pow_left₀ (norm_nonneg _)
    (realFactor_mono change.positive.le change.le_rate hp) dim).trans (change.profile.envelope hp)
  have nz := norm_ne_zero_iff.mpr (realFactor_ne change.thin.le hp)
  have att := (change.attenuation_mem hp).1
  rw [pow_add]
  refine (mul_le_mul_of_nonneg_right left (pow_nonneg (norm_nonneg _) count)).trans ?_
  calc
    _ = (4 * (1 + cutoff dim point) ^ 2 * attenuation newRate extra point ^ count) *
      (‖packet params point‖ * ‖1 + (extra : ℂ) * point‖ ^ count) := by
        rw [mul_mul_mul_comm (4 * (1 + cutoff dim point) ^ 2), attenuation, div_pow,
          div_mul_cancel₀ _ (pow_ne_zero count nz)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left lower (by positivity)).trans_eq (by ring)

end Excitation
