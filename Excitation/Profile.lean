module

public import Excitation.Cayley
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric
open scoped ComplexConjugate
namespace Excitation

variable {dim order : ℕ} {root ceiling factor : ℝ} {gain : Readout order}
  {measure : Gauge (Chain order)} {params : Fin dim → ℂ} {point : ℂ}

def Paired (params : Fin dim → ℂ) : Prop :=
  (List.ofFn params : Multiset ℂ).map conj = (List.ofFn params : Multiset ℂ)

def packet (params : Fin dim → ℂ) (point : ℂ) : ℂ := ∏ idx, (1 + params idx * point)

def amplitude (dim : ℕ) (root : ℝ) (params : Fin dim → ℂ) :=
  (((root : ℂ) + 1) / 2) ^ dim * packet params 1

structure Profile (params : Fin dim → ℂ) (rate : ℝ) : Prop where
  soft : ∀ idx, Soft (params idx)
  paired : Paired params
  trace : ∑ idx, (params idx).re ≤ 6
  weight : ∀ point : ℂ, 0 ≤ point.re →
    ‖1 + (rate : ℂ) * point‖ ^ dim ≤ 4 * ‖point + 1‖ ^ 2 * ‖packet params point‖
  flat : ∀ point : ℂ, 0 ≤ point.re →
    ‖1 + (rate : ℂ) * point‖ ^ dim ≤ 4 * (dim : ℝ) ^ 2 * ‖packet params point‖

theorem Paired.sum (paired : Paired params) (test : ℂ → ℂ) :
    ∑ idx, test (conj (params idx)) = ∑ idx, test (params idx) := by
  have eq := congrArg (fun terms : Multiset ℂ => (terms.map test).sum) paired
  simpa only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply] using eq

theorem Paired.prod (paired : Paired params) (test : ℂ → ℂ) :
    ∏ idx, test (conj (params idx)) = ∏ idx, test (params idx) := by
  have eq := congrArg (fun terms : Multiset ℂ => (terms.map test).prod) paired
  simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply] using eq

theorem Paired.transform (paired : Paired params) (change : ℂ → ℂ)
    (real : ∀ value, conj (change value) = change (conj value)) :
    Paired (fun idx => change (params idx)) := by
  unfold Paired at *
  have eq := congrArg (Multiset.map change) paired
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.coe_eq_coe] at eq ⊢
  rwa [show (conj : ℂ → ℂ) ∘ (fun idx => change (params idx)) =
      change ∘ ((conj : ℂ → ℂ) ∘ params) by funext idx; exact real _, show
      (fun idx => change (params idx)) = change ∘ params from rfl]

theorem gain_paired {poles : Fin (order + 1) → ℂ}
    (product : ∀ value, (characteristic (-gain)).eval value = ∏ idx, (value - poles idx)) :
    Paired poles := by
  let terms := (List.ofFn poles : Multiset ℂ)
  have equal : characteristic (-gain) = (terms.map (fun term => X - C term)).prod := by
    apply Polynomial.funext
    intro value
    rw [product, eval_multiset_prod]
    simp only [terms, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply, eval_sub, eval_X, eval_C]
  have listing : (characteristic (-gain)).roots = terms := by
    rw [equal, roots_multiset_prod_X_sub_C]
  have real : (characteristic (-gain)).map conj = characteristic (-gain) := by
    simp [characteristic, lowerPoly, Polynomial.map_sum]
  change terms.map conj = terms
  rw [← listing, ← (IsAlgClosed.splits _).roots_map, real]

theorem packet_ne (soft : ∀ idx, Soft (params idx)) (hp : 0 ≤ point.re) : packet params point ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun idx _ => (soft idx).factor_ne hp)

theorem packet_one (soft : ∀ idx, Soft (params idx)) : 1 ≤ ‖packet params 1‖ := by
  simp only [packet, mul_one, norm_prod]
  exact Finset.one_le_prod₀ (fun idx _ => norm_one_add_ge (soft idx).nonneg)

theorem amplitude_one (large : 1 < root) (soft : ∀ idx, Soft (params idx)) :
    1 ≤ ‖amplitude dim root params‖ := by
  rw [amplitude, norm_mul, norm_pow]
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) (packet_one soft)
  rw [norm_div, Complex.norm_ofNat]
  have le := Complex.re_le_norm ((root : ℂ) + 1)
  rw [Complex.add_re, Complex.ofReal_re, Complex.one_re] at le
  linarith

theorem factor_identity (pole : ℂ) (soft : Soft pole) (hp : 0 ≤ point.re) :
    1 - pole * toDisk point =
      (2 / (point + 1)) * (1 + folded pole * point) / (1 + folded pole * 1) := by
  have nonzero := one_plus_ne soft.nonneg
  have rhs := plus_one_ne hp
  have num : 1 + folded pole * 1 = 2 / (1 + pole) := by
    rw [folded, mul_one]
    field_simp
    ring
  rw [num, toDisk, folded]
  field_simp
  ring

theorem denom_disk (root : ℝ) (gain : Readout order) (poles : Fin (order + 1) → ℂ)
    (product : ∀ value, (characteristic (-gain)).eval value = ∏ idx, (value - poles idx))
    (soft : ∀ idx, Soft ((root : ℂ) + poles idx)) (hp : 0 ≤ point.re) :
    let params := fun idx => folded ((root : ℂ) + poles idx)
    denom root gain (toDisk point) =
      (2 / (point + 1)) ^ (order + 1) * packet params point / packet params 1 := by
  dsimp only
  rw [denom_product root gain poles product]
  simp only [fun idx => factor_identity _ (soft idx) hp, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, packet, div_pow]

theorem disk_identities (large : 1 < root) (gain : Readout order) (poles : Fin (order + 1) → ℂ)
    (product : ∀ value, (characteristic (-gain)).eval value = ∏ idx, (value - poles idx))
    (soft : ∀ idx, Soft ((root : ℂ) + poles idx)) (hp : 0 ≤ point.re) :
    let params := fun idx => folded ((root : ℂ) + poles idx)
    let scale := amplitude (order + 1) root params
    mirror root gain (toDisk point) = scale * (1 + (slope root : ℂ) * point) ^ (order + 1) /
      packet params point ∧
    transfer root gain (toDisk point) = scale * (1 - (slope root : ℂ) * point) ^ (order + 1) /
      packet params point := by
  let params := fun idx => folded ((root : ℂ) + poles idx)
  have valid : ∀ idx, Soft (params idx) := fun idx => (soft idx).fold
  have nonzero := plus_one_ne hp
  have rootNZ : (root : ℂ) + 1 ≠ 0 := plus_one_ne (by rw [Complex.ofReal_re]; linarith)
  have first : (root : ℂ) - toDisk point =
      ((root : ℂ) + 1) / 2 * (2 / (point + 1)) * (1 + (slope root : ℂ) * point) := by
    simp only [toDisk, slope, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    field_simp
    ring
  have second : 1 - (root : ℂ) * toDisk point =
      ((root : ℂ) + 1) / 2 * (2 / (point + 1)) * (1 - (slope root : ℂ) * point) := by
    simp only [toDisk, slope, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    field_simp
    ring
  have cancel (value : ℂ) :
      (((root : ℂ) + 1) / 2 * (2 / (point + 1)) * value) ^ (order + 1) /
        ((2 / (point + 1)) ^ (order + 1) * packet params point / packet params 1) =
      amplitude (order + 1) root params * value ^ (order + 1) / packet params point := by
    have nz := packet_ne valid hp
    have one := packet_ne valid (point := 1) (by simp)
    have two : (2 : ℂ) / (point + 1) ≠ 0 := div_ne_zero (by norm_num) nonzero
    rw [amplitude, mul_pow, mul_pow]
    field_simp
  dsimp only
  rw [mirror, transfer, first, second, denom_disk root gain poles product soft hp]
  exact ⟨cancel _, cancel _⟩

theorem disk_weighted {point : ℂ} (hp : 0 ≤ point.re) {value : ℝ}
    (le : ‖1 - toDisk point‖ ^ 2 * value ≤ 16) : value ≤ 4 * ‖point + 1‖ ^ 2 := by
  have nonzero := plus_one_ne hp
  have identity : 1 - toDisk point = 2 / (point + 1) := by
    unfold toDisk
    field_simp
    ring
  rw [identity, norm_div, Complex.norm_ofNat, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr nonzero) 2)] at le
  linarith

theorem Shrunk.profile (good : Shrunk root ceiling factor gain measure)
    (inside : factor ∈ Ioo (0 : ℝ) 1) (hc : ceiling ≤ 2) (large : 1 < root)
    (size : 1 ≤ (1 - factor) * ((order + 1 : ℕ) : ℝ) ^ 2) :
    ∃ params : Fin (order + 1) → ℂ, Profile params (slope root) ∧
      ∀ point : ℂ, 0 ≤ point.re →
        transfer root gain (toDisk point) = amplitude (order + 1) root params *
        (1 - (slope root : ℂ) * point) ^ (order + 1) / packet params point := by
  obtain ⟨poles, hit, product, total⟩ := gain_spectrum gain
  let params := fun idx => folded ((root : ℂ) + poles idx)
  have soft : ∀ idx, Soft ((root : ℂ) + poles idx) :=
    fun idx => soft_of_reflection (good.1.pole (hit idx))
  have valid : ∀ idx, Soft (params idx) := fun idx => (soft idx).fold
  have normBound (point : ℂ) (hp : 0 ≤ point.re) :
      ‖1 + (slope root : ℂ) * point‖ ^ (order + 1) ≤
      ‖mirror root gain (toDisk point)‖ * ‖packet params point‖ := by
    rw [(disk_identities large gain poles product soft hp).1, norm_div, norm_mul, norm_pow,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (packet_ne valid hp))]
    exact le_mul_of_one_le_left (by positivity) (amplitude_one large valid)
  refine ⟨params, ⟨valid, ?_, ?_, ?_, ?_⟩, fun point hp =>
    (disk_identities large gain poles product soft hp).2⟩
  · exact (gain_paired product).transform (fun pole => folded ((root : ℂ) + pole))
      (by intro pole; simp [folded])
  · refine (Finset.sum_le_sum (s := Finset.univ) (fun idx _ => (soft idx).fold_le)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Complex.re_sum,
      Finset.sum_add_distrib, total, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.neg_re, mul_one]
    have trace := good.1.1.trace_bounds.2
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (order + 1)) (sub_nonneg.mpr large.le)]
  · intro point hp
    exact (normBound point hp).trans (mul_le_mul_of_nonneg_right
      (disk_weighted hp (good.mirror_weight inside hc (toDisk_mem hp))) (norm_nonneg _))
  · intro point hp
    refine (normBound point hp).trans (mul_le_mul_of_nonneg_right
      ((good.mirror_flat inside hc (toDisk_mem hp)).trans ?_) (norm_nonneg _))
    have pos := sub_pos.mpr inside.2
    have sizeOne : (1 : ℝ) ≤ ((order + 1 : ℕ) : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos order)
    have upper := (div_le_iff₀ pos).mpr (show 3 ≤
        3 * ((order + 1 : ℕ) : ℝ) ^ 2 * (1 - factor) by linarith)
    linarith

@[simp] theorem transfer_zero (root : ℝ) (gain : Readout order) : transfer root gain 0 = 1 := by
  simp [transfer]

end Excitation
