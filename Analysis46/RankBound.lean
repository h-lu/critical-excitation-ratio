module

public import Analysis46.Padding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation
variable {m : ℕ} {k : Gain m} {s c x : ℝ} {L : List Block}

def cutoff (s : ℝ) := 2 * ceilingLog s / s / log 2

theorem Small.cut_pos (hs : Small s) : 0 < cutoff s :=
  div_pos (div_pos (mul_pos (by norm_num) hs.ceil_pos) hs.1) (log_pos (by norm_num))

theorem log_added (h : ∀ w ∈ L, 0 ≤ w.1.re) (hx : 0 ≤ x) :
    log ‖added L x‖ = ∑ j ∈ Finset.range L.length, log ‖factor (pad L j) x‖ := by
  rw [← pad_added,norm_prod,log_prod]
  exact fun j hj => (zero_lt_one.trans_le
    (factor_ge (h _ (pad_mem (Finset.mem_range.mp hj))) hx)).ne'

theorem prefix_fee (d : Desc L) (h : ∀ w ∈ L, 0 ≤ w.1.re) (hx : 0 < x) (j : ℕ)
    (pay : 1 ≤ ‖(pad L j).1‖*x) :
    ((j+1:ℕ):ℝ) * log 2 ≤ 2 * log ‖added L x‖ := by
  have hj : j < L.length := by
    by_contra! bad
    norm_num [pad_out bad,blank] at pay
  rw [log_added h hx.le,Finset.mul_sum]
  let f := fun i => 2 * log ‖factor (pad L i) x‖
  calc
    _ = ∑ _i ∈ Finset.range (j+1), log 2 := by simp
    _ ≤ ∑ i ∈ Finset.range (j+1), f i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact factor_fee (h _ (pad_mem (le.trans_lt hj))) hx.le
        (pay.trans (mul_le_mul_of_nonneg_right (d.sorted le) hx.le))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun i hi _ =>
      mul_nonneg (by norm_num) (log_nonneg
        (factor_ge (h _ (pad_mem (Finset.mem_range.mp hi))) hx.le))

theorem rank_bound (hs : Small s) (d : Desc L) (h : ∀ w ∈ L, Round s w.1)
    (ray : ∀ x : ℝ, 1 ≤ x → log ‖added L x‖ ≤ ceilingLog s * x) (j : ℕ) :
    ‖(pad L j).1‖ ≤ cutoff s * Pricing.d j := by
  have sp := hs.1
  have cp := hs.cut_pos
  have pos := d_pos j
  by_cases h0 : (pad L j).1 = 0
  · rw [h0,norm_zero]; positivity
  have hj : j < L.length := by
    by_contra! bad
    exact h0 (by rw [pad_out bad]; rfl)
  let z := (pad L j).1
  have zp : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have le : ‖z‖ ≤ 1/s := round_size sp (h _ (pad_mem hj))
  let y := (1/s) / ‖z‖
  have ge : 1 ≤ y := (one_le_div zp).mpr le
  have pay : 1 ≤ ‖(pad L j).1‖*y := by
    change 1 ≤ ‖z‖ * ((1/s) / ‖z‖)
    rw [mul_div_cancel₀ _ zp.ne',one_le_div sp]
    linarith [hs.2]
  have lower := prefix_fee d (fun w hw => round_nonneg sp.le (h w hw))
    (zero_lt_one.trans_le ge) j pay
  have up := lower.trans (mul_le_mul_of_nonneg_left (ray y ge) (by norm_num))
  have p2 : 0 < log 2 := log_pos (by norm_num)
  change ‖z‖ ≤ cutoff s * Pricing.d j
  unfold cutoff Pricing.d
  unfold y at up
  field_simp at up ⊢
  linarith

structure Selection (s c : ℝ) (k : Gain m) (L : List Block) : Prop where
  valid : ∀ w ∈ L, Exact w ∧ Round s w.1
  decay : ∀ j, ‖(pad L j).1‖ ≤ cutoff s * d j
  trace : (L.map mass).sum ≤ shiftBound s c - 1
  quotient : ∀ z, shifted k s z = advance m s z / added L z
  translate : ∀ z : ℂ, delta (B k) s * added L z = delta (B k) (s+z)
  reflect : ∀ z : ℂ, 0 < z.re →
    ‖1+z/(reach m s:ℂ)‖^(m+1) ≤ envelope s * ‖1+z‖^2 * ‖added L z‖

theorem Growth.select (h : Growth k c 0) (hs : Small s) (hc : c ≤ 2) :
    ∃ L, Selection s c k L := by
  obtain ⟨f⟩ := h.frame hs hc
  obtain ⟨p,sp⟩ := f.spectrum
  have pair : Paired (moved s p) := sp.paired.transform _ (warp_conj s)
  obtain ⟨L,desc,v,t,e⟩ := grouped pair (sp.round hs.1.le)
  refine ⟨L,v,rank_bound hs desc (fun _ hw => (v _ hw).2) ?_,?_,?_,?_,?_⟩
  · rw [e]; exact fun _ hx => f.ray h sp hx
  · rw [t]; exact f.sum_upper sp
  · rw [e]; exact f.shifted_eq sp
  · rw [e]; exact sp.shift hs.1.le
  · rw [e]; exact fun _ hz => f.moving h sp hz

end Pricing
