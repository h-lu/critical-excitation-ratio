module

public import Excitation.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim order : ℕ} {price base delta root ceiling factor : ℝ}
  {gain : Readout order} {measure : Gauge (Chain order)}

theorem unitPrice_le_one (positive : 0 < dim) : unitPrice dim ≤ 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ dim from positive) with one | two
  · rw [← one, unitPrice, lossValue, gamma_one]
    norm_num
  · exact (unitPrice_cap two).trans (by norm_num [priceCap])

def trialRoot (dim : ℕ) (delta : ℝ) : ℝ := 1 + 4 * delta / dim
def trialCeiling (price delta : ℝ) : ℝ := 1 + 4 * delta * (price + 100 * delta)
def tighten (dim : ℕ) : ℝ := 1 - 1 / (dim : ℝ) ^ 2

theorem trial_root_gt (positive : 0 < dim) (pos : 0 < delta) : 1 < trialRoot dim delta :=
  lt_add_of_pos_right _ (by positivity)

theorem trial_ceiling_mem (p : price ∈ Icc (0 : ℝ) 1) (hd : delta ∈ Ioc (0 : ℝ) (1 / 1000)) :
    trialCeiling price delta ∈ Icc (1 : ℝ) 2 := by
  have pos := hd.1
  have hp := p.1
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · unfold trialCeiling
    have low : 0 ≤ price + 100 * delta := by positivity
    have small : price + 100 * delta ≤ 2 := by linarith [p.2, hd.2]
    linarith [mul_le_mul hd.2 small low (by norm_num : (0 : ℝ) ≤ 1 / 1000)]

theorem trial_resolvent (p : price ∈ Icc (0 : ℝ) 1)
    (hd : delta ∈ Ioc (0 : ℝ) (1 / 1000)) :
    8 * delta * (price + delta) < 1 ∧
      (1 - 8 * delta * (price + delta))⁻¹ ≤ 2 * trialCeiling price delta - 1 := by
  have pos := hd.1
  have hp := p.1
  have first : price + delta ≤ 2 := by linarith [hd.2, p.2]
  have second : price + 100 * delta ≤ 2 := by linarith [hd.2, p.2]
  have low : 8 * delta * (price + delta) < 1 := by
    linarith [mul_le_mul hd.2 first (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
  refine ⟨low, ?_⟩
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr low), trialCeiling]
  have cost := mul_le_mul first second (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [sq_nonneg delta, mul_le_mul_of_nonneg_right cost (sq_nonneg delta)]

theorem trial_smooth (hd : delta ∈ Ioc (0 : ℝ) (1 / 1000)) (order : ℕ) :
    ∃ (gain : Readout order) (measure : Gauge (Chain order)),
      Smoothed (trialRoot (order + 1) delta) (trialCeiling (unitPrice (order + 1)) delta)
        gain measure := by
  have high := trial_root_gt (Nat.succ_pos order) hd.1
  have price : unitPrice (order + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨(unitPrice_pos (Nat.succ_pos _)).le, unitPrice_le_one (Nat.succ_pos _)⟩
  obtain ⟨small, bound⟩ := trial_resolvent price hd
  have eq : ((order + 1 : ℕ) : ℝ) * (2 * trialRoot (order + 1) delta - 1 - 1) = 8 * delta := by
    have pos : 0 < ((order + 1 : ℕ) : ℝ) := by positivity
    rw [trialRoot]
    field_simp
    ring
  apply Ticket.smooth
  have step := ticket_of_high (show 1 < 2 * trialRoot (order + 1) delta - 1 by linarith)
    (lt_add_of_pos_right (unitPrice (order + 1)) hd.1) (by rwa [eq])
  rw [eq] at step
  exact step.mono bound

theorem Shrunk.mono (good : Shrunk root ceiling factor gain measure)
    {larger : ℝ} (le : ceiling ≤ larger) : Shrunk root larger factor gain measure := by
  have cost (point : Chain order) : measure.size (free order root point) ≤ larger * measure.size point :=
    (good.1.1 point).1.trans (mul_le_mul_of_nonneg_right le (measure.nonneg _))
  exact ⟨⟨fun point => ⟨cost point, (good.1.1 point).2⟩, good.1.2⟩,
    fun point => ⟨cost point, (good.2 point).2⟩⟩

theorem Huge.stepSize (high : Huge base) : 1 / base ∈ Ioc (0 : ℝ) (1 / 1000) :=
  ⟨one_div_pos.mpr high.pos, one_div_le_one_div_of_le (by norm_num) (by unfold Huge at high; linarith)⟩

theorem tighten_mem (large : 1 < (dim : ℝ)) : tighten dim ∈ Ioo (0 : ℝ) 1 := by
  have pos := zero_lt_one.trans large
  rw [tighten]
  exact ⟨sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)]; nlinarith),
    sub_lt_self _ (by positivity)⟩

theorem tighten_eq (positive : 0 < (dim : ℝ)) :
    (1 - tighten dim) * (dim : ℝ) ^ 2 = 1 := by
  rw [tighten, sub_sub_cancel, div_mul_cancel₀ _ (by positivity)]

theorem trial_mass (hd : delta ∈ Ioc (0 : ℝ) (1 / 1000)) (large : 1 < (dim : ℝ))
    (big : 1 / (dim : ℝ) ≤ delta ^ 2) :
    let root := tighten dim * trialRoot dim delta
    1 < root ∧ (dim : ℝ) * slope root ∈ Icc delta 1 ∧
      4 * delta - 4 * delta ^ 2 ≤ 2 * ((dim : ℝ) * slope root) := by
  let prior := trialRoot dim delta
  let root := tighten dim * prior
  have pos := hd.1
  have small := hd.2
  have width := zero_lt_one.trans large
  have extra : 0 < 4 * delta / dim := by positivity
  have step : 4 * delta / dim ≤ delta ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith : 4 * delta ≤ 1) width.le).trans big
  have near : prior ≤ 1 + delta ^ 2 := by unfold prior trialRoot; linarith
  have tiny : delta ^ 2 ≤ delta / 1000 := by nlinarith
  have cap : prior ≤ 2 := by linarith
  have eq : (dim : ℝ) * (root - 1) = 4 * delta - prior / dim := by
    unfold root prior trialRoot tighten
    field_simp
    ring
  have le : prior / dim ≤ 2 * delta ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul cap big (by positivity) (by norm_num)
  have priorPos : 0 < prior := by unfold prior trialRoot; positivity
  have gt : 1 < root := by
    have lt : 0 < (dim : ℝ) * (root - 1) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right lt width.le)
  have factor := tighten_mem large
  have upper : root ≤ 1 + delta ^ 2 :=
    (mul_le_of_le_one_left priorPos.le factor.2.le).trans near
  let mass := (dim : ℝ) * slope root
  have id : mass * (root + 1) = (dim : ℝ) * (root - 1) := by
    unfold mass slope
    rw [mul_assoc, div_mul_cancel₀ _ (by linarith)]
  have nonneg : 0 ≤ mass := mul_nonneg width.le (slope_pos gt).le
  have hi : mass ≤ 1 := by
    have zero := div_nonneg priorPos.le width.le
    nlinarith
  have lo : 4 * delta - 4 * delta ^ 2 ≤ 2 * mass := by
    linarith [mul_le_mul hi (show root - 1 ≤ delta ^ 2 by linarith)
      (sub_nonneg.mpr gt.le) zero_le_one]
  exact ⟨gt, ⟨(show delta ≤ mass by linarith), hi⟩, lo⟩

end Excitation
