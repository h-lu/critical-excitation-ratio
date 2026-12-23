module

public import Excitation.CircleCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

variable {dim count order : ℕ} {params : Fin dim → ℂ} {base rate eps extra newRate : ℝ}
  {point : ℂ} {root ceiling : ℝ} {gain : Readout order} {measure : Gauge (Chain order)}

theorem window_cost (high : Huge base) :
    Charge (fun point => 1 / base ^ 60 * (1 + min (base ^ 51) ‖point‖) ^ 2)
      (36 / base ^ 60 * base ^ 51) := by
  have pos := high.pos
  have large := one_le_pow₀ (n := 51) high.one
  apply Charge.square (window_cont large) (by positivity) (window_energy large)
  intro freq member nz
  have low : 0 ≤ min (base ^ 51) ‖toHalf freq‖ := le_min (by positivity) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (window_lower large member nz) 2) (by positivity : 0 ≤ 1 / base ^ 60)).trans_eq ?_
  ring

theorem local_cost {value : ℝ} (high : Huge base) (pos : 0 ≤ value)
    (near : ‖point‖ ≤ base ^ 51) :
    6 * ((1 + ‖point‖) / base ^ 86) * value ≤
      1 / base ^ 60 * (1 + min (base ^ 51) ‖point‖) ^ 2 + 1 / base ^ 108 * value ^ 2 := by
  have positive := high.pos
  have low : (0 : ℝ) ≤ 1 + ‖point‖ := by positivity
  rw [min_eq_right near]
  calc
    _ ≤ 2 * ((1 + ‖point‖) / base ^ 30) * (value / base ^ 54) := by
      rw [show 6 * ((1 + ‖point‖) / base ^ 86) * value =
        (6 / base ^ 86) * ((1 + ‖point‖) * value) by ring,
        show 2 * ((1 + ‖point‖) / base ^ 30) * (value / base ^ 54) =
        (2 / base ^ 84) * ((1 + ‖point‖) * value) by field_simp]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith [high.big (expon := 2) (by decide)]
    _ ≤ ((1 + ‖point‖) / base ^ 30) ^ 2 + (value / base ^ 54) ^ 2 := by
      linarith [sq_nonneg ((1 + ‖point‖) / base ^ 30 - value / base ^ 54)]
    _ = _ := by ring

theorem Accepts.damped_cost (good : Accepts root ceiling gain measure)
    (hc : ceiling ≤ 2) (spec : Precision base dim count rate eps)
    (read : ∀ point : ℂ, 0 ≤ point.re → transfer root gain (toDisk point) =
      normalized dim rate (packet params) point) :
    Charge (fun point => 1 / base ^ 108 *
      ‖normalized dim rate (packet params) (displace eps point)‖ ^ 2)
      (1 / base ^ 108 * (10 * base ^ 100)) := by
  have pos := spec.high.pos
  have damp := dampBy_mem spec.damp
  have cost := good.energy hc damp
  have enough : 10 / (1 - dampBy eps ^ 2) ≤ 10 * base ^ 100 := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10) spec.damp.1
      (dampBy_gap spec.damp)).trans ?_
    rw [spec.damping]
    field_simp
    norm_num
  apply Charge.square (on_rim (good.safe damp).response) (by positivity) (cost.trans enough)
  intro freq member nz
  have hp := (toHalf_rim member).ge
  rw [← read _ (displace_right spec.damp.1.le hp), displace_back spec.damp.1.le hp,
    toDisk_back nz]

theorem Adjustment.charge (change : Adjustment base params rate newRate eps count extra)
    (good : Accepts root ceiling gain measure) (hc : ceiling ≤ 2)
    (read : ∀ point : ℂ, 0 ≤ point.re → transfer root gain (toDisk point) =
      normalized dim rate (packet params) point) :
    Charge (fun point => ‖normalized (dim + count) newRate
        (adjustedPacket params eps count extra) point -
        normalized dim rate (packet params) (displace eps point)‖)
      (1 / base ^ 7) := by
  have high := change.spec.high
  have pos := high.pos
  have basic := ((window_cost high).add (good.damped_cost hc change.spec read)).add
    (Charge.const (1 / base ^ 200))
  apply basic.weaken
  · intro point hp
    rcases le_total ‖point‖ (base ^ 51) with near | far
    · refine (change.local_close hp.ge near).trans ?_
      exact (local_cost high (norm_nonneg _) near).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (change.far_close hp.ge far).trans (le_add_of_nonneg_left (by positivity))
  · have one : 36 / base ^ 60 * base ^ 51 ≤ 1 / base ^ 8 := by
      field_simp
      unfold Huge at high
      linarith
    have two : 1 / base ^ 108 * (10 * base ^ 100) = 10 / base ^ 8 := by field_simp
    rw [two]
    refine (add_le_add (add_le_add_left one _) (high.recip (by decide : 8 ≤ 200))).trans ?_
    rw [show 1 / base ^ 8 + 10 / base ^ 8 + 1 / base ^ 8 = 12 / base ^ 8 by ring]
    field_simp
    unfold Huge at high
    linarith

theorem outer_cost (high : Huge base) :
    Charge (fun point => 1 / base ^ 350 * (1 + min (base ^ 300) ‖point‖) ^ 2)
      (36 / base ^ 350 * base ^ 300) := by
  have pos := high.pos
  have large := one_le_pow₀ (n := 300) high.one
  apply Charge.square (window_cont large) (by positivity) (window_energy large)
  intro freq member nz
  have low : 0 ≤ min (base ^ 300) ‖toHalf freq‖ := le_min (by positivity) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (window_lower large member nz) 2) (by positivity : 0 ≤ 1 / base ^ 350)).trans_eq ?_
  ring

theorem patch_charge {error : ℂ → ℝ} (high : Huge base)
    (near : ∀ point : ℂ, point.re = 0 → ‖point‖ ≤ base ^ 300 → error point ≤ 1 / base ^ 8)
    (far : ∀ point : ℂ, point.re = 0 → error point ≤ base ^ 200) :
    Charge error (1 / base ^ 7) := by
  have pos := high.pos
  apply ((outer_cost high).add (Charge.const (1 / base ^ 8))).weaken
  · intro point hp
    rcases le_total ‖point‖ (base ^ 300) with close | outside
    · exact (near point hp close).trans (le_add_of_nonneg_left (by positivity))
    · refine (far point hp).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
      rw [min_eq_left outside]
      apply le_trans (b := 1 / base ^ 350 * (base ^ 300) ^ 2)
      · field_simp
        exact one_le_pow₀ high.one
      · gcongr
        linarith
  · have first : 36 / base ^ 350 * base ^ 300 ≤ 1 / base ^ 8 := by
      field_simp
      linarith [high.big (expon := 42) (by decide)]
    refine (add_le_add_left first _).trans ?_
    rw [← two_mul]
    field_simp
    unfold Huge at high
    linarith

end Excitation
