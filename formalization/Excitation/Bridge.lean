module

public import Excitation.Reconstruct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Polynomial Set Metric
namespace Excitation

variable {dim order count target : ℕ} {params : Fin dim → ℂ}
  {base rate newRate eps extra root ceiling factor : ℝ}
  {gain : Readout order} {measure : Gauge (Chain order)}

theorem Adjustment.resize (change : Adjustment base params rate newRate eps count extra)
    (old : Tall base dim) (many : Tall base target) :
    ∃ (other : ℝ) (next : ℂ[X]), other ∈ Ioo (0 : ℝ) 1 ∧
      (dim : ℝ) * rate - 5 / base ^ 5 ≤ (target : ℝ) * other ∧
      Resized base (dim + count) target newRate other (adjustedPoly params eps count extra) next := by
  have large := old.mono (Nat.le_add_right dim count)
  have high := change.spec.high
  have positive : 0 < (target : ℝ) := by exact_mod_cast many.positive high
  obtain ⟨next, valid, error⟩ := resize_poly high large many change.positive change.newMass.2
    change.shield (fun _ hp => change.disc_bound hp)
  let other := ((dim + count : ℕ) : ℝ) * newRate / target
  have eq : (target : ℝ) * other = ((dim + count : ℕ) : ℝ) * newRate := mul_div_cancel₀ _ positive.ne'
  have pos : 0 < other := by
    have positive' : 0 < ((dim + count : ℕ) : ℝ) := by exact_mod_cast large.positive high
    exact div_pos (mul_pos positive' change.positive) positive
  have tiny := many.short high (eq.trans_le change.newMass.2)
  have small : other < 1 := by linarith [high.tiny (expon := 2000) (by decide)]
  have normal := change.new_normal
  rw [← adjusted_eval] at normal
  exact ⟨other, next, ⟨pos, small⟩, change.retained.trans_eq eq.symm, high, large, many,
    change.positive, pos, change.newMass.2, eq, change.shield, valid, error, normal⟩

theorem charge_ticket {shifted : ℝ} {feedback : Readout target} {damp : ℝ}
    (high : Huge base) (good : Accepts root ceiling gain measure) (hc : ceiling ∈ Icc (1 : ℝ) 2)
    (hd : damp ∈ Ico (0 : ℝ) 1) (safe : Safe shifted feedback 1) (visible : feedback (axis 0) ≠ 0)
    {error : ℂ → ℝ} (charge : Charge error (1 / base ^ 7 + 1 / base ^ 7))
    (fits : ∀ freq ∈ rim, 1 - freq ≠ 0 →
      ‖transfer shifted feedback freq - transfer root gain (damp * freq)‖ ≤ error (toHalf freq)) :
    Ticket target shifted (ceiling + 1 / base ^ 3) := by
  have pos := high.pos
  have small : 1 / base ^ 3 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_self zero_le_one (one_le_pow₀ high.one)⟩
  apply robust_ticket good hc ⟨hd.1, hd.2.le⟩ small visible
  intro delay
  have next : ContinuousOn (transfer shifted feedback) rim := by
    simpa only [Complex.ofReal_one, one_mul] using on_rim safe.response
  have old := good.safe hd
  refine (old.impulse_error safe delay).trans
    ((charge.mean (next.sub (on_rim old.response)).norm fits).trans ?_)
  rw [← two_mul]
  field_simp
  unfold Huge at high
  linarith

theorem Adjustment.ticket (change : Adjustment base params rate newRate eps count extra)
    (old : Tall base dim) (many : Tall base (target + 1))
    (good : Accepts root ceiling gain measure) (hc : ceiling ∈ Icc (1 : ℝ) 2)
    (read : ∀ point : ℂ, 0 ≤ point.re → transfer root gain (toDisk point) =
      normalized dim rate (packet params) point) :
    ∃ other : ℝ, other ∈ Ioo (0 : ℝ) 1 ∧
      (dim : ℝ) * rate - 5 / base ^ 5 ≤ ((target + 1 : ℕ) : ℝ) * other ∧
      Ticket target (rootAt other) (ceiling + 1 / base ^ 3) := by
  obtain ⟨other, next, range, retained, resized⟩ := change.resize old many
  obtain ⟨feedback, safe, visible, actual⟩ := resized.after.realize range
  have lower := change.charge good hc.2 read
  rw [← adjusted_eval] at lower
  have cost := resized.charge.add lower
  refine ⟨other, range, retained, charge_ticket change.spec.high good hc
    (dampBy_mem change.spec.damp) safe visible cost ?_⟩
  intro freq member nz
  have hp := (toHalf_rim member).ge
  have left := read _ (displace_right change.spec.damp.1.le hp)
  rw [displace_back change.spec.damp.1.le hp, toDisk_back nz] at left
  rw [actual freq nz, left]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem Shrunk.transplant (good : Shrunk root ceiling factor gain measure)
    (high : Huge base) (old : Tall base (order + 1)) (many : Tall base (target + 1))
    (countEq : (count : ℝ) = base ^ 90)
    (inside : factor ∈ Ioo (0 : ℝ) 1) (hc : ceiling ∈ Icc (1 : ℝ) 2) (large : 1 < root)
    (size : 1 ≤ (1 - factor) * ((order + 1 : ℕ) : ℝ) ^ 2)
    (mass : ((order + 1 : ℕ) : ℝ) * slope root ∈ Icc (1 / base) 1) :
    ∃ other : ℝ, other ∈ Ioo (0 : ℝ) 1 ∧
      ((order + 1 : ℕ) : ℝ) * slope root - 5 / base ^ 5 ≤ ((target + 1 : ℕ) : ℝ) * other ∧
      Ticket target (rootAt other) (ceiling + 1 / base ^ 3) := by
  obtain ⟨params, profile, read⟩ := good.normalized_profile inside hc.2 large size
  have spec : Precision base (order + 1) count (slope root) (1 / base ^ 100) :=
    ⟨high, (high.monotone (by decide : 500 ≤ 2000)).trans (old.long high), countEq, rfl, mass⟩
  obtain ⟨_, _, change⟩ := spec.adjust profile
  exact change.ticket old many good.1.1 hc read

end Excitation
