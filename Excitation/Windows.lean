module

public import Excitation.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Excitation

variable {dim : ℕ} {plant : Plant dim} {input : State dim} {signal : ℝ → ℝ}
  {start stop window ratio lower rate : ℝ}

theorem Signal.integrable (valid : Signal signal) (nonneg : 0 ≤ start) (ordered : start ≤ stop) :
    IntervalIntegrable signal volume start stop := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ordered]
  have inclusion : Ioc start stop ⊆ Ici (0 : ℝ) :=
    fun _ member => nonneg.trans member.1.le
  refine IntegrableOn.of_bound ((measure_mono Ioc_subset_Icc_self).trans_lt
    isCompact_Icc.measure_lt_top) (valid.1.mono_measure
      (Measure.restrict_mono_set _ inclusion)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with time member
  obtain ⟨positive, bounded⟩ := valid.2 time (inclusion member)
  exact (Real.norm_of_nonneg positive).trans_le bounded

theorem Signal.mass_nonneg (valid : Signal signal) (nonneg : 0 ≤ start)
    (ordered : start ≤ stop) : 0 ≤ ∫ time in start..stop, signal time :=
  intervalIntegral.integral_nonneg ordered fun time member =>
    (valid.2 time (nonneg.trans member.1)).1

theorem Signal.mass_le (valid : Signal signal) (nonneg : 0 ≤ start)
    (ordered : start ≤ stop) : (∫ time in start..stop, signal time) ≤ stop - start := by
  have bound := intervalIntegral.integral_mono_on ordered (valid.integrable nonneg ordered)
    (intervalIntegrable_const (c := (1 : ℝ))) fun time member =>
      (valid.2 time (nonneg.trans member.1)).2
  simpa using bound

theorem PE.weaken (valid : PE window ratio signal) (hw : 0 ≤ window) (hle : lower ≤ ratio) :
    PE window lower signal :=
  ⟨valid.1, fun time ht => (mul_le_mul_of_nonneg_right hle hw).trans (valid.2 time ht)⟩

theorem PE.blocks (valid : PE window ratio signal) (hw : 0 < window)
    (hs : 0 ≤ start) (count : ℕ) :
    ratio * (count * window) ≤ ∫ time in start..start + count * window, signal time := by
  induction count with
  | zero => simp
  | succ count ih =>
    have step : start ≤ start + count * window := le_add_of_nonneg_right (by positivity)
    have positive := hs.trans step
    rw [Nat.cast_succ, add_mul, one_mul, mul_add, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (valid.1.integrable hs step)
        (valid.1.integrable positive (le_add_of_nonneg_right hw.le))]
    exact add_le_add ih (valid.2 _ positive)

theorem PE.mass (valid : PE window ratio signal) (hw : 0 < window) (hr : 0 ≤ ratio)
    (hs : 0 ≤ start) (ordered : start ≤ stop) :
    ratio * (stop - start - window) ≤ ∫ time in start..stop, signal time := by
  let count := ⌊(stop - start) / window⌋₊
  have fits : (count : ℝ) * window ≤ stop - start :=
    (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ordered) hw.le))
  have remainder : stop - start < ((count : ℝ) + 1) * window :=
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have step : start ≤ start + count * window := le_add_of_nonneg_right (by positivity)
  have last : start + count * window ≤ stop := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (valid.1.integrable hs step)
    (valid.1.integrable (hs.trans step) last)]
  exact (mul_le_mul_of_nonneg_left (by linarith : stop - start - window ≤ count * window) hr).trans
    ((valid.blocks hw hs count).trans (le_add_of_nonneg_right
      (valid.1.mass_nonneg (hs.trans step) last)))

theorem Attainable.mono_rate (achieved : Attainable plant input window ratio rate)
    (hle : lower ≤ rate) : Attainable plant input window ratio lower := by
  obtain ⟨gain, prefactor, hm, all⟩ := achieved
  refine ⟨gain, prefactor, hm, fun signal pe start stop hs ordered initial => ?_⟩
  obtain ⟨exists_path, bound⟩ := all signal pe start stop hs ordered initial
  refine ⟨exists_path, fun path hp => (bound path hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hle) (sub_nonneg.mpr ordered))) hm) (norm_nonneg _)

theorem Attainable.mono_ratio (achieved : Attainable plant input window lower rate)
    (hw : 0 ≤ window) (hle : lower ≤ ratio) : Attainable plant input window ratio rate := by
  obtain ⟨gain, prefactor, hm, all⟩ := achieved
  exact ⟨gain, prefactor, hm, fun signal pe => all signal (pe.weaken hw hle)⟩

theorem ArbitrarilyFast.mono_ratio (fast : ArbitrarilyFast plant input window lower)
    (hw : 0 ≤ window) (hle : lower ≤ ratio) : ArbitrarilyFast plant input window ratio :=
  fun rate => (fast rate).mono_ratio hw hle

theorem fast_iff_unbounded : ArbitrarilyFast plant input window ratio ↔
    ¬ BddAbove {rate : ℝ | Attainable plant input window ratio rate} := by
  rw [not_bddAbove_iff]
  constructor
  · exact fun fast rate => ⟨rate + 1, fast _, by linarith⟩
  · intro unbounded rate
    obtain ⟨higher, achieved, larger⟩ := unbounded rate
    exact Attainable.mono_rate achieved larger.le

theorem finite_ceiling_iff : (∃ bound : ℝ, ∀ rate, Attainable plant input window ratio rate →
    rate ≤ bound) ↔ ¬ ArbitrarilyFast plant input window ratio := by
  rw [fast_iff_unbounded, not_not]
  rfl

end Excitation
