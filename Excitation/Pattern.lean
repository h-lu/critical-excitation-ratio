module

public import Excitation.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Excitation

structure Control where
  drive : ℝ → ℝ
  measurable : Measurable drive
  range : ∀ time, drive time ∈ Icc (0 : ℝ) 1

namespace Control

variable {early late length window speed ratio : ℝ} {front suffix template : Control}

theorem valid (control : Control) : Signal control.drive :=
  ⟨control.measurable.aemeasurable, fun time _ => control.range time⟩

def fixed (level : ℝ) (allowed : level ∈ Icc (0 : ℝ) 1) : Control :=
  ⟨fun _ => level, measurable_const, fun _ => allowed⟩

def blank : Control := fixed 0 ⟨le_rfl, zero_le_one⟩
def active : Control := fixed 1 ⟨zero_le_one, le_rfl⟩

def join (early : ℝ) (front suffix : Control) : Control where
  drive time := if time ≤ early then front.drive time else suffix.drive (time - early)
  measurable := Measurable.ite measurableSet_Iic front.measurable
    (suffix.measurable.comp (measurable_id.sub_const early))
  range time := by split <;> exact Control.range _ _

def area (control : Control) (length : ℝ) := ∫ time in (0 : ℝ)..length, control.drive time

@[simp] theorem area_fixed (level : ℝ) (allowed : level ∈ Icc (0 : ℝ) 1) (length : ℝ) :
    (fixed level allowed).area length = level * length := by
  simp [area, fixed, mul_comm]

theorem join_left {start stop : ℝ} (ordered : start ≤ stop) (before : stop ≤ early) :
    (∫ time in start..stop, (join early front suffix).drive time) =
      ∫ time in start..stop, front.drive time := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ordered]
  exact fun _ member => ite_eq_left (member.2.trans before)

theorem join_right {start stop : ℝ} (ordered : start ≤ stop) (after : early ≤ start) :
    (∫ time in start..stop, (join early front suffix).drive time) =
      ∫ time in start - early..stop - early, suffix.drive time := by
  rw [← intervalIntegral.integral_comp_sub_right]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ordered]
  exact .of_forall fun _ member => ite_eq_right (not_le.mpr (after.trans_lt member.1))

theorem area_join (first : 0 ≤ early) (second : 0 ≤ late) :
    (join early front suffix).area (early + late) = front.area early + suffix.area late := by
  unfold area
  have ordered : early ≤ early + late := by linarith
  have good := (join early front suffix).valid
  rw [← intervalIntegral.integral_add_adjacent_intervals (good.integrable le_rfl first)
    (good.integrable first ordered), join_left first le_rfl, join_right ordered le_rfl,
    sub_self, add_sub_cancel_left]

def Covers (control template : Control) (length : ℝ) : Prop :=
  ∀ time ∈ Ioc (0 : ℝ) length, template.drive time ≤ control.drive time

theorem self_covers (control : Control) (length : ℝ) : control.Covers control length :=
  fun _ _ => le_rfl

theorem covers_blank (control : Control) (length : ℝ) : control.Covers blank length :=
  fun time _ => (control.range time).1

theorem Covers.join {left right : Control} (first : front.Covers left early)
    (second : suffix.Covers right late) :
    (Control.join early front suffix).Covers (Control.join early left right) (early + late) := by
  intro time member
  simp only [Control.join]
  split
  · exact first _ ⟨member.1, by assumption⟩
  · exact second _ ⟨by linarith, by linarith [member.2]⟩

theorem Covers.integral {start stop : ℝ} (covers : front.Covers template length)
    (hs : 0 ≤ start) (ordered : start ≤ stop) (before : stop ≤ length) :
    (∫ time in start..stop, template.drive time) ≤ ∫ time in start..stop, front.drive time :=
  intervalIntegral.integral_mono_on_of_le_Ioo ordered (template.valid.integrable hs ordered)
    (front.valid.integrable hs ordered) fun _ member =>
      covers _ ⟨hs.trans_lt member.1, member.2.le.trans before⟩

def Cycle (control template : Control) (length : ℝ) : Prop :=
  control.Covers template length ∧ ∀ start ≥ 0,
    template.area length ≤ ∫ time in start..start + length, control.drive time

theorem active_cycle (template : Control) (nonneg : 0 ≤ length) : active.Cycle template length := by
  refine ⟨fun time _ => (template.range time).2, fun start _ => ?_⟩
  simpa [active, fixed, area] using template.valid.mass_le le_rfl nonneg

theorem Cycle.prepend (tail : suffix.Cycle template length) (covers : front.Covers template length)
    (nonneg : 0 ≤ length) : (join length front suffix).Cycle template length := by
  refine ⟨fun time member => ?_, fun start hs => ?_⟩
  · simpa [join, member.2] using covers _ member
  by_cases earlier : start ≤ length
  · have ordered : length ≤ start + length := by linarith
    have good := (join length front suffix).valid
    rw [← intervalIntegral.integral_add_adjacent_intervals (good.integrable hs earlier)
      (good.integrable nonneg ordered), join_left earlier le_rfl, join_right ordered le_rfl,
      sub_self, add_sub_cancel_right, area,
      ← intervalIntegral.integral_add_adjacent_intervals (template.valid.integrable le_rfl hs)
        (template.valid.integrable hs earlier), add_comm]
    exact add_le_add (covers.integral hs earlier le_rfl) (tail.1.integral le_rfl hs earlier)
  · rw [join_right (by linarith) (by linarith), add_sub_cancel_right]
    simpa only [sub_add_cancel] using tail.2 (start - length) (by linarith)

theorem Cycle.pe (cycle : suffix.Cycle template (speed * window)) (positive : 0 < speed)
    (budget : ratio * (speed * window) ≤ template.area (speed * window)) :
    PE window ratio (fun time => suffix.drive (speed * time)) := by
  refine ⟨⟨(suffix.measurable.comp (measurable_const.mul measurable_id)).aemeasurable,
    fun _ _ => suffix.range _⟩, fun start hs => ?_⟩
  rw [intervalIntegral.integral_comp_mul_left _ positive.ne', smul_eq_mul,
    le_inv_mul_iff₀ positive, mul_add, mul_left_comm speed ratio]
  exact budget.trans (cycle.2 _ (mul_nonneg positive.le hs))

end Control
end Excitation
