module

public import Excitation.Necessity
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace Excitation

variable {dim : ℕ} {plant : Plant dim} {input : State dim} {window ratio : ℝ}

theorem signal_iff_completed {signal : ℝ → ℝ} : Signal signal ↔
    NullMeasurable signal (volume.restrict (Ici 0)) ∧
      ∀ time ≥ 0, signal time ∈ Icc (0 : ℝ) 1 :=
  and_congr ⟨fun measurable => measurable.nullMeasurable,
    fun measurable => measurable.aemeasurable⟩ Iff.rfl

theorem pe_nonempty (hw : 0 < window) (hr : ratio ≤ 1) : PE window ratio (fun _ => 1) := by
  refine ⟨Control.active.valid, fun start _ => ?_⟩
  simpa using mul_le_of_le_one_left hw.le hr

theorem rate_nonempty (plant : Plant dim) (input : State dim) (hw : 0 < window) (hr : 0 ≤ ratio) :
    Attainable plant input window ratio (-‖plant‖) := by
  apply Certificate.attainable (gain := 0) (measure := euclidean _) (price := 0) _ hw hr le_rfl
  intro point
  obtain ⟨row, norming, _⟩ := norm_support point
  refine ⟨row, norming, ?_, ?_⟩ <;>
    simpa [system_apply, euclidean] using (norming.2 _).trans (plant.le_opNorm point)

def rateSup (plant : Plant dim) (input : State dim) (window ratio : ℝ) : EReal :=
  sSup ((fun rate : ℝ => (rate : EReal)) '' {rate | Attainable plant input window ratio rate})

theorem rateSup_eq_top_iff : rateSup plant input window ratio = ⊤ ↔
    ArbitrarilyFast plant input window ratio := by
  rw [rateSup, sSup_eq_top]
  constructor
  · intro unbounded rate
    obtain ⟨_, ⟨higher, achieved, rfl⟩, high⟩ := unbounded rate (EReal.coe_lt_top rate)
    exact Attainable.mono_rate achieved (EReal.coe_lt_coe_iff.mp high).le
  · intro fast lower lt
    obtain ⟨rate, above, _⟩ := EReal.lt_iff_exists_real_btwn.mp lt
    exact ⟨_, ⟨rate, fast rate, rfl⟩, above⟩

theorem rateSup_threshold (positive : 0 < dim) (controlled : Controllable plant input)
    (hw : 0 < window) (allowed : ratio ∈ Icc (0 : ℝ) 1) :
    rateSup plant input window ratio = ⊤ ↔ gamma dim < ratio :=
  rateSup_eq_top_iff.trans (threshold_iff positive controlled hw allowed)

theorem rateSup_at_threshold (positive : 0 < dim) (controlled : Controllable plant input)
    (hw : 0 < window) : ∃ value : ℝ, rateSup plant input window (gamma dim) = value := by
  have lower : (↑(-‖plant‖) : EReal) ≤ rateSup plant input window (gamma dim) :=
    le_sSup ⟨_, rate_nonempty plant input hw (gamma_nonneg dim), rfl⟩
  have finite : rateSup plant input window (gamma dim) ≠ ⊤ :=
    fun eq => lt_irrefl _ ((rateSup_threshold positive controlled hw
      ⟨gamma_nonneg dim, (gamma_lt_one dim).le⟩).mp eq)
  exact ⟨_, (EReal.coe_toReal finite ((EReal.bot_lt_coe _).trans_le lower).ne').symm⟩

end Excitation
