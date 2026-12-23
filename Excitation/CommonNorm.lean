module

public import Excitation.GeneratorTest

@[expose] public section
noncomputable section
open Real
namespace Excitation

variable {order : ℕ}

def ChainNorm (size : Chain order → ℝ) : Prop :=
  @NormedSpace.Core ℝ (Chain order) _ _ _ ⟨size⟩

theorem Gauge.chainNorm (measure : Gauge (Chain order)) : ChainNorm measure.size := by
  refine @NormedSpace.Core.mk ℝ (Chain order) _ _ _ ⟨measure.size⟩
    (@SeminormedSpace.Core.mk ℝ (Chain order) _ _ ⟨measure.size⟩ _
      measure.nonneg ?_ measure.subadditive) ?_
  · intro scalar point
    change measure.size (scalar • point) = ‖scalar‖ * measure.size point
    rw [Real.norm_eq_abs]
    rcases le_total 0 scalar with pos | neg
    · rw [abs_of_nonneg pos, measure.scale _ pos]
    · rw [abs_of_nonpos neg, ← measure.scale point (neg_nonneg.mpr neg), neg_smul,
        measure.symmetric]
  · intro point
    change measure.size point = 0 ↔ point = 0
    refine ⟨fun eq => Classical.byContradiction fun ne => (measure.positive ne).ne' eq, ?_⟩
    rintro rfl
    exact le_antisymm (by simpa using measure.le_norm 0) (measure.nonneg _)

theorem pull_core {Space : Type} [AddCommGroup Space] [Module ℝ Space] [Norm Space]
    (core : NormedSpace.Core ℝ Space) (change : Chain order ≃ₗ[ℝ] Space) :
    ∃ measure : Gauge (Chain order), measure.size = fun point => ‖change point‖ := by
  let : NormedAddCommGroup Space := NormedAddCommGroup.ofCore core
  let : NormedSpace ℝ Space := NormedSpace.ofCore core
  exact ⟨(euclidean Space).pull change.toContinuousLinearEquiv, rfl⟩

theorem chainNorm_iff {size : Chain order → ℝ} :
    ChainNorm size ↔ ∃ measure : Gauge (Chain order), measure.size = size := by
  constructor
  · intro core
    exact @pull_core order (Chain order) _ _ ⟨size⟩ core (.refl ℝ _)
  · rintro ⟨measure, rfl⟩
    exact measure.chainNorm

def CommonGrowth (off active : EndChain order) (first last : ℝ) : Prop :=
  ∃ size : Chain order → ℝ, ChainNorm size ∧
    ∀ time ≥ 0, ∀ point,
      size (evolve off time point) ≤ exp (first * time) * size point ∧
      size (evolve active time point) ≤ exp (last * time) * size point

theorem commonGrowth_iff {off active : EndChain order} {first last : ℝ} :
    CommonGrowth off active first last ↔
      ∃ measure, FlowCap measure off first ∧ FlowCap measure active last := by
  constructor
  · rintro ⟨size, core, bounds⟩
    obtain ⟨measure, rfl⟩ := chainNorm_iff.mp core
    exact ⟨measure, fun time ht point => (bounds time ht point).1,
      fun time ht point => (bounds time ht point).2⟩
  · rintro ⟨measure, left, right⟩
    exact ⟨measure.size, measure.chainNorm, fun time ht point =>
      ⟨left time ht point, right time ht point⟩⟩

theorem common_price (order : ℕ) :
    let normShift := 1 / ((order + 1 : ℕ) : ℝ)
    sInf {price | ∃ gain : Readout order, CommonGrowth (free order normShift)
        (fixed normShift gain) price 0} = (lossValue (order + 1))⁻¹ := by
  simp only [commonGrowth_iff]
  exact normalized_price order

theorem common_test {plant : Plant (order + 1)} {input : State (order + 1)} {window ratio : ℝ}
    (controlled : Controllable plant input) (hw : 0 < window)
    (allowed : ratio ∈ Set.Ico (0 : ℝ) 1) :
    rateSup plant input window ratio = ⊤ ↔
      ∃ (gain : Readout order) (margin : ℝ), 0 < margin ∧
        CommonGrowth (free order (-(ratio / (1 - ratio)))) (fixed 1 gain) (-margin) (-margin) := by
  rw [normalized_rate_test controlled hw allowed]
  simp only [commonGrowth_iff]
  constructor
  · rintro ⟨gain, measure, margin, pos, bounds⟩
    exact ⟨gain, margin, pos, measure, bounds⟩
  · rintro ⟨gain, margin, pos, measure, bounds⟩
    exact ⟨gain, measure, margin, pos, bounds⟩

end Excitation
