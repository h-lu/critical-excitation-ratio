module

public import Excitation.Transition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Excitation

variable {dim : ℕ} {plant : Plant dim} {input : State dim} {gain : Row dim}
  {window ratio rate price : ℝ}

def Certificate (plant : Plant dim) (input : State dim) (gain : Row dim)
    (measure : Gauge (State dim)) (ratio rate price : ℝ) : Prop :=
  ∀ point, ∃ row, Supports measure.size point row ∧
    row (plant point) ≤ (price * ratio - rate) * measure.size point ∧
    row (system plant input gain 1 point) ≤ (price * ratio - rate - price) * measure.size point

theorem Certificate.interpolate {measure : Gauge (State dim)}
    (cert : Certificate plant input gain measure ratio rate price)
    {level : ℝ} (allowed : level ∈ Icc (0 : ℝ) 1) (point : State dim) :
    ∃ row, Supports measure.size point row ∧ row (system plant input gain level point) ≤
      (price * ratio - rate - price * level) * measure.size point := by
  obtain ⟨row, support, first, last⟩ := cert point
  refine ⟨row, support, ?_⟩
  simp only [system_apply, one_mul, map_sub, map_smul, smul_eq_mul] at last ⊢
  linarith [mul_le_mul_of_nonneg_left first (sub_nonneg.mpr allowed.2),
    mul_le_mul_of_nonneg_left last allowed.1]

theorem Certificate.attainable {measure : Gauge (State dim)}
    (cert : Certificate plant input gain measure ratio rate price)
    (hw : 0 < window) (hr : 0 ≤ ratio) (hp : 0 ≤ price) :
    Attainable plant input window ratio rate := by
  have hi := measure.inverse_pos
  have hu := measure.upper_pos
  let transient := price * ratio * window
  refine ⟨gain, measure.inverse * exp transient * measure.upper, by positivity,
    fun signal pe start stop hs ordered initial =>
    ⟨trajectory_exists _ _ _ pe.1 hs ordered _, fun path sol => ?_⟩⟩
  let cost (time : ℝ) := price * ratio - rate - price * signal time
  have hint := pe.1.integrable hs ordered
  have int_cost : IntervalIntegrable cost volume start stop :=
    intervalIntegrable_const.sub (hint.const_mul price)
  have paid := measure.bound ordered (sol.ac pe.1 hs ordered) (sol.ae_deriv pe.1 hs ordered)
    int_cost (fun time member => cert.interpolate (pe.1.2 time (hs.trans member.1)) _)
  rw [sol.2.1] at paid
  have integral_bound : (∫ time in start..stop, cost time) ≤ transient + -rate * (stop - start) := by
    unfold cost transient
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint.const_mul price),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (pe.mass hw hr hs ordered) hp]
  calc
    _ ≤ measure.inverse * measure.size (path stop) := measure.norm_le _
    _ ≤ measure.inverse * (exp (transient + -rate * (stop - start)) * (measure.upper * ‖initial‖)) :=
      mul_le_mul_of_nonneg_left (paid.trans (mul_le_mul (exp_le_exp.mpr integral_bound)
        (measure.le_norm _) (measure.nonneg _) (exp_pos _).le)) hi.le
    _ = _ := by rw [exp_add]; ring

theorem zero_pe (window : ℝ) : PE window 0 (fun _ => 0) := by
  exact ⟨⟨aemeasurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, fun _ _ => by simp⟩

theorem rate_of_zero_ratio (positive : 0 < dim)
    (achieved : Attainable plant input window 0 rate) : rate ≤ ‖plant‖ := by
  have : NeZero dim := ⟨positive.ne'⟩
  obtain ⟨state, nonzero⟩ := exists_ne (0 : State dim)
  obtain ⟨gain, prefactor, hm, bound⟩ := achieved
  by_contra! high
  let time := (prefactor + 1) / (rate - ‖plant‖)
  have pos : 0 < rate - ‖plant‖ := sub_pos.mpr high
  have ht : 0 ≤ time := by unfold time; positivity
  obtain ⟨⟨path, sol⟩, upper⟩ := bound _ (zero_pe window) 0 time le_rfl ht state
  have off : system plant input gain 0 = plant := by ext state : 1; simp [system_apply]
  have lower := sol.lower (zero_pe window).1 le_rfl ht (size := ‖plant‖)
    (fun _ _ => le_of_eq (congrArg norm off))
  have inequality := le_of_mul_le_mul_right (lower.trans (upper path sol)) (norm_pos_iff.mpr nonzero)
  rw [sub_zero, ← div_le_iff₀ (exp_pos _), ← exp_sub,
    show -‖plant‖ * time - -rate * time = prefactor + 1 by
      rw [show -‖plant‖ * time - -rate * time = (rate - ‖plant‖) * time by ring]
      exact mul_div_cancel₀ _ pos.ne'] at inequality
  linarith [add_one_le_exp (prefactor + 1)]

theorem not_fast_zero (positive : 0 < dim) (plant : Plant dim) (input : State dim) (window : ℝ) :
    ¬ ArbitrarilyFast plant input window 0 :=
  finite_ceiling_iff.mp ⟨‖plant‖, fun _ achieved => rate_of_zero_ratio positive achieved⟩

def Controllable.basis (positive : 0 < dim) (controlled : Controllable plant input) :
    Module.Basis (Fin dim) ℝ (State dim) := by
  have : NeZero dim := ⟨positive.ne'⟩
  exact basisOfLinearIndependentOfCardEqFinrank controlled (by rw [Fintype.card_fin,
    finrank_euclideanSpace_fin])

theorem Controllable.basis_apply (positive : 0 < dim) (controlled : Controllable plant input)
    (idx : Fin dim) : controlled.basis positive idx = (plant ^ idx.val) input := by
  have : NeZero dim := ⟨positive.ne'⟩
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (show LinearIndependent ℝ (fun idx : Fin dim => (plant ^ idx.val) input) from controlled)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])) idx

theorem scalar_fast {plant : Plant 1} {input : State 1} (controlled : Controllable plant input)
    (hw : 0 < window) (hr : 0 < ratio) : ArbitrarilyFast plant input window ratio := by
  intro rate
  let basis := controlled.basis Nat.one_pos
  let readout : Row 1 := LinearMap.toContinuousLinearMap (basis.coord 0)
  have scalar (state : State 1) : readout state • input = state := by
    have reconstruct := basis.sum_repr state
    have first : basis 0 = input := by simp [basis, controlled.basis_apply]
    rw [Fin.sum_univ_one, first] at reconstruct
    exact reconstruct
  let price := (‖plant‖ + |rate|) / ratio
  have hp : 0 ≤ price := by unfold price; positivity
  have budget : ‖plant‖ ≤ price * ratio - rate := by
    unfold price
    rw [div_mul_cancel₀ _ hr.ne']
    linarith [le_abs_self rate]
  apply Certificate.attainable (gain := price • readout) (measure := euclidean (State 1))
    (price := price) _ hw hr.le hp
  intro point
  obtain ⟨row, support, _⟩ := norm_support point
  have first : row (plant point) ≤ (price * ratio - rate) * ‖point‖ :=
    (support.2 _).trans (plant.le_of_opNorm_le budget _)
  refine ⟨row, support, first, ?_⟩
  simp only [system_apply, one_mul, smul_apply, smul_eq_mul, mul_smul,
    scalar, map_sub, map_smul, support.1, euclidean]
  linarith

theorem scalar_threshold {plant : Plant 1} {input : State 1} (controlled : Controllable plant input)
    (hw : 0 < window) :
    (∀ ratio ∈ Icc (0 : ℝ) 1, ArbitrarilyFast plant input window ratio ↔ 0 < ratio) ∧
      ∃ bound : ℝ, ∀ rate, Attainable plant input window 0 rate → rate ≤ bound := by
  refine ⟨fun ratio allowed => ⟨fun fast => ?_, scalar_fast controlled hw⟩,
    finite_ceiling_iff.mpr (not_fast_zero Nat.one_pos _ _ _)⟩
  exact allowed.1.lt_of_ne (fun eq => not_fast_zero Nat.one_pos plant input window (eq.symm ▸ fast))

end Excitation
