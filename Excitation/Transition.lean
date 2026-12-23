module

public import Excitation.Growth
import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Excitation

variable {dim : ℕ} {plant : Plant dim} {input initial : State dim} {gain : Row dim}
  {signal : ℝ → ℝ} {start stop : ℝ} {path : ℝ → State dim}

theorem trajectory_iff_ode (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    Trajectory plant input gain signal start stop initial path ↔
      AbsolutelyContinuousOnInterval path start stop ∧ path start = initial ∧
        ∀ᵐ time ∂volume.restrict (Icc start stop),
          HasDerivAt path (plant (path time) - (signal time * gain (path time)) • input) time := by
  simp only [ae_restrict_iff' measurableSet_Icc, ← system_apply]
  refine ⟨fun sol => ⟨sol.ac valid hs ordered, sol.2.1, sol.ae_deriv valid hs ordered⟩, ?_⟩
  rintro ⟨ac, begins, motion⟩
  have cont := ac.continuousOn
  rw [uIcc_of_le ordered] at cont
  refine ⟨cont, begins, ?_⟩
  intro left right hl hm hr
  let velocity (time : ℝ) := system plant input gain (signal time) (path time)
  have sub : uIcc left right ⊆ Icc start stop := by
    rw [uIcc_of_le hm]
    exact Icc_subset_Icc hl hr
  have hint : IntervalIntegrable velocity volume left right :=
    valid.integrable_velocity (hs.trans hl) hm (cont.mono (Icc_subset_Icc hl hr)) plant input gain
  have restricted := ac.mono (sub.trans Icc_subset_uIcc)
  have identity (row : Row dim) :
      row (path right - path left) = row (∫ time in left..right, velocity time) := by
    rw [map_sub, ← row.intervalIntegral_comp_comm hint]
    refine (row.lipschitzWith.comp_absolutelyContinuousOnInterval restricted).integral_deriv_eq_sub.symm.trans ?_
    apply intervalIntegral.integral_congr_ae
    filter_upwards [motion] with time htime
    intro member
    exact (row.hasFDerivAt.comp_hasDerivAt time (htime (sub (uIoc_subset_uIcc member)))).deriv
  obtain ⟨row, support, _⟩ := norm_support
    (path right - path left - ∫ time in left..right, velocity time)
  simp only [← system_apply]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact support.1.symm.trans ((map_sub row _ _).trans (sub_eq_zero.mpr (identity row)))

theorem Trajectory.add {second : State dim} {other : ℝ → State dim}
    (first_sol : Trajectory plant input gain signal start stop initial path)
    (second_sol : Trajectory plant input gain signal start stop second other)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    Trajectory plant input gain signal start stop (initial + second) (path + other) := by
  rw [trajectory_iff_ode valid hs ordered, ae_restrict_iff' measurableSet_Icc]
  refine ⟨(first_sol.ac valid hs ordered).add (second_sol.ac valid hs ordered),
    congrArg₂ (· + ·) first_sol.2.1 second_sol.2.1, ?_⟩
  filter_upwards [first_sol.ae_deriv valid hs ordered, second_sol.ae_deriv valid hs ordered]
    with time hfirst hsecond
  intro member
  rw [← system_apply, Pi.add_apply, map_add]
  exact (hfirst member).add (hsecond member)

theorem Trajectory.scale (sol : Trajectory plant input gain signal start stop initial path)
    (scalar : ℝ) : Trajectory plant input gain signal start stop (scalar • initial) (scalar • path) := by
  refine ⟨continuousOn_const.smul sol.1, congrArg (scalar • ·) sol.2.1, ?_⟩
  intro left right hl hm hr
  simp only [← system_apply]
  simp only [Pi.smul_apply, ← smul_sub, map_smul, sol.increment hl hm hr,
    intervalIntegral.integral_smul]

def transition (plant : Plant dim) (input : State dim) (gain : Row dim)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) : Plant dim :=
  let existsPath := trajectory_exists plant input gain valid hs ordered
  let curve (state : State dim) := (existsPath state).choose
  let solution (state : State dim) : Trajectory plant input gain signal start stop state
      (curve state) := (existsPath state).choose_spec
  LinearMap.toContinuousLinearMap {
    toFun := fun state => curve state stop
    map_add' := fun first second => trajectory_unique valid hs ordered (solution _)
      ((solution first).add (solution second) valid hs ordered) (right_mem_Icc.mpr ordered)
    map_smul' := fun scalar state => trajectory_unique valid hs ordered (solution _)
      ((solution state).scale scalar) (right_mem_Icc.mpr ordered) }

theorem Trajectory.endpoint (sol : Trajectory plant input gain signal start stop initial path)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop) :
    path stop = transition plant input gain valid hs ordered initial :=
  trajectory_unique valid hs ordered sol
    (trajectory_exists plant input gain valid hs ordered initial).choose_spec (right_mem_Icc.mpr ordered)

theorem transition_comp {cut : ℝ} (plant : Plant dim) (input : State dim) (gain : Row dim)
    (valid : Signal signal) (hs : 0 ≤ start) (first : start ≤ cut) (last : cut ≤ stop) :
    transition plant input gain valid hs (first.trans last) =
      (transition plant input gain valid (hs.trans first) last).comp
        (transition plant input gain valid hs first) := by
  ext state : 1
  obtain ⟨path, sol⟩ := trajectory_exists plant input gain valid hs (first.trans last) state
  rw [← sol.endpoint valid hs (first.trans last), ContinuousLinearMap.comp_apply,
    (sol.restrict first le_rfl).endpoint valid (hs.trans first) last]
  have early := (sol.restrict le_rfl last).endpoint valid hs first
  rw [sol.2.1] at early
  rw [early]

theorem attainable_iff_operator {window ratio rate : ℝ} :
    Attainable plant input window ratio rate ↔
      ∃ (gain : Row dim) (prefactor : ℝ), 0 ≤ prefactor ∧
        ∀ signal (pe : PE window ratio signal) start stop (hs : 0 ≤ start) (ordered : start ≤ stop),
          ‖transition plant input gain pe.1 hs ordered‖ ≤
            prefactor * Real.exp (-rate * (stop - start)) := by
  constructor
  · rintro ⟨gain, prefactor, hm, all⟩
    refine ⟨gain, prefactor, hm, fun signal pe start stop hs ordered =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
    intro state
    obtain ⟨⟨path, sol⟩, bound⟩ := all signal pe start stop hs ordered state
    rw [← sol.endpoint pe.1 hs ordered]
    exact bound path sol
  · rintro ⟨gain, prefactor, hm, all⟩
    refine ⟨gain, prefactor, hm, fun signal pe start stop hs ordered state =>
      ⟨trajectory_exists _ _ _ pe.1 hs ordered _, fun path sol => ?_⟩⟩
    rw [sol.endpoint pe.1 hs ordered]
    exact ContinuousLinearMap.le_of_opNorm_le _ (all signal pe start stop hs ordered) _

end Excitation
