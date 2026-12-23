module

public import Excitation.CommonNorm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The unrestricted auxiliary problem in Section 2, using the same signal class
as the plant. Finite words enter only in the implication to a common norm.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Excitation

variable {order : ℕ} {off active mat : EndChain order} {signal : ℝ → ℝ}
    {start stop level first last duration : ℝ} {path other : ℝ → Chain order}
    {control : Control}

/-- An absolutely continuous trajectory for the interpolated generators
(1 − α) D₀ + α D₁, without any excitation restriction. -/
def Switched (off active : EndChain order) (signal : ℝ → ℝ) (start stop : ℝ)
    (path : ℝ → Chain order) : Prop :=
  AbsolutelyContinuousOnInterval path start stop ∧
    ∀ᵐ time : ℝ, time ∈ Icc start stop →
      HasDerivAt path (mix off active (signal time) (path time)) time

theorem mix_bound (off active : EndChain order) (allowed : level ∈ Icc (0 : ℝ) 1) :
    ‖mix off active level‖ ≤ ‖off‖ + ‖off - active‖ := by
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg allowed.1]
  exact mul_le_of_le_one_left (norm_nonneg _) allowed.2

theorem switched_exists (off active : EndChain order) (valid : Signal signal)
    (hs : 0 ≤ start) (ordered : start ≤ stop) (initial : Chain order) :
    ∃ path, Switched off active signal start stop path ∧ path start = initial := by
  let generator (time : ℝ) := mix off active (signal time)
  have bounded (time : ℝ) (inside : time ∈ Icc start stop) :
      ‖generator time‖ ≤ ‖off‖ + ‖off - active‖ :=
    mix_bound _ _ (valid.2 _ (hs.trans inside.1))
  have integrates (curve : ℝ → Chain order) (cont : ContinuousOn curve (Icc start stop)) :
      IntervalIntegrable (fun time => generator time (curve time)) volume start stop := by
    rw [← uIcc_of_le ordered] at cont
    exact (off.continuous.comp_continuousOn cont).intervalIntegrable.sub
      ((valid.integrable hs ordered).smul_continuousOn ((off - active).continuous.comp_continuousOn cont))
  have nonneg := add_nonneg (norm_nonneg off) (norm_nonneg (off - active))
  obtain ⟨path, cont, init, inc⟩ :=
    linear_integral_exists generator ordered initial nonneg bounded integrates
  exact ⟨path, linear_motion generator ordered nonneg bounded cont (integrates path cont)
    (fun {_ _} => inc _ _), init⟩

theorem Switched.restrict (sol : Switched off active signal start stop path)
    {left right : ℝ} (hl : start ≤ left) (hm : left ≤ right) (hr : right ≤ stop) :
    Switched off active signal left right path := by
  refine ⟨sol.1.mono ?_, sol.2.mono fun _ motion inside =>
    motion (Icc_subset_Icc hl hr inside)⟩
  rw [uIcc_of_le hm]
  exact (Icc_subset_Icc hl hr).trans Icc_subset_uIcc

theorem Switched.end_eq (left : Switched off active signal start stop path)
    (right : Switched off active signal start stop other)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (same : path start = other start) : path stop = other stop := by
  let velocity (time : ℝ) := mix off active (signal time) ((path - other) time)
  have motion : ∀ᵐ time : ℝ, time ∈ Icc start stop →
      HasDerivAt (path - other) (velocity time) time := by
    filter_upwards [left.2, right.2] with time lp rp
    intro inside
    simp only [velocity, Pi.sub_apply, map_sub]
    exact (lp inside).sub (rp inside)
  have estimate := (euclidean (Chain order)).bound ordered (left.1.sub right.1) motion
    (intervalIntegrable_const (c := ‖off‖ + ‖off - active‖)) (by
      intro time inside
      obtain ⟨row, support, _⟩ := norm_support ((path - other) time)
      exact ⟨row, support, (support.2 _).trans
        ((mix off active (signal time)).le_of_opNorm_le
          (mix_bound off active (valid.2 _ (hs.trans inside.1))) _)⟩)
  simpa [euclidean, same, sub_eq_zero] using estimate

theorem switched_unique (left : Switched off active signal start stop path)
    (right : Switched off active signal start stop other)
    (valid : Signal signal) (hs : 0 ≤ start) (same : path start = other start) :
    EqOn path other (Icc start stop) :=
  fun _ inside => (left.restrict le_rfl inside.1 inside.2).end_eq
    (right.restrict le_rfl inside.1 inside.2) valid hs inside.1 same

theorem Switched.constant (sol : Switched off active signal start stop path)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (agrees : ∀ time ∈ Ioc start stop, signal time = level) :
    path stop = evolve (mix off active level) (stop - start) (path start) := by
  let generator := mix off active level
  let curve (time : ℝ) := evolve generator (time - start) (path start)
  have smooth : ContDiff ℝ 1 curve :=
    (evolve_smooth generator (path start)).comp (contDiff_id.sub contDiff_const)
  have solves : Switched off active signal start stop curve := by
    refine ⟨smooth.contDiffOn.absolutelyContinuousOnInterval, ?_⟩
    have ne : ∀ᵐ time : ℝ, time ≠ start := by simp [ae_iff]
    filter_upwards [ne] with time notStart
    intro member
    rw [agrees _ ⟨member.1.lt_of_ne notStart.symm, member.2⟩]
    simpa only [one_smul] using!
      (evolve_point generator (path start) (time - start)).scomp time
        ((hasDerivAt_id' time).sub_const start)
  exact sol.end_eq solves valid hs ordered (by simp [curve])

theorem Runs.switched (runs : Runs off active control duration mat)
    (sol : Switched off active signal start stop path)
    (valid : Signal signal) (hs : 0 ≤ start) (ordered : start ≤ stop)
    (clock : stop - start = duration)
    (agrees : ∀ time ∈ Ioc start stop, signal time = control.drive (time - start)) :
    path stop = mat (path start) := by
  induction runs generalizing start stop with
  | empty => rw [sub_eq_zero.mp clock]; rfl
  | atom _ _ =>
    rw [← clock]
    exact sol.constant valid hs ordered agrees
  | @append early late front tail first last left right ihLeft ihRight =>
    let cut := start + early
    have before : start ≤ cut := le_add_of_nonneg_right left.nonneg
    have after : cut ≤ stop := by unfold cut; linarith [right.nonneg]
    have firstMatch (time : ℝ) (inside : time ∈ Ioc start cut) :
        signal time = front.drive (time - start) := by
      rw [agrees time ⟨inside.1, inside.2.trans after⟩]
      exact ite_eq_left (by unfold cut at inside; linarith [inside.2])
    have lastMatch (time : ℝ) (inside : time ∈ Ioc cut stop) :
        signal time = tail.drive (time - cut) := by
      rw [agrees time ⟨before.trans_lt inside.1, inside.2⟩]
      have later : early < time - start := by unfold cut at inside; linarith [inside.1]
      simp only [Control.join, ite_eq_right later.not_ge]
      congr 1
      unfold cut
      ring
    rw [ihRight (sol.restrict before after le_rfl) (hs.trans before) after
          (by unfold cut; linarith) lastMatch,
        ihLeft (sol.restrict le_rfl before after) hs before (by unfold cut; ring) firstMatch]
    rfl

/-- Uniform growth under arbitrary measurable interpolation. The two
exponents are charged per unit of time in each mode. A trajectory from
every initial state is required. -/
def UnrestrictedGrowth (off active : EndChain order) (first last : ℝ) : Prop :=
  ∃ prefactor : ℝ, 0 ≤ prefactor ∧
    ∀ signal, Signal signal → ∀ start stop, 0 ≤ start → start ≤ stop →
      ∀ initial : Chain order,
        (∃ path, Switched off active signal start stop path ∧ path start = initial) ∧
        ∀ path, Switched off active signal start stop path → path start = initial →
          ‖path stop‖ ≤ prefactor *
            exp (first * (stop - start) - (first - last) * (∫ time in start..stop, signal time)) *
              ‖initial‖

theorem UnrestrictedGrowth.common (growth : UnrestrictedGrowth off active first last) :
    CommonGrowth off active first last := by
  obtain ⟨prefactor, nonneg, bound⟩ := growth
  have envelope : Envelope off active 0 (first - last) first prefactor := by
    intro duration mass mat walk
    obtain ⟨control, runs, area⟩ := walk.runs
    apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
    intro point
    obtain ⟨⟨path, sol, init⟩, upper⟩ :=
      bound control.drive control.valid 0 duration le_rfl walk.nonneg point
    have endpoint := runs.switched sol control.valid le_rfl walk.nonneg
      (sub_zero duration) (by intro time _; rw [sub_zero])
    rw [init] at endpoint
    rw [← endpoint, exp_add]
    have step := upper path sol init
    rw [sub_zero, show (∫ time in (0 : ℝ)..duration, control.drive time) = mass from area] at step
    simp only [charge, zero_mul, sub_zero]
    exact step.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp prefactor]) (exp_pos _).le)
      (norm_nonneg _))
  obtain ⟨measure, _, _, invariant⟩ := envelope.invariant
  refine commonGrowth_iff.mpr ⟨measure, fun time ht point => ?_, fun time ht point => ?_⟩
  · simpa only [charge, zero_mul, sub_zero, mul_zero] using
      invariant _ _ _ (Walk.idle _ _ ht) point
  · have identity : charge 0 (first - last) first time time = last * time := by
      unfold charge
      ring
    simpa only [identity] using invariant _ _ _ (Walk.active _ _ ht) point

theorem CommonGrowth.unrestricted (growth : CommonGrowth off active first last) :
    UnrestrictedGrowth off active first last := by
  obtain ⟨measure, offBound, activeBound⟩ := commonGrowth_iff.mp growth
  refine ⟨measure.inverse * measure.upper, (mul_pos measure.inverse_pos measure.upper_pos).le,
    fun signal valid start stop hs ordered initial =>
      ⟨switched_exists off active valid hs ordered initial, ?_⟩⟩
  rintro path sol rfl
  let price := first - last
  let cost (time : ℝ) := first - price * signal time
  have hint := valid.integrable hs ordered
  have cost_int : IntervalIntegrable cost volume start stop :=
    (intervalIntegrable_const (c := first)).sub (hint.const_mul price)
  have estimate := measure.bound ordered sol.1 sol.2 cost_int (by
    intro time inside
    obtain ⟨row, support⟩ := measure.support (path time)
    refine ⟨row, support, ?_⟩
    obtain ⟨lo, hi⟩ := valid.2 time (hs.trans inside.1)
    have beginCap := flowCap_iff.mp offBound _ _ support
    have endCap := flowCap_iff.mp activeBound _ _ support
    simp only [mix, sub_apply, smul_apply,
      map_sub, map_smul, smul_eq_mul, cost, price]
    linarith [mul_le_mul_of_nonneg_left beginCap (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left endCap lo])
  have total : (∫ time in start..stop, cost time) =
      first * (stop - start) - price * (∫ time in start..stop, signal time) := by
    unfold cost
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := first)) (hint.const_mul price),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [total] at estimate
  refine (measure.norm_le _).trans ((mul_le_mul_of_nonneg_left estimate measure.inverse_pos.le).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (measure.le_norm _)
    (exp_pos _).le) measure.inverse_pos.le).trans_eq ?_
  unfold price
  ring

theorem unrestricted_iff_common :
    UnrestrictedGrowth off active first last ↔ CommonGrowth off active first last :=
  ⟨UnrestrictedGrowth.common, CommonGrowth.unrestricted⟩

/-- Strict stability in the unrestricted sense used at the start of Section 2. -/
def StrictlyStable (off active : EndChain order) : Prop :=
  ∃ margin : ℝ, 0 < margin ∧ UnrestrictedGrowth off active (-margin) (-margin)

theorem unrestricted_test {plant : Plant (order + 1)} {input : State (order + 1)}
    {window ratio : ℝ} (controlled : Controllable plant input) (hw : 0 < window)
    (allowed : ratio ∈ Ico (0 : ℝ) 1) :
    rateSup plant input window ratio = ⊤ ↔
      ∃ gain : Readout order, StrictlyStable (free order (-(ratio / (1 - ratio)))) (fixed 1 gain) := by
  rw [common_test controlled hw allowed]
  simp only [StrictlyStable, unrestricted_iff_common]

theorem unrestricted_price (order : ℕ) :
    let normShift := 1 / ((order + 1 : ℕ) : ℝ)
    sInf {price | ∃ gain : Readout order, UnrestrictedGrowth (free order normShift)
        (fixed normShift gain) price 0} = (lossValue (order + 1))⁻¹ := by
  simp only [unrestricted_iff_common]
  exact common_price order

end Excitation
