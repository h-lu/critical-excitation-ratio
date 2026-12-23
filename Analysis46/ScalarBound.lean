module

public import Analysis46.Duhamel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real

variable {m : ℕ} {s t c M l : ℝ} {u : ℝ → ℝ} {k : Gain m} {b : X m}
    {D F T : Op m} {path : ℝ → X m} {N : Gauge (X m)}

theorem pulse_bound (hd : FlowCap N D 0) (hb : b ≠ 0)
    (read : ∀ v, |k v| * N.size b ≤ M * N.size v) :
    ∀ t ≥ 0, |impulse D b k t| ≤ M := by
  intro t ht
  have pos : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((mul_nonneg (abs_nonneg _) (N.nonneg _)).trans (read b))
      (N.positive hb)
  apply le_of_mul_le_mul_right _ (N.positive hb)
  exact (read _).trans (mul_le_mul_of_nonneg_left (by simpa using hd _ ht b) pos)

theorem switched_bound (hd : FlowCap N D 0) (hf : FlowCap N F c)
    (w : Window u s t) (sol : Switched D F u s t path) :
    N.size (path t) ≤ exp (c * ∫ v in s..t, u v) * N.size (path s) := by
  rw [← intervalIntegral.integral_const_mul]
  refine N.bound w.le sol.1 sol.2 (w.int.const_mul c) ?_
  intro v hv
  obtain ⟨row, sup⟩ := N.support (path v)
  refine ⟨row, sup, ?_⟩
  have left := flowCap_iff.mp hd _ _ sup
  have right := flowCap_iff.mp hf _ _ sup
  obtain ⟨lo,hi⟩ := w.signal.2 _ (w.start.trans hv.1)
  simp only [mix, sub_apply, smul_apply, map_sub, map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left right lo]

theorem pulse_S (hd : FlowCap N D 0) (hf : FlowCap N F c) (hc : 0 ≤ c)
    (hb : b ≠ 0) (eq : F = D + k.smulRight b) (hm : 0 ≤ M)
    (read : ∀ v, |k v| * N.size b ≤ M * N.size v) (hl : 0 ≤ l) :
    S (impulse D b k) l ≤ M * exp (c*l) := by
  have hh : Kernel (impulse D b k) :=
    ⟨(impulse_cont ..).continuousOn,M,pulse_bound hd hb read⟩
  apply S_le hh hl
  intro s t u r w hr le
  obtain ⟨path,sol,init⟩ := switched_exists D F w.signal w.start w.le b
  have same := Reacts.unique (g := fun i => impulse D b k (i-s))
    (v := fun i => impulse D b k (i-s)) hr
    (response_of_switched sol w.le init eq) hh w (fun _ _ => rfl)
  rw [same]
  have bound := switched_bound hd hf w sol
  rw [init] at bound
  apply le_of_mul_le_mul_right _ (N.positive hb)
  rw [mul_assoc M]
  exact (read _).trans (mul_le_mul_of_nonneg_left (bound.trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le hc))
      (N.nonneg _))) hm)

theorem walk_read (eq : F = D + k.smulRight b) (hh : Kernel (impulse D b k))
    (walk : Walk F D t l T) : |k (T b)| ≤ S (impulse D b k) (t-l) := by
  obtain ⟨control,runs,area⟩ := walk.runs
  obtain ⟨path,sol,init⟩ := switched_exists F D control.valid le_rfl walk.nonneg b
  have endpoint := runs.switched sol control.valid le_rfl walk.nonneg
    (sub_zero t) (by intro i _; rw [sub_zero])
  rw [init] at endpoint
  have r := response_of_switched (switched_flip sol) walk.nonneg init eq
  have w : Window (fun i => 1-control.drive i) 0 t :=
    ⟨complement control.valid,le_rfl,walk.nonneg⟩
  rw [← endpoint]
  apply r.le_S w hh
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (control.valid.integrable le_rfl walk.nonneg), intervalIntegral.integral_const,
    show (∫ i in (0:ℝ)..t, control.drive i) = l from area]
  simp

theorem evolve_plus (D : Op m) (a t : ℝ) :
    evolve (D + a • (1 : Op m)) t = exp (a*t) • evolve D t := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Op m)
  have comm : Commute (t • D) ((a*t) • (1 : Op m)) := (Commute.one_right _).smul_right _
  have eq := NormedSpace.map_exp (algebraMap ℝ (Op m)) (continuous_algebraMap ℝ _) (a*t)
  simp only [Algebra.algebraMap_eq_smul_one,← Real.exp_eq_exp_ℝ] at eq
  unfold evolve
  rw [smul_add,smul_smul,mul_comm t, NormedSpace.exp_add_of_commute comm,← eq, mul_smul_comm,
    mul_one]

end Pricing
