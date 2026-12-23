module

public import Analysis46.Volterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-! Lift the scalar history to an ordinary linear integral equation on
C([s,t]). Evaluation at the running time recovers the Volterra solution. -/

abbrev History (s t : ℝ) := C(Icc s t, ℝ)

variable {h g r u : ℝ → ℝ} {s t v : ℝ}

def Kernel.history (hh : Kernel h) (s t : ℝ) : C(ℝ, History s t) :=
  ContinuousMap.curry ⟨fun p : ℝ × Icc s t => h (max (p.2.val - p.1) 0),
    hh.1.comp_continuous (by fun_prop) (fun _ => le_max_right _ _)⟩

theorem Kernel.history_val (hh : Kernel h) (i : Icc s t) (le : v ≤ i.val) :
    hh.history s t v i = h (i.val - v) := by
  change h (max _ 0) = _
  rw [max_eq_left (sub_nonneg.mpr le)]

def Window.extend (w : Window u s t) (p : History s t) (x : ℝ) := p (projIcc s t w.le x)

theorem Window.extend_eq (w : Window u s t) (p : History s t) (hv : v ∈ Icc s t) :
    w.extend p v = p ⟨v,hv⟩ := by rw [extend, projIcc_of_mem w.le hv]

theorem Window.solve (w : Window u s t) (hh : Kernel h) (p : History s t) :
    ∃ r, Reacts h u s t (w.extend p) r := by
  obtain ⟨M, hm, b⟩ := hh.bound
  let op (v : ℝ) := (ContinuousMap.evalCLM ℝ (M := ℝ) (projIcc s t w.le v)).smulRight
    (u v • hh.history s t v)
  have bounded (v : ℝ) (hv : v ∈ Icc s t) : ‖op v‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ hm.le
    intro y
    change ‖w.extend y v • u v • hh.history s t v‖ ≤ M * ‖y‖
    have hy : ‖w.extend y v‖ ≤ ‖y‖ := y.norm_coe_le_norm _
    have hu : ‖u v‖ ≤ 1 := (Real.norm_of_nonneg (w.level hv)).trans_le
      (w.signal.2 _ (w.start.trans hv.1)).2
    have hh' : ‖hh.history s t v‖ ≤ M :=
      (ContinuousMap.norm_le _ hm.le).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact b _ (le_max_right _ _)
    rw [norm_smul, norm_smul, mul_comm M]
    exact mul_le_mul hy ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hh') (by positivity) (norm_nonneg _)
  have int (y : ℝ → History s t) (hy : ContinuousOn y (Icc s t)) :
      IntervalIntegrable (fun v => op v (y v)) volume s t := by
    have hc := (hy.eval (continuous_projIcc (a := s) (b := t) (h := w.le)).continuousOn)
    have hc' : ContinuousOn (fun v => w.extend (y v) v) (uIcc s t) :=
      hc.mono (uIcc_of_le w.le).subset
    convert w.int.smul_continuousOn (hc'.smul (hh.history s t).continuous.continuousOn) using 1
    funext v
    exact smul_comm (w.extend (y v) v) (u v) (hh.history s t v)
  obtain ⟨y, hy, ys, eq⟩ := Excitation.linear_integral_exists op w.le p hm.le bounded int
  refine ⟨fun x => w.extend (y x) x, hy.eval continuous_projIcc.continuousOn, fun x hx => ?_⟩
  let ev := ContinuousMap.evalCLM ℝ (M := ℝ) (projIcc s t w.le x)
  have statement := congrArg ev (eq s x le_rfl hx.1 hx.2)
  have sub : IntervalIntegrable (fun v => op v (y v)) volume s x :=
    (int y hy).mono_set (by rw [uIcc_of_le w.le, uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)
  rw [map_sub, ys, ← ev.intervalIntegral_comp_comm sub] at statement
  refine (sub_eq_iff_eq_add'.mp statement).trans (congrArg (w.extend p x + ·) ?_)
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hx.1] at hv
  change w.extend (y v) v * (u v * hh.history s t v (projIcc s t w.le x)) = _
  rw [projIcc_of_mem w.le hx, hh.history_val _ hv.2]
  ring

theorem Window.response (w : Window u s t) (hh : Kernel h) : ∃ r, Response h u s t r := by
  obtain ⟨r, hr⟩ := w.solve hh (hh.history s t s)
  refine ⟨r, hr.1, fun i hi => ?_⟩
  rw [hr.2 i hi, w.extend_eq _ hi, hh.history_val _ hi.1]

theorem Window.read (w : Window u s t) (hh : Kernel h) :
    ∃ T : History s t →L[ℝ] ℝ, ∀ (p : History s t) (r : ℝ → ℝ),
      Reacts h u s t (w.extend p) r → T p = r t := by
  choose path solves using w.solve hh
  let F : History s t →ₗ[ℝ] ℝ :=
    { toFun := fun p => path p t
      map_add' := fun p q => by
        have a := (solves p).lin (solves q) hh w 1
        simpa using (solves (p+q)).unique a hh w (by intro i _; simp [extend])
      map_smul' := fun a p => by
        have hz : Reacts h u s t (fun _ => 0) (fun _ => 0) :=
          ⟨continuousOn_const, fun i _ => by simp⟩
        simpa using (solves (a • p)).unique (hz.lin (solves p) hh w a) hh w
          (by intro i _; simp [extend]) }
  obtain ⟨M, hm, b⟩ := hh.bound
  have hb (p : History s t) : ‖F p‖ ≤ Real.exp (M * ∫ i in s..t, u i) * ‖p‖ := by
    rw [Real.norm_eq_abs]
    apply (solves p).bound w hm.le (fun _ hi => b _ hi.1)
    intro i _
    rw [← Real.norm_eq_abs]
    exact p.norm_coe_le_norm _
  refine ⟨F.mkContinuous _ hb, fun p r hr => ?_⟩
  exact (solves p).unique hr hh w (fun _ _ => rfl)

end Pricing
