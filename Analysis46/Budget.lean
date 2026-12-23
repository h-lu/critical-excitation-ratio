module

public import Analysis46.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {h r u : ℝ → ℝ} {s t v l m M c : ℝ}

theorem Response.left (hr : Response h u s t r) (hv : v ∈ Icc s t) :
    Response h u s v r :=
  Reacts.left (g := fun x => h (x-s)) hr hv

theorem Response.bound (hr : Response h u s t r) (w : Window u s t) (hm : 0 ≤ M)
    (hb : ∀ i ∈ Icc 0 (t-s), |h i| ≤ M) (hl : (∫ i in s..t, u i) ≤ l) :
    |r t| ≤ exp (M * l) * M :=
  (Reacts.bound (g := fun i => h (i-s)) hr w hm hb (N := M) (fun _ hi =>
    hb _ ⟨sub_nonneg.mpr hi.1, sub_le_sub hi.2 le_rfl⟩)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hm)) hm)

theorem signal_zero : Signal (fun _ => 0) :=
  ⟨aemeasurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩

theorem signal_cut (hu : Signal u) (c : ℝ) : Signal ((Ioi c).indicator u) := by
  refine ⟨hu.1.indicator measurableSet_Ioi, fun x hx => ?_⟩
  by_cases h : x ∈ Ioi c
  · rw [indicator_of_mem h]; exact hu.2 x hx
  · rw [indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

def samples (h : ℝ → ℝ) (l : ℝ) : Set ℝ :=
  {a | ∃ s t u r, 0 ≤ s ∧ s ≤ t ∧ Signal u ∧ (∫ i in s..t, u i) ≤ l ∧
    Response h u s t r ∧ a = |r t|}

theorem samples_mem (w : Window u s t) (hr : Response h u s t r)
    (hl : (∫ i in s..t, u i) ≤ l) : |r t| ∈ samples h l :=
  ⟨s, t, u, r, w.start, w.le, w.signal, hl, hr, rfl⟩

theorem samples_zero (hh : Kernel h) (hl : 0 ≤ l) : |h 0| ∈ samples h l := by
  let w : Window (fun _ => 0) 0 0 := ⟨signal_zero, le_rfl, le_rfl⟩
  obtain ⟨r, hr⟩ := w.response hh
  have eq := hr.2 0 ⟨le_rfl,le_rfl⟩
  simpa [show r 0 = h 0 by simpa using eq] using samples_mem w hr (l := l) (by simpa)

theorem S_le (hh : Kernel h) (hl : 0 ≤ l)
    (b : ∀ {s t u r}, Window u s t → Response h u s t r →
      (∫ i in s..t, u i) ≤ l → |r t| ≤ M) : S h l ≤ M := by
  apply csSup_le (s := samples h l) ⟨_, samples_zero hh hl⟩
  rintro _ ⟨s,t,u,r,hs,hst,hu,hint,hr,rfl⟩
  exact b ⟨hu,hs,hst⟩ hr hint

theorem Response.le_S (hr : Response h u s t r) (w : Window u s t) (hh : Kernel h)
    (hl : (∫ i in s..t, u i) ≤ l) : |r t| ≤ S h l := by
  obtain ⟨M, hm, b⟩ := hh.bound
  refine le_csSup (s := samples h l) ⟨exp (M*l) * M, ?_⟩ (samples_mem w hr hl)
  rintro _ ⟨s,t,u,r,hs,hst,hu,hint,hr,rfl⟩
  exact hr.bound ⟨hu,hs,hst⟩ hm.le (fun _ hi => b _ hi.1) hint

theorem S_nonneg (hh : Kernel h) (hl : 0 ≤ l) : 0 ≤ S h l := by
  obtain ⟨s,t,u,r,hs,hst,hu,hint,hr,_⟩ := samples_zero hh hl
  exact (abs_nonneg _).trans (hr.le_S ⟨hu,hs,hst⟩ hh hint)

theorem S_mono (hh : Kernel h) (hl : 0 ≤ l) (hm : l ≤ m) : S h l ≤ S h m :=
  S_le hh hl fun w hr b => hr.le_S w hh (b.trans hm)

theorem cut_integral (w : Window u s t) (hc : c ∈ Icc s t) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc s t)) :
    (∫ v in s..t, (Ioi c).indicator u v * g v) = ∫ v in c..t, u v * g v := by
  let p : Window ((Ioi c).indicator u) s t := ⟨signal_cut w.signal _,w.start,w.le⟩
  have a := (p.left hc).int.mul_continuousOn (hg.mono
    ((uIcc_of_le hc.1).subset.trans (Icc_subset_Icc le_rfl hc.2)))
  have b := (p.sub hc.1 hc.2 le_rfl).int.mul_continuousOn (hg.mono
    ((uIcc_of_le hc.2).subset.trans (Icc_subset_Icc hc.1 le_rfl)))
  rw [← intervalIntegral.integral_add_adjacent_intervals a b]
  conv_rhs => rw [← zero_add (∫ v in c..t, u v * g v)]
  congr 1
  · rw [← intervalIntegral.integral_zero (a := s) (b := c) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hc.1] at hv
    simp [indicator_of_notMem (notMem_Ioi.mpr hv.2)]
  apply intervalIntegral.integral_congr_ae
  apply ae_of_all
  intro v hv
  rw [uIoc_of_le hc.2] at hv
  rw [indicator_of_mem (mem_Ioi.mpr hv.1)]

theorem Window.read_le (w : Window u s t) (hh : Kernel h)
    (T : History s t →L[ℝ] ℝ)
    (eq : ∀ (p : History s t) (r : ℝ → ℝ), Reacts h u s t (w.extend p) r → T p = r t)
    (hl : (∫ i in s..t, u i) ≤ l) (hv : 0 ≤ v) (hs : v ≤ s) :
    |T (hh.history s t v)| ≤ S h l := by
  let w' : Window ((Ioi s).indicator u) v t :=
    ⟨signal_cut w.signal s, hv, hs.trans w.le⟩
  obtain ⟨r, hr⟩ := w'.response hh
  have wo : Window u v t := ⟨w.signal,hv,w'.le⟩
  have loss := cut_integral wo ⟨hs,w.le⟩ (fun _ => 1) continuousOn_const
  simp only [mul_one] at loss
  rw [eq _ r]
  · exact hr.le_S w' hh (loss.trans_le hl)
  refine ⟨hr.1.mono (Icc_subset_Icc hs le_rfl), fun x hx => ?_⟩
  have mx : x ∈ Icc v t := ⟨hs.trans hx.1,hx.2⟩
  rw [hr.2 x mx, w.extend_eq _ hx, hh.history_val _ mx.1]
  congr 1
  have hc : ContinuousOn (fun i => h (x-i)) (Icc v x) :=
    hh.1.comp (by fun_prop) (fun _ hi => sub_nonneg.mpr hi.2)
  conv_lhs => arg 1; ext; rw [mul_comm (h _), mul_assoc]
  conv_rhs => arg 1; ext; rw [mul_comm (h _), mul_assoc]
  exact cut_integral (wo.left mx) ⟨hs,hx.1⟩ _ (hc.mul (hr.left mx).1)

end Pricing
