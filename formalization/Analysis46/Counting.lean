module

public import Analysis46.CutTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {x r a b D s β : ℝ} {u : Bool}

theorem step_mean (hr : 0 < r) :
    IntegrableOn ((Ioc 0 r).indicator (fun _ => (1:ℝ))) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (Ioc 0 r).indicator (fun _ => (1:ℝ)) t) = r := by
  constructor
  · rw [integrableOn_indicator_iff (measurableSet_Ioc.nullMeasurableSet),
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,sub_zero,max_eq_left hr.le]

theorem mean_squeeze (hn : 0 ≤ β) (hr : 0 < r) (lt : r < 1) (gt : 1 < s) :
    2*β/π*r ≤ mean β (taper (1/2) (chart r)) ∧
    mean β (taper (chart s) (1/2)) ≤ 2*β/π*s := by
  have zr : 1/2 < chart r := chart_one ▸ chart_anti hr.le lt
  have zs : chart s < 1/2 := chart_one ▸ chart_anti zero_le_one gt
  have p : (0:ℝ) < 1/2 := by norm_num
  have ps := chart_pos s
  have co : 0 ≤ 2*β/π := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ co
    refine (step_mean hr).2.ge.trans (setIntegral_mono_on (step_mean hr).1
      (test_int (taper_test p (chart r))) measurableSet_Ioi fun t ht => ?_)
    rw [taper_val p zr]
    by_cases h : t ∈ Ioc 0 r
    · have l : chart r ≤ chart t := h.2.eq_or_lt.elim (fun e => by rw [e])
        (fun e => (chart_anti h.1.le e).le)
      rw [indicator_of_mem h,ramp_one zr l]
    rw [indicator_of_notMem h]
    exact (ramp_bounds _ _ _).1
  have hp := zero_lt_one.trans gt
  apply mul_le_mul_of_nonneg_left _ co
  refine (setIntegral_mono_on (test_int (taper_test ps (1/2))) (step_mean hp).1
    measurableSet_Ioi ?_).trans_eq (step_mean hp).2
  intro t ht
  rw [taper_val ps zs]
  by_cases h : t ∈ Ioc 0 s
  · rw [indicator_of_mem h]
    exact (ramp_bounds _ _ _).2
  have st : s < t := lt_of_not_ge (fun e => h ⟨ht,e⟩)
  rw [indicator_of_notMem h,ramp_zero zs (chart_anti hp.le st).le]

theorem count_large (v : Valid u L) (t : TypeLimit (product a L) D) :
    Tendsto (fun x : ℝ => count L x⁻¹ / x) atTop (𝓝 (2*(D-a)/π)) := by
  have nn := sub_nonneg.mpr (v.type_ge t)
  have lc : Tendsto (fun r : ℝ => 2*(D-a)/π*r) (𝓝 1) (𝓝 (2*(D-a)/π)) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1)).const_mul (2*(D-a)/π)
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨r,⟨hp,hl⟩,e⟩ := ((show ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo 0 1 from
      Ioo_mem_nhdsLT zero_lt_one).and (eventually_nhdsWithin_of_eventually_nhds
        (lc.eventually (lt_mem_nhds hd)))).exists
    have le := lt_of_lt_of_le e (mean_squeeze nn hp hl one_lt_two).1
    have ml := (matches_all v t (taper_test (by norm_num : (0:ℝ)<1/2) (chart r))).2
    filter_upwards [ml.eventually (lt_mem_nhds le),eventually_gt_atTop (0:ℝ)] with x hx xp
    exact lt_of_lt_of_le hx (count_squeeze v xp (chart_pos 2)
      (chart_one ▸ chart_anti zero_le_one one_lt_two) (chart_one ▸ chart_anti hp.le hl)).1
  intro d hd
  obtain ⟨s,hs,e⟩ := ((show ∀ᶠ s in 𝓝[>] (1:ℝ), 1 < s from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (lc.eventually (gt_mem_nhds hd)))).exists
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hl : (1:ℝ)/2 < 1 := by norm_num
  have le := lt_of_le_of_lt (mean_squeeze nn hp hl hs).2 e
  have ml := (matches_all v t (taper_test (chart_pos s) (1/2))).2
  filter_upwards [ml.eventually (gt_mem_nhds le),eventually_gt_atTop (0:ℝ)] with x hx xp
  exact lt_of_le_of_lt (count_squeeze v xp (chart_pos s)
    (chart_one ▸ chart_anti zero_le_one hs) (chart_one ▸ chart_anti hp.le hl)).2 hx

def Density (L : ℕ → Block) (C : ℝ) :=
  Tendsto (fun r => r*count L r) (𝓝[>] 0) (𝓝 C)

theorem Valid.density (v : Valid u L) (t : TypeLimit (product a L) D) :
    Density L (2*(D-a)/π) := by
  apply ((count_large v t).comp tendsto_inv_nhdsGT_zero).congr
  intro x
  simp [div_eq_mul_inv,mul_comm]

theorem Represents.count {f : ℂ → ℂ} {p : ℕ} (m : Represents f p a L) (t : TypeLimit f D) :
    Tendsto (fun r => π*r/2*count L r) (𝓝[>] 0) (𝓝 (D-a)) := by
  have g := m.2.2.1.density (m.typeProduct t)
  have e : (π/2)*(2*(D-a)/π) = D-a := by have := pi_pos; field_simp
  rw [← e]
  exact (Tendsto.const_mul (π/2) g).congr fun _ => by ring

end Pricing
