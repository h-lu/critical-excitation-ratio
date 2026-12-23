module

public import Analysis46.Hurwitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real
variable {m : ℕ} {a η δ c : ℝ} {k : Gain m}

theorem Hurwitz.eventually_shift (good : Hurwitz a k) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Hurwitz (a+δ) k := by
  obtain ⟨poles,hit,prod,_⟩ := gain_spectrum k
  have ev : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i, a + δ + (poles i).re < 0 := by
    rw [eventually_all]
    intro i
    exact (show Continuous (fun δ => a+δ+(poles i).re) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using good _ (hit i)))
  filter_upwards [ev] with δ h
  intro p hp
  rw [Polynomial.IsRoot.def,prod,Finset.prod_eq_zero_iff] at hp
  obtain ⟨i,_,hi⟩ := hp
  rw [sub_eq_zero.mp hi]
  exact h i

theorem free_shift (m : ℕ) (a δ : ℝ) :
    free m (a+δ) = free m a + δ • (1 : Op m) := by
  simp [free,add_smul,add_assoc]

theorem fixed_shift (k : Gain m) (a δ : ℝ) :
    fixed (a+δ) k = fixed a k + δ • (1 : Op m) := by
  simp [fixed,free_shift,add_sub_right_comm]

theorem finite_shift (k : Gain m) (a δ t : ℝ) :
    finiteKernel (a+δ) k t = exp (δ*t) * finiteKernel a k t := by
  unfold finiteKernel impulse
  rw [fixed_shift,evolve_plus,smul_apply,map_smul,smul_eq_mul]

theorem shift_difference (hp : 0 < η) (hd : δ ∈ Icc (0:ℝ) η) {t : ℝ} (ht : 0 ≤ t)
    {M : ℝ} (_hm : 0 ≤ M) (b : |finiteKernel (a+2*η) k t| ≤ M) :
    |finiteKernel (a+δ) k t - finiteKernel a k t| ≤ δ * (M / η) := by
  rw [finite_shift,abs_mul,abs_of_pos (exp_pos _)] at b
  rw [finite_shift, ← sub_one_mul,abs_mul,abs_of_nonneg
    (sub_nonneg.mpr (one_le_exp (mul_nonneg hd.1 ht)))]
  have diff : exp (δ*t) - 1 ≤ (δ*t)*exp (δ*t) := by
    have l := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (δ*t)) (exp_pos (δ*t)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at l
    linarith
  have h1 : η*t ≤ exp (η*t) := by linarith [add_one_le_exp (η*t)]
  rw [← mul_div_assoc,le_div_iff₀ hp]
  calc
    _ ≤ (δ*t)*exp (δ*t) * |finiteKernel a k t| * η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right diff (abs_nonneg _)) hp.le
    _ = δ * (η*t * exp (δ*t) * |finiteKernel a k t|) := by ring
    _ ≤ δ * M := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ b) hd.1
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hd.2 ht]

theorem margin_shift (hg : CommonGrowth (free m (d m+δ)) (fixed (d m+δ) k) c 0) :
    Growth k c δ := by
  rw [growth_iff,commonGrowth_iff]
  rw [free_shift,fixed_shift,commonGrowth_iff] at hg
  obtain ⟨N,h₁,h₂⟩ := hg
  refine ⟨N,flowCap_iff.mpr (fun x r h => ?_),flowCap_iff.mpr (fun x r h => ?_)⟩
  · have b := flowCap_iff.mp h₁ x r h
    simp only [add_apply,smul_apply,show (1:Op m) x = x by rfl,map_add,map_smul,smul_eq_mul,h.1] at b
    change r (free m (d m) x) ≤ _
    linarith
  · have b := flowCap_iff.mp h₂ x r h
    simp only [add_apply,smul_apply,show (1:Op m) x = x by rfl,map_add,map_smul,smul_eq_mul,h.1] at b
    change r (fixed (d m) k x) ≤ _
    linarith

/-- For Hurwitz rows even the gain can be kept fixed while making the price strict. -/
theorem Hurwitz.strict (good : Hurwitz (d m) k) (hc : cost (finiteKernel (d m) k) < c) :
    ∃ δ > 0, Growth k c δ := by
  have hh := good.inverse.1
  obtain ⟨M,hm,b⟩ := hh.bound
  obtain ⟨ε,he,near⟩ := cost_near hh hc M hm.le
  have plus : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have st := eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0) good.eventually_shift
  obtain ⟨e,ep,ok⟩ := (plus.and st).exists
  let η := e/2
  have hp : 0 < η := half_pos ep
  have stable : Hurwitz (d m + 2*η) k := by rwa [show 2*η = e by unfold η; ring]
  obtain ⟨K,hK,high⟩ := stable.inverse.1.bound
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < η ∧ δ * (K / η) < ε := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (eventually_lt_nhds hp).and ((continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using he)))
  obtain ⟨δ,hd,shift,small,le⟩ := (plus.and (st.and ev)).exists
  refine ⟨δ,hd,margin_shift (growth_of_cost _ (visible_of_hurwitz (add_pos (d_pos m) hd)
    shift.nonzero) shift.inverse.1 ((cost_lt_iff shift.inverse.1).mpr ?_))⟩
  exact near _ _ hh shift.inverse.1 b (fun _ _ => le_rfl)
    (fun t ht => (shift_difference hp ⟨hd.le,small.le⟩ ht hK.le (high t ht)).trans le.le)

end Pricing
