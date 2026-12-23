module

public import Analysis46.Perturb
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {h r u : ℝ → ℝ} {s t l a e : ℝ}

def damp (e : ℝ) (h : ℝ → ℝ) (x : ℝ) := exp (-e*x) * h x
def dilate (a : ℝ) (h : ℝ → ℝ) (x : ℝ) := a * h (a*x)

theorem damp_abs (he : 0 ≤ e) (h : ℝ → ℝ) (hx : 0 ≤ t) : |damp e h t| ≤ |h t| := by
  rw [damp,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hx))

theorem Kernel.damp (hh : Kernel h) (he : 0 ≤ e) : Kernel (damp e h) := by
  obtain ⟨M,hM⟩ := hh.2
  exact ⟨ContinuousOn.mul (by fun_prop) hh.1,M,fun _ hi => (damp_abs he h hi).trans (hM _ hi)⟩

theorem Response.damp (hr : Response h u s t r) (e : ℝ) :
    Response (damp e h) u s t (fun x => exp (-e*(x-s)) * r x) := by
  refine ⟨ContinuousOn.mul (by fun_prop) hr.1, fun x hx => ?_⟩
  dsimp only [Pricing.damp]
  rw [hr.2 x hx, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro i _
  rw [show -e * (x-s) = -e * (x-i) + -e * (i-s) by ring, exp_add]
  ring

theorem S_damp (hh : Kernel h) (he : 0 ≤ e) (hl : 0 ≤ l) : S (damp e h) l ≤ S h l := by
  apply S_le (hh.damp he) hl
  intro s t u r w hr b
  obtain ⟨q,hq⟩ := w.response hh
  have eq := Reacts.unique (g := fun x => damp e h (x-s)) (v := fun x => damp e h (x-s))
    hr (hq.damp e) (hh.damp he) w (fun _ _ => rfl)
  rw [eq, abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he)
      (sub_nonneg.mpr w.le)))).trans (hq.le_S w hh b)

theorem Kernel.dilate (hh : Kernel h) (ha : 0 < a) : Kernel (dilate a h) := by
  obtain ⟨M,b⟩ := hh.2
  refine ⟨continuousOn_const.mul (hh.1.comp (by fun_prop)
    (fun _ hi => mul_nonneg ha.le hi)),a*M,fun x hx => ?_⟩
  rw [Pricing.dilate,abs_mul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (b _ (mul_nonneg ha.le hx)) ha.le

theorem Window.stretch (w : Window u s t) (ha : 0 < a) :
    Window (fun x => u (a⁻¹*x)) (a*s) (a*t) := by
  refine ⟨⟨?_,fun x hx => w.signal.2 _ (mul_nonneg (inv_pos.mpr ha).le hx)⟩,
    mul_nonneg ha.le w.start,mul_le_mul_of_nonneg_left w.le ha.le⟩
  exact w.signal.1.comp_quasiMeasurePreserving
    ((Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr ha).ne').restrict
      (fun _ hx => mul_nonneg (inv_pos.mpr ha).le hx))

theorem S_dilate_le (hh : Kernel h) (ha : 0 < a) (hl : 0 ≤ l) :
    S (dilate a h) l ≤ a * S h (a*l) := by
  apply S_le (hh.dilate ha) hl
  intro s t u r w hr b
  obtain ⟨q,hq⟩ := (w.stretch ha).response hh
  have sol : Response (dilate a h) u s t (dilate a q) := by
    refine ⟨continuousOn_const.mul (hq.1.comp (by fun_prop)
      (fun x hx => ⟨mul_le_mul_of_nonneg_left hx.1 ha.le,
        mul_le_mul_of_nonneg_left hx.2 ha.le⟩)),fun x hx => ?_⟩
    dsimp only [dilate]
    rw [hq.2 (a*x) ⟨mul_le_mul_of_nonneg_left hx.1 ha.le,
      mul_le_mul_of_nonneg_left hx.2 ha.le⟩,mul_add,mul_sub a x s]
    congr 1
    rw [← intervalIntegral.smul_integral_comp_mul_left
      (fun i => h (a*x-i) * u (a⁻¹*i) * q i) a, smul_eq_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro i _
    simp only [inv_mul_cancel_left₀ ha.ne',mul_sub]
    ring
  have eq := Reacts.unique (g := fun x => dilate a h (x-s)) (v := fun x => dilate a h (x-s))
    hr sol (hh.dilate ha) w (fun _ _ => rfl)
  rw [eq,dilate,abs_mul,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left (hq.le_S (w.stretch ha) hh _) ha.le
  rw [intervalIntegral.integral_comp_mul_left _ (inv_pos.mpr ha).ne', inv_inv,
    inv_mul_cancel_left₀ ha.ne', inv_mul_cancel_left₀ ha.ne', smul_eq_mul]
  exact mul_le_mul_of_nonneg_left b ha.le

theorem cost_dilate_le (hh : Kernel h) (ha : 0 < a) :
    cost (dilate a h) ≤ a * cost h := by
  rw [← div_le_iff₀' ha]
  apply hh.cost_glb.2
  rintro c ⟨hc,M,b⟩
  rw [div_le_iff₀' ha]
  apply cost_le (M := a*M) (mul_nonneg ha.le hc)
  intro l hl
  refine (S_dilate_le hh ha hl).trans <| (mul_le_mul_of_nonneg_left
    (b _ (mul_nonneg ha.le hl)) ha.le).trans_eq ?_
  rw [mul_left_comm c,mul_assoc a c,mul_assoc a M]

theorem cost_dilate (hh : Kernel h) (ha : 0 < a) : cost (dilate a h) = a * cost h := by
  apply le_antisymm (cost_dilate_le hh ha)
  have le := cost_dilate_le (hh.dilate ha) (inv_pos.mpr ha)
  rw [show dilate a⁻¹ (dilate a h) = h by
    funext x; simp [dilate,mul_inv_cancel_left₀ ha.ne',inv_mul_cancel_left₀ ha.ne'],
    le_inv_mul_iff₀ ha] at le
  exact le

end Pricing
