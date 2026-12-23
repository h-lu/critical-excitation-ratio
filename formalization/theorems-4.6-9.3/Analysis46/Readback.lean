module

public import Analysis46.ScalarBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation Real Metric

variable {m : ℕ} {d₀ c : ℝ} {k : Gain m}
def force (m : ℕ) (a : ℝ) (t : ℝ) : Op m := evolve (free m a) t

theorem separates (a : ℝ) (visible : k (axis 0) ≠ 0)
    (T : Op m) (nz : T ≠ 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1,
      k (force m a t (T (force m a s (actuator m)))) ≠ 0 := by
  obtain ⟨s,hs,nonzero⟩ := sees_actuator nz
  obtain ⟨t,ht,hit⟩ := sees_state visible nonzero isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  refine ⟨s,hs,t,ht,?_⟩
  unfold force free
  rw [evolve_plus,evolve_plus,smul_apply,smul_apply,map_smul,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) hit)

/-- A scalar test over all interruption signals controls the full transition
operator. The observation and injection times each cost at most one. -/
theorem reconstruct_norm (a : ℝ) (visible : k (axis 0) ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (T : Op m) (V : ℝ), 0 ≤ V →
      (∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
        |k (force m a t (T (force m a s (actuator m))))| ≤ V) → ‖T‖ ≤ R * V := by
  let region (n : ℕ) : Set (Op m) :=
    ⋃ s ∈ Ioo (0:ℝ) 1, ⋃ t ∈ Ioo (0:ℝ) 1,
      {T | 1 < (n : ℝ) * |k (force m a t (T (force m a s (actuator m))))|}
  have op (n) : IsOpen (region n) := by
    apply isOpen_biUnion
    intro s _
    apply isOpen_biUnion
    intro t _
    apply isOpen_lt continuous_const
    fun_prop
  have covers : sphere (0 : Op m) 1 ⊆ ⋃ n, region n := by
    intro T unit
    obtain ⟨s,hs,t,ht,hit⟩ := separates a visible T (by intro eq; simp [eq] at unit)
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / |k (force m a t (T (force m a s (actuator m))))|)
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨s,hs,mem_iUnion₂.mpr
      ⟨t,ht,(div_lt_iff₀ (abs_pos.mpr hit)).mp hn⟩⟩⟩
  have mono : Monotone region := by
    intro i j le T hi
    obtain ⟨s,hs,ht⟩ := mem_iUnion₂.mp hi
    obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp ht
    refine mem_iUnion₂.mpr ⟨s,hs,mem_iUnion₂.mpr ⟨t,ht,?_⟩⟩
    simp only [mem_ofPred_eq] at h ⊢
    exact h.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (abs_nonneg _))
  obtain ⟨n,total⟩ := (isCompact_sphere (0 : Op m) 1).elim_directed_cover
    region op covers mono.directed_le
  refine ⟨n,Nat.cast_nonneg _,fun T V hv b => ?_⟩
  by_cases nz : T = 0
  · rw [nz,norm_zero]; positivity
  have pos := norm_pos_iff.mpr nz
  obtain ⟨s,hs,ht⟩ := mem_iUnion₂.mp (total (show ‖T‖⁻¹ • T ∈ sphere (0 : Op m) 1 by
    simp [norm_smul,pos.ne']))
  obtain ⟨t,ht,hit⟩ := mem_iUnion₂.mp ht
  change 1 < (n:ℝ) * |k (force m a t ((‖T‖⁻¹ • T) (force m a s (actuator m))))| at hit
  rw [smul_apply,map_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),
    mul_left_comm (n:ℝ),lt_inv_mul_iff₀ pos,mul_one] at hit
  exact hit.le.trans (mul_le_mul_of_nonneg_left (b _ hs _ ht) (Nat.cast_nonneg _))

theorem fixed_rank (k : Gain m) (a : ℝ) :
    free m a = fixed a k + k.smulRight (actuator m) :=
  (sub_add_cancel ..).symm

def finiteKernel (a : ℝ) (k : Gain m) := impulse (fixed a k) (actuator m) k

theorem growth_of_cost (a : ℝ) (visible : k (axis 0) ≠ 0)
    (hh : Kernel (finiteKernel a k)) (hc : cost (finiteKernel a k) < c) :
    CommonGrowth (free m a) (fixed a k) c 0 := by
  have cp := (cost_nonneg hh).trans_lt hc
  obtain ⟨K,hK,b⟩ := cost_bound hh hc
  obtain ⟨R,hR,read⟩ := reconstruct_norm a visible
  have env : Envelope (free m a) (fixed a k) 0 c c (R*K+2*c) := by
    intro t l T walk
    have lower := walk.range.2
    have cap : ‖T‖ ≤ R * (K * exp (c*(t-l+2))) := by
      apply read _ _ (by positivity)
      intro i hi j hj
      have long := ((Walk.idle _ _ hi.1.le).append walk).append (Walk.idle _ _ hj.1.le)
      have ge := long.range.2
      refine (walk_read (fixed_rank k a) hh long).trans <| (b _ (sub_nonneg.mpr ge)).trans ?_
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [hi.2,hj.2]) cp.le)) hK.le
    refine cap.trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp (R*K))) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,charge]
    congr 1
    ring
  obtain ⟨N,_,_,bo⟩ := env.invariant
  refine commonGrowth_iff.mpr ⟨N,fun t ht x => ?_,fun t ht x => ?_⟩
  · simpa [charge] using bo _ _ _ (Walk.idle _ _ ht) x
  · simpa [charge] using bo _ _ _ (Walk.active _ _ ht) x

end Pricing
