module

public import Analysis46.Precompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric
variable {D : ℕ → ℕ} {k : ∀ i, Gain (D i)} {c : ℕ → ℝ} {f : ℂ → ℂ}

theorem open_ne_inside {m : ℕ} {z : ℂ} (hz : ‖z‖ < ((m+1:ℕ):ℝ)) :
    (1 - z / ((m+1:ℕ):ℂ)) ^ (m+1) ≠ 0 := by
  apply pow_ne_zero
  intro e
  have hn : ((m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have eq := (div_eq_one_iff_eq hn).mp (sub_eq_zero.mp e).symm
  rw [eq,Complex.norm_natCast] at hz
  exact (lt_irrefl _) hz

theorem Growth.normalizer {m : ℕ} {row : Gain m} {u : ℝ}
    (h : Growth row u 0) (hm : 0 < m) : quotient row 1 ≠ 0 := by
  obtain ⟨N,_,flow⟩ := Excitation.commonGrowth_iff.mp (growth_zero.mp h)
  have lt : ‖(1:ℂ)‖ < ((m+1:ℕ):ℝ) := by
    rw [norm_one]
    exact_mod_cast Nat.succ_lt_succ hm
  exact div_ne_zero (delta_ne flow (show 0 < (1:ℂ).re from zero_lt_one)) (open_ne_inside lt)

theorem LocalLimit.iff_disks (hd : Tendsto D atTop atTop) :
    LocalLimit D k f ↔ DiskLimit D k f := by
  constructor
  · intro l R _
    exact ⟨dimension_large hd R,
      tendstoLocallyUniformly_iff_forall_isCompact.mp l.1 _ (isCompact_closedBall ..)⟩
  intro l
  constructor
  · apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    obtain ⟨R,sub⟩ := hK.isBounded.subset_closedBall 0
    exact (l (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right ..))).2.mono
      (sub.trans (closedBall_subset_closedBall (le_max_left ..)))
  intro K hK
  obtain ⟨R,sub⟩ := hK.isBounded.subset_closedBall 0
  filter_upwards [dimension_large hd R] with i hi
  exact fun _ hz => open_ne_inside ((mem_closedBall_zero_iff.mp (sub hz)).trans_lt hi)

theorem local_iff (hd : Tendsto D atTop atTop) :
    LocalLimit D k f ↔ TendstoLocallyUniformly (fun i => normalized (k i)) f atTop := by
  refine ⟨And.left,fun l => (LocalLimit.iff_disks hd).mpr fun R _ =>
    ⟨dimension_large hd _,tendstoLocallyUniformly_iff_forall_isCompact.mp l _ (isCompact_closedBall ..)⟩⟩

theorem tail_rows (hd : Tendsto D atTop atTop) (hg : ∀ᶠ i in atTop, Growth (k i) (c i) 0)
    (l : DiskLimit D k f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, 0 < D (φ i) ∧ Growth (k (φ i)) (c (φ i)) 0 ∧
      quotient (k (φ i)) 1 ≠ 0) ∧ LocalLimit (D ∘ φ) (fun i => k (φ i)) f := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hd.eventually (eventually_gt_atTop 0)).and hg)
  let φ : ℕ → ℕ := fun i => i+N
  have mono : StrictMono φ := fun _ _ h => Nat.add_lt_add_right h _
  refine ⟨φ,mono,fun i => ?_,
    (LocalLimit.iff_disks (hd.comp mono.tendsto_atTop)).mpr (l.subseq mono)⟩
  obtain ⟨a,b⟩ := hN (φ i) (Nat.le_add_left ..)
  exact ⟨a,b,b.normalizer a⟩

end Pricing
