module

public import Analysis46.Budget
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {h u r f : ℝ → ℝ} {s t l m M c : ℝ}

theorem Window.abs_le_loss (w : Window u s t)
    (le : ∀ i ∈ Icc s t, |f i| ≤ u i * M) :
    |∫ i in s..t, f i| ≤ (∫ i in s..t, u i) * M := by
  rw [← Real.norm_eq_abs, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.norm_integral_le_of_norm_le w.le _ (w.int.mul_const M)
  apply ae_of_all
  intro i hi
  rw [Real.norm_eq_abs]
  exact le _ (Ioc_subset_Icc_self hi)

theorem Window.split_loss (w : Window u s t) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (le : (∫ i in s..t, u i) ≤ l + m) :
    ∃ c ∈ Icc s t, (∫ i in s..c, u i) ≤ l ∧ (∫ i in c..t, u i) ≤ m := by
  rcases le_total (∫ i in s..t, u i) l with small | big
  · exact ⟨t,right_mem_Icc.mpr w.le,small, by simpa using hm⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' w.int left_mem_uIcc
  rw [uIcc_of_le w.le] at hc
  obtain ⟨c, member, eq⟩ := intermediate_value_Icc w.le hc (show l ∈ Icc _ _ from
    ⟨by simpa using hl, big⟩)
  refine ⟨c, member, eq.le, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (w.left member).int
    (w.sub member.1 member.2 le_rfl).int] at le
  exact le_of_add_le_add_left (eq ▸ le : l + (∫ i in c..t, u i) ≤ l + m)

theorem Response.restart (hr : Response h u s t r) (w : Window u s t) (hh : Kernel h)
    (hc : c ∈ Icc s t) :
    let tail := w.sub hc.1 hc.2 le_rfl
    let init := hh.history c t s + ∫ i in s..c, (u i * r i) • hh.history c t i
    Reacts h u c t (tail.extend init) r := by
  dsimp only
  refine ⟨hr.1.mono (Icc_subset_Icc hc.1 le_rfl), fun x hx => ?_⟩
  have xi : x ∈ Icc s t := ⟨hc.1.trans hx.1,hx.2⟩
  have int := (w.left xi).integrates hh (hr.left xi).1
  have sub {a b} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ x) : uIcc a b ⊆ uIcc s x := by
    rw [uIcc_of_le hab,uIcc_of_le xi.1]; exact Icc_subset_Icc ha hb
  let ev := ContinuousMap.evalCLM ℝ (M := ℝ) (⟨x,hx⟩ : Icc c t)
  have uf := ((w.left hc).int.mul_continuousOn
    ((hr.left hc).1.mono (uIcc_of_le hc.1).subset)).smul_continuousOn
      (hh.history c t).continuous.continuousOn
  rw [hr.2 x xi, ← intervalIntegral.integral_add_adjacent_intervals
      (int.mono_set (sub le_rfl hc.1 hx.1)) (int.mono_set (sub hc.1 hx.1 le_rfl)),
    Window.extend_eq _ _ hx, ContinuousMap.add_apply, hh.history_val _ xi.1, ← add_assoc]
  congr 2
  refine Eq.trans ?_ (ev.intervalIntegral_comp_comm uf)
  apply intervalIntegral.integral_congr
  intro i hi
  rw [uIcc_of_le hc.1] at hi
  change _ = u i * r i * hh.history c t i ⟨x,hx⟩
  rw [hh.history_val _ (hi.2.trans hx.1)]
  ring

theorem S_split (hh : Kernel h) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    S h (l+m) ≤ (1 + l * S h l) * S h m := by
  apply S_le hh (add_nonneg hl hm)
  intro s t u r w hr le
  obtain ⟨c,hc,lc,mc⟩ := w.split_loss hl hm le
  let tail := w.sub hc.1 hc.2 le_rfl
  let head := w.left hc
  obtain ⟨T,eq⟩ := tail.read hh
  have uf := (head.int.mul_continuousOn
    ((hr.left hc).1.mono (uIcc_of_le hc.1).subset)).smul_continuousOn
      (hh.history c t).continuous.continuousOn
  rw [← eq _ _ (hr.restart w hh hc), map_add, ← T.intervalIntegral_comp_comm uf]
  have test {v} (hp : 0 ≤ v) (hv : v ≤ c) := tail.read_le hh T eq mc hp hv
  have lhs := test w.start hc.1
  have rhs := head.abs_le_loss (M := S h l * S h m)
    (f := fun i => T ((u i * r i) • hh.history c t i)) (by
      intro i hi
      rw [map_smul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (head.level hi),mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (test (w.start.trans hi.1) hi.2)
        (abs_nonneg _) (S_nonneg hh hl)) (head.level hi)
      exact ((hr.left hc).left hi).le_S (head.left hi) hh ((head.loss hi).trans lc))
  refine (abs_add_le _ _).trans ((add_le_add lhs <| rhs.trans <|
    mul_le_mul_of_nonneg_right lc (mul_nonneg (S_nonneg hh hl) (S_nonneg hh hm))).trans_eq ?_)
  ring

end Pricing
