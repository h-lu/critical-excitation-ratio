module

public import Analysis46.ZeroModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a b c α β s r : ℝ}

structure Radii (b α c : ℝ) : Prop where
  model_nonneg : 0 ≤ b
  pos : 0 < α
  gap : α < c
  small : c < 1

def Suitable (L : ℕ → Block) (a b α c K s r : ℝ) : Prop :=
  Data a b (eraseSet b α r) (additions L c s r) ∧
    ∀ z : ℂ, z.re = 0 → ‖exchange a b L α c s r z‖ ≤ K

theorem Decays.radii (g : Decays a β L) :
    ∃ b α c, Radii b α c ∧ 2 ≤ a+b ∧ (0 < b → 2*b/π < 2*β/π) ∧
      ∀ᶠ r in rightZero, Separated L (model b) α c r := by
  rcases le_or_gt 2 a with h|h
  · refine ⟨0,1/2,3/4,⟨le_rfl,by norm_num,by norm_num,by norm_num⟩,by simpa,by simp,?_⟩
    exact right_pos.mono fun r hr => separate_zero g.valid (by norm_num) (by norm_num) hr
  let b := 2-a
  have bp := sub_pos.mpr h
  have gap : 2*b/π < 2*β/π := by
    apply div_lt_div_of_pos_right _ pi_pos
    unfold b
    linarith [g.large]
  have p : 0 < 2*b/π := div_pos (by unfold b; positivity) pi_pos
  have q := p.trans gap
  obtain ⟨α,al,ah⟩ := exists_between ((div_lt_one q).mpr gap)
  obtain ⟨c,ac,cl⟩ := exists_between ah
  have u := (div_pos p q).trans al
  exact ⟨b,α,c,⟨bp.le,u,ac,cl⟩,by unfold b; linarith,fun _ => gap,
    separate g.density (model_density bp.le) q u ac ((div_lt_iff₀ q).mp al)⟩

theorem Decays.suitable (g : Decays a β L) (p : Radii b α c) (tot : 2 ≤ a+b)
    (gap : 0 < b → 2*b/π < 2*β/π)
    (sep : ∀ᶠ r in rightZero, Separated L (model b) α c r) :
    ∃ K : ℝ, ∀ s > (0:ℝ), ∀ᶠ r in rightZero, Suitable L a b α c K s r := by
  obtain ⟨K,bd⟩ := g.regular.bounded
  refine ⟨max K Q,fun s hs => ?_⟩
  have inside : ∀ᶠ r in rightZero, Separated L (model b) α c r → 0 < b →
      ∀ z : ℂ, z.re = 0 → 1 ≤ r*‖z‖ →
        ‖retained (model b) (α*r) 0 z‖ ≤ ‖retained L r (s*r) z‖ := by
    by_cases h : 0 < b
    · filter_upwards [inner_compare g.valid g.density h p.pos (p.gap.trans p.small).le (gap h) hs]
        with r e using fun t _ => e t.1
    exact Eventually.of_forall fun _ _ h' => (h h').elim
  filter_upwards [right_pos,sep,inside] with r hr t e
  have ok := exchange_data g.valid g.exponent p.model_nonneg tot p.pos hs hr t
  have out (z : ℂ) (hz : z.re = 0) (l : r*‖z‖ ≤ 1) :
      ‖exchange a b L α c s r z‖ ≤ max K Q :=
    (exchange_outer g.valid p.pos p.gap p.small hs hr t ok hz l).trans
      ((bd z hz.ge).trans (le_max_left ..))
  refine ⟨ok,fun z hz => ?_⟩
  rcases le_total (r*‖z‖) 1 with l|l
  · exact out z hz l
  rcases p.model_nonneg.eq_or_lt with eb|bp
  · subst b
    exact (exchange_zero g.valid p.pos hs hr ok hz l).trans (out _ (line_re ..)
      (by rw [line_zero_norm,abs_of_pos (by positivity),mul_inv_cancel₀ hr.ne']))
  exact (exchange_inner g.valid hr hs ok hz (e t bp z hz l)).trans (le_max_right ..)

theorem Decays.sequence (g : Decays a β L) :
    ∃ (b α c K : ℝ) (r : ℕ → ℝ), Radii b α c ∧ Tendsto r atTop rightZero ∧
      ∀ n, Suitable L a b α c K (d n) (r n) := by
  obtain ⟨b,α,c,p,tot,gap,sep⟩ := g.radii
  obtain ⟨K,su⟩ := g.suitable p tot gap sep
  choose r ok using fun n => ((su (d n) (d_pos n)).and
    (right_pos.and (right_zero.eventually (gt_mem_nhds (d_pos n))))).exists
  exact ⟨b,α,c,K,r,p,tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun n => (ok n).2.1.le) (fun n => (ok n).2.2.le) d_zero,
      Eventually.of_forall fun n => (ok n).2.1⟩,fun n => (ok n).1⟩

end Pricing
