module

public import Analysis46.Averages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {β x c : ℝ} {g q : ℝ → ℝ} {b : Bool}

theorem obs_add (v : Valid b L) (cg : Test g) (cq : Test q) (x : ℝ) :
    average L (fun t => g t+q t) x = average L g x + average L q x := by
  rw [average,average,average,← add_div,← (obs_sum v cg x).tsum_add (obs_sum v cq x)]
  simp only [obsTerm,mul_add]

theorem mean_add (cg : Test g) (cq : Test q) (β : ℝ) :
    mean β (fun t => g t+q t) = mean β g + mean β q := by
  simp only [mean,mul_add,integral_add (test_int cg) (test_int cq)]

theorem obs_mul (L : ℕ → Block) (g : ℝ → ℝ) (c x : ℝ) :
    average L (fun t => c*g t) x = c*average L g x := by
  rw [average,average,← mul_div_assoc,← tsum_mul_left]
  exact congrArg (· / x) (tsum_congr (fun _ => by unfold obsTerm;ring))

theorem mean_mul (g : ℝ → ℝ) (c β : ℝ) : mean β (fun t => c*g t) = c*mean β g := by
  simp only [mean, mul_left_comm (chart _) c _,integral_const_mul]
  ring

theorem mean_const (c β : ℝ) : mean β (fun _ => c) = c*β := by
  rw [mean,integral_mul_const,chart_integral]
  have := pi_pos
  field_simp

theorem Matches.add (v : Valid b L) (a : Matches L β g) (d : Matches L β q) :
    Matches L β (fun t => g t + q t) := by
  refine ⟨a.1.add d.1,?_⟩
  rw [mean_add a.1 d.1]
  exact (a.2.add d.2).congr fun x => (obs_add v a.1 d.1 x).symm

theorem Matches.mul (a : Matches L β g) (c : ℝ) : Matches L β (fun t => c*g t) := by
  refine ⟨continuousOn_const.mul a.1,?_⟩
  rw [mean_mul]
  exact (a.2.const_mul c).congr fun x => (obs_mul _ _ _ x).symm

theorem Matches.congr (v : Valid b L) (hb : 0 ≤ β) (a : Matches L β g)
    (e : ∀ x ∈ unitRange, q x = g x) : Matches L β q := by
  have c : Test q := a.1.congr e
  refine ⟨c,?_⟩
  rw [le_antisymm (mean_mono hb c a.1 fun _ h => (e _ h).le)
    (mean_mono hb a.1 c fun _ h => (e _ h).ge)]
  apply a.2.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact le_antisymm (obs_mono v a.1 c hx fun _ h => (e _ h).ge)
    (obs_mono v c a.1 hx fun _ h => (e _ h).le)

theorem match_closure (v : Valid b L) (hb : 0 ≤ β) (one : Matches L β (fun _ => 1))
    (h : Test g) (close : ∀ ε > (0:ℝ), ∃ q, Matches L β q ∧
      ∀ y ∈ unitRange, |q y-g y| ≤ ε) : Matches L β g := by
  refine ⟨h,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro d hd
    have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), d + ε*β < mean β g + -ε*β :=
      eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa))
    obtain ⟨ε,pos,bd⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and ev).exists
    obtain ⟨q,m,e⟩ := close ε pos
    have neg : Matches L β (fun _ => -ε) := by simpa using one.mul (-ε)
    have a := mean_mono hb (show Test (fun y => g y + -ε) from h.add neg.1) m.1 (fun y hy => by linarith [(abs_le.mp (e y hy)).1])
    rw [mean_add h neg.1,mean_const] at a
    have sub := Matches.add v m neg
    have le : d < mean β (fun y => q y + -ε) := by
      rw [mean_add m.1 neg.1,mean_const]; linarith
    filter_upwards [sub.2.eventually (lt_mem_nhds le),eventually_gt_atTop (0:ℝ)] with x hx xp
    exact hx.trans_le (obs_mono v sub.1 h xp fun y hy => by linarith [(abs_le.mp (e y hy)).2])
  intro d hd
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), mean β g + ε*β < d + -ε*β :=
    eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa))
  obtain ⟨ε,pos,bd⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and ev).exists
  obtain ⟨q,m,e⟩ := close ε pos
  have plus : Matches L β (fun _ => ε) := by simpa using one.mul ε
  have a := mean_mono hb m.1 (show Test (fun y => g y + ε) from h.add plus.1) (fun y hy => by linarith [(abs_le.mp (e y hy)).2])
  rw [mean_add h plus.1,mean_const] at a
  have sub := Matches.add v m plus
  have le : mean β (fun y => q y + ε) < d := by
    rw [mean_add m.1 plus.1,mean_const]; linarith
  filter_upwards [sub.2.eventually (gt_mem_nhds le),eventually_gt_atTop (0:ℝ)] with x hx xp
  exact lt_of_le_of_lt (obs_mono v h sub.1 xp fun y hy => by linarith [(abs_le.mp (e y hy)).1]) hx

end Pricing
