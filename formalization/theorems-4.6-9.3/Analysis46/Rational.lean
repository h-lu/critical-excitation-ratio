module

public import Analysis46.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

theorem upper_rat (x : ℝ) : ∃ u : ℕ → ℝ,
    Tendsto u atTop (𝓝 x) ∧ ∀ n, x ≤ u n ∧ u n ∈ Set.range Rat.cast := by
  have e (n : ℕ) := exists_rat_btwn
    (show x < x + 1/(n+1:ℝ) by exact lt_add_of_pos_right _ (by positivity))
  choose r hr using e
  refine ⟨fun n => r n,?_,fun n => ⟨(hr n).1.le,r n,rfl⟩⟩
  have hi : Tendsto (fun n : ℕ => x + 1/(n+1:ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => (hr n).1.le) (fun n => (hr n).2.le)

theorem precise_rat (x : ℝ) : ∃ u : ℕ → ℝ,
    Tendsto u atTop (𝓝 x) ∧ ∀ n, x ≤ u n ∧ u n ∈ Set.range Rat.cast ∧ (x = 0 → u n = 0) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => 0,tendsto_const_nhds,fun _ => ⟨le_rfl,⟨0,by simp⟩,fun _ => rfl⟩⟩
  obtain ⟨u,hu,h⟩ := upper_rat x
  exact ⟨u,hu,fun n => ⟨(h n).1,(h n).2,fun e => (hx e).elim⟩⟩

theorem Positive.approx {w : Block} (h : Positive w) : ∃ u : ℕ → ℂ,
    Tendsto u atTop (𝓝 w.1) ∧ ∀ n, RationalBlock (u n,w.2) := by
  obtain ⟨x,hx,h1⟩ := upper_rat w.1.re
  obtain ⟨y,hy,h2⟩ := precise_rat w.1.im
  refine ⟨fun n => (x n:ℂ) + y n * Complex.I,?_,fun n => ?_⟩
  · simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hx).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hy).mul_const Complex.I))
  have bp := h.1.trans_le (h1 n).1
  have hi := fun he => (h2 n).2.2 (h.2 he)
  simpa [RationalBlock,Positive,Exact] using And.intro (And.intro bp hi)
    (And.intro (h1 n).2 (h2 n).2.1)

theorem approximate_insertions {L : List Block} (hl : ∀ w ∈ L, Positive w) :
    ∃ F : ℕ → List Block, Controlled atTop (fun n => insertions (F n)) (insertions L) ∧
      ∀ n, weight (F n) = weight L ∧ ∀ w ∈ F n, RationalBlock w := by
  induction L with
  | nil =>
    refine ⟨fun _ => [],insertion_control hl,?_⟩
    simp
  | cons w L ih =>
    simp only [List.forall_mem_cons] at hl
    obtain ⟨u,hu,rat⟩ := hl.1.approx
    obtain ⟨F,c,hF⟩ := ih hl.2
    refine ⟨fun n => (u n,w.2) :: F n,?_,fun n => ?_⟩
    · simp only [insertions_cons]
      exact (incoming_control hu hl.1.1 w.2).mul c
    simp only [weight_cons,List.forall_mem_cons,(hF n).1]
    exact ⟨rfl,rat n,(hF n).2⟩

theorem Data.approx {a b : ℝ} {E : Finset ℕ} {L : List Block} (h : Data a b E L) :
    ∃ (u v : ℕ → ℝ) (F : ℕ → List Block),
      Controlled atTop (fun i => source (u i) (v i) E (F i)) (source a b E L) ∧
      ∀ n, RationalData (u n) (v n) E (F n) := by
  obtain ⟨u,hu,ru⟩ := upper_rat a
  obtain ⟨v,hv,rv⟩ := precise_rat b
  obtain ⟨F,c,hF⟩ := approximate_insertions h.poles
  have ok (n : ℕ) : Data (u n) (v n) E (F n) := by
    refine ⟨h.large.trans_le (ru n).1,h.pos.trans (rv n).1,
      h.total.trans (add_le_add (ru n).1 (rv n).1),?_,?_,fun w hw => ((hF n).2 w hw).1⟩
    · exact fun eq => h.empty (le_antisymm ((rv n).1.trans_eq eq) h.pos)
    rw [(hF n).1]
    exact h.size
  exact ⟨u,v,F,h.control hu hv (Eventually.of_forall fun n => ⟨ok n,(hF n).1⟩) c,
    fun n => (ok n).rational (ru n).2 (rv n).2.1 (hF n).2⟩

end Pricing
