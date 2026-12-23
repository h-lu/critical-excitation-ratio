module

public import Analysis46.FiniteLists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

/-- Definition 4.2 with ordinary finite sets of deletions and multisets of insertions.
The multiset formulation records the multiplicity of every inserted zero. -/
def FamilyZero (F : ℂ → ℂ) : Prop :=
  ∃ (a b : ℝ) (T : Finset ℂ) (W : Multiset ℂ),
    1 < a ∧ 0 ≤ b ∧ 2 ≤ a+b ∧ a ∈ Set.range Rat.cast ∧ b ∈ Set.range Rat.cast ∧
    AllowedDeletions b T ∧ T.card ≤ W.card ∧ (W.map conj = W ∧ ∀ z ∈ W, RationalPole z) ∧
    Differentiable ℂ F ∧ ∀ z, F z * ∏ x ∈ T, (1+x*z) =
      Complex.exp (a*z) * (Complex.cosh (1+b*z)/Complex.cosh 1) *
        (W.map (fun x => 1+x*z)).prod

theorem family_zero_iff {F : ℂ → ℂ} :
    FamilyZero F ↔ ∃ a b E L, RationalData a b E L ∧ IsTrial a b E L F := by
  constructor
  · rintro ⟨a,b,T,W,ha,hb,ht,ra,rb,d,n,g,diff,eq⟩
    obtain ⟨E,e,rfl⟩ := (allowed_iff hb).mp d
    obtain ⟨L,rfl,rl⟩ := spread_iff.mp g
    obtain ⟨card,q⟩ := erase_card_prod hb e
    rw [card,spread_card] at n
    let dat : Data a b E L := ⟨ha,hb,ht,e,n,fun w hw => (rl w hw).1⟩
    refine ⟨a,b,E,L,dat.rational ra rb rl,diff,fun z => ?_⟩
    have id := eq z
    rw [q,spread_prod] at id
    exact id
  rintro ⟨a,b,E,L,rat,diff,eq⟩
  obtain ⟨ha,hb,ht,e,n,ra,rb,w⟩ := rat
  obtain ⟨card,q⟩ := erase_card_prod hb e
  have good (x : Block) (hx : x ∈ L) : RationalBlock x :=
    ⟨⟨(w x hx).1,(w x hx).2.1⟩,(w x hx).2.2⟩
  refine ⟨a,b,erasures b E,spread L,ha,hb,ht,ra,rb,(allowed_iff hb).mpr ⟨E,e,rfl⟩,?_,
    spread_iff.mpr ⟨L,rfl,good⟩,diff,fun z => ?_⟩
  · rw [card,spread_card]
    exact n
  rw [q,spread_prod]
  exact eq z

def literalTrials : Set ℝ :=
  {x | ∃ F h, FamilyZero F ∧ Inverse F h ∧ ∃ l : ℕ, 1 ≤ l ∧
    x = Real.log (1 + (l : ℝ) * S h l) / l}

theorem literal_trials : literalTrials = trials := by
  ext x
  constructor
  · rintro ⟨F,h,g,t,r⟩
    obtain ⟨a,b,E,L,d,ok⟩ := family_zero_iff.mp g
    exact ⟨a,b,E,L,F,h,d,ok,(ok.formula_iff d.data).mpr t,r⟩
  rintro ⟨a,b,E,L,F,h,d,ok,t,r⟩
  exact ⟨F,h,family_zero_iff.mpr ⟨a,b,E,L,d,ok⟩,(ok.formula_iff d.data).mp t,r⟩

theorem literal_formula : IsGLB literalTrials starPrice := by
  rw [literal_trials]
  exact star_glb

theorem family_cost_glb :
    IsGLB {x | ∃ F h, FamilyZero F ∧ Inverse F h ∧ x = cost h} starPrice := by
  constructor
  · rintro _ ⟨F,h,t,r,rfl⟩
    by_contra! gt
    obtain ⟨l,hl,q⟩ := (cost_lt_iff r.1).mp gt
    exact q.not_ge (literal_formula.1 ⟨F,h,t,r,l,hl,rfl⟩)
  intro x low
  apply literal_formula.2
  rintro _ ⟨F,h,t,r,l,hl,rfl⟩
  exact le_trans (low ⟨F,h,t,r,rfl⟩) (cost_le_quote r.1 (by exact_mod_cast hl : (0:ℝ) < l))

end Pricing
