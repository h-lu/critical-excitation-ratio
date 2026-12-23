module

public import Analysis46.WellPosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped Classical
variable {b : ℝ} {E : Finset ℕ} {T : Finset ℂ} {W : Multiset ℂ} {L : List Block}

/-- The deletion set as an ordinary set of points of the lattice, including conjugates. -/
def erasures (b : ℝ) (E : Finset ℕ) : Finset ℂ :=
  (E ×ˢ (Finset.univ : Finset Bool)).image (tagged (mu b))

def AllowedDeletions (b : ℝ) (T : Finset ℂ) : Prop :=
  ∀ z ∈ T, (0 < b ∧ ∃ j, z = mu b j ∨ z = conj (mu b j)) ∧ conj z ∈ T

theorem mem_erasures {z : ℂ} : z ∈ erasures b E ↔
    ∃ j ∈ E, z = mu b j ∨ z = conj (mu b j) := by
  rw [erasures,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,_|_⟩,h,rfl⟩
    · exact ⟨i,(Finset.mem_product.mp h).1,Or.inr rfl⟩
    exact ⟨i,(Finset.mem_product.mp h).1,Or.inl rfl⟩
  rintro ⟨i,h,rfl|rfl⟩
  · exact ⟨(i,true),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩
  exact ⟨(i,false),Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,rfl⟩

theorem allowed_iff (hb : 0 ≤ b) :
    AllowedDeletions b T ↔ ∃ E, (b = 0 → E = ∅) ∧ T = erasures b E := by
  constructor
  · intro h
    rcases hb.eq_or_lt with rfl|p
    · refine ⟨∅,fun _ => rfl, Finset.ext fun z => ?_⟩
      simp only [mem_erasures,Finset.notMem_empty,false_and,exists_false,iff_false]
      exact fun e => (lt_irrefl _) (h z e).1.1
    let U := T.preimage (mu b) (mu_inj p).injOn
    refine ⟨U,fun e => (p.ne' e).elim,Finset.ext fun z => ?_⟩
    rw [mem_erasures]
    constructor
    · intro hz
      obtain ⟨j,rfl|rfl⟩ := (h _ hz).1.2
      · exact ⟨j,Finset.mem_preimage.mpr hz,Or.inl rfl⟩
      exact ⟨j,Finset.mem_preimage.mpr (by simpa using (h _ hz).2),Or.inr rfl⟩
    rintro ⟨j,hj,rfl|rfl⟩
    · exact Finset.mem_preimage.mp hj
    exact (h _ (Finset.mem_preimage.mp hj)).2
  rintro ⟨U,z,rfl⟩ x hx
  obtain ⟨j,hj,eq⟩ := mem_erasures.mp hx
  refine ⟨⟨hb.lt_of_ne fun e => by simp [z e.symm] at hj, j,eq⟩,mem_erasures.mpr ⟨j,hj,?_⟩⟩
  rcases eq with rfl|rfl
  · exact Or.inr rfl
  exact Or.inl (starRingEnd_self_apply _)

theorem erase_card_prod (hb : 0 ≤ b) (zero : b = 0 → E = ∅) :
    (erasures b E).card = 2 * E.card ∧
    ∀ z : ℂ, ∏ x ∈ erasures b E, (1+x*z) = removed E (mu b) z := by
  rcases hb.eq_or_lt with rfl|p
  · simp [zero rfl,erasures,removed]
  constructor
  · rw [erasures,Finset.card_image_of_injective _ (tagged_inj p)]
    simp [Nat.mul_comm]
  intro z
  rw [erasures,Finset.prod_image (tagged_inj p).injOn,Finset.prod_product]
  simp [removed,tagged,factor,mul_comm]

def RationalPole (x : ℂ) : Prop :=
  0 < x.re ∧ x.re ∈ Set.range Rat.cast ∧ x.im ∈ Set.range Rat.cast

theorem RationalPole.star {x : ℂ} (p : RationalPole x) : RationalPole (conj x) := by
  obtain ⟨a,r,q,e⟩ := p
  exact ⟨a,r,-q,by rw [Rat.cast_neg,e,Complex.conj_im]⟩

theorem spread_card (L : List Block) : (spread L).card = weight L := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rcases w with ⟨x,_|_⟩ <;> simp [spread,mult,ih] <;> omega

theorem spread_iff : (W.map conj = W ∧ ∀ z ∈ W, RationalPole z) ↔
    ∃ L, spread L = W ∧ ∀ w ∈ L, RationalBlock w := by
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨L,e,_,good⟩ := pair_groups W hc
    refine ⟨L,e,fun w hw => ?_⟩
    have p := h _ (e ▸ spread_mem hw)
    exact ⟨⟨p.1,good _ hw⟩,p.2⟩
  rintro ⟨L,rfl,h⟩
  induction L with
  | nil => simp [spread]
  | cons w L ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp h
    obtain ⟨hc,hh⟩ := ih v
    have p : RationalPole w.1 := ⟨u.1.1,u.2⟩
    rcases w with ⟨x,_|_⟩
    · have e := Complex.conj_eq_iff_im.mpr (u.1.2 rfl)
      simpa [spread,hc,e] using (show RationalPole x ∧ ∀ z ∈ spread L, RationalPole z from ⟨p,hh⟩)
    constructor
    · simpa only [spread,ite_true,Multiset.map_cons,starRingEnd_self_apply,hc] using
        Multiset.cons_swap (conj x) x (spread L)
    simpa [spread,p,p.star] using hh

end Pricing
