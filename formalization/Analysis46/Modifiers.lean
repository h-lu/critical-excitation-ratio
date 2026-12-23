module

public import Analysis46.LinearFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {ι : Type} {p : Filter ι} {u : ι → ℂ} {ξ z : ℂ} {q : Bool}

theorem inv_straight_control (hu : Tendsto u p (𝓝 ξ)) (hp : 0 < ξ.re) :
    Controlled p (fun i z => (straight (u i) z)⁻¹) (fun z => (straight ξ z)⁻¹) := by
  have c := straight_control hu
  have n : ξ ≠ 0 := by intro e; simp [e] at hp
  have np : 0 < ξ⁻¹.re := by rw [Complex.inv_re]; exact div_pos hp (Complex.normSq_pos.mpr n)
  have pos : ∀ᶠ i in p, 0 < (u i).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hu).eventually (lt_mem_nhds hp)
  let C (w : ℂ) := 1/w.re + ‖w‖⁻¹ * (w⁻¹.re)⁻¹
  have hc : ContinuousAt C ξ := by
    have := norm_ne_zero_iff.mpr n
    have := hp.ne'
    have := np.ne'
    unfold C
    fun_prop
  refine ⟨c.origin.inv,?_,⟨|C ξ|+1, by positivity,?_⟩,
    fun z hz => (c.point z hz).inv₀ (div_ne_zero (factor_ne_half hp hz) (one_plus_ne hz))⟩
  · filter_upwards [pos,c.continuous] with i h cont
    exact cont.inv₀ (fun _ hz => div_ne_zero (factor_ne_half h hz) (one_plus_ne hz))
  filter_upwards [pos,(hc.tendsto.comp hu).eventually (gt_mem_nhds (lt_add_one _))] with i h le
  exact fun z hz => (inv_straight_bound h hz).trans
    (le.le.trans (add_le_add_left (le_abs_self _) _))

def incoming (w : Block) (z : ℂ) := (1 + z) ^ mult w / factor w z
def outgoing (w : Block) (z : ℂ) := factor w z / (1 + z) ^ mult w

theorem incoming_control (hu : Tendsto u p (𝓝 ξ)) (hp : 0 < ξ.re) (q : Bool) :
    Controlled p (fun i => incoming (u i,q)) (incoming (ξ,q)) := by
  have c := inv_straight_control hu hp
  have hc := inv_straight_control (continuous_star.continuousAt.tendsto.comp hu)
    (show 0 < (star ξ).re from hp)
  cases q
  · convert c using 1 <;> funext <;> simp [incoming,mult,factor,straight,inv_div]
  · convert c.mul hc using 1 <;> funext <;> simp [incoming,mult,factor,straight,inv_div,sq,
      div_mul_div_comm]

theorem outgoing_control (hu : Tendsto u p (𝓝 ξ)) (q : Bool) :
    Controlled p (fun i => outgoing (u i,q)) (outgoing (ξ,q)) := by
  have c := straight_control hu
  have hc := straight_control (continuous_star.continuousAt.tendsto.comp hu)
  cases q
  · convert c using 1 <;> funext <;> simp [outgoing,mult,factor,straight]
  · convert c.mul hc using 1 <;> funext <;> simp [outgoing,mult,factor,straight,sq,div_mul_div_comm]

def insertions (L : List Block) (z : ℂ) := (1+z)^weight L / added L z
def deletions (E : Finset ℕ) (μ : ℕ → ℂ) (z : ℂ) := removed E μ z / (1+z)^(2 * E.card)

@[simp] theorem insertions_nil : insertions [] = (fun _ => 1) := by
  funext; simp [insertions]

theorem insertions_cons (w : Block) (L : List Block) :
    insertions (w::L) = fun z => incoming w z * insertions L z := by
  funext
  simp [insertions,incoming,pow_add,div_mul_div_comm]

theorem insertion_control {L : List Block} (h : ∀ w ∈ L, Positive w) :
    Controlled p (fun _ => insertions L) (insertions L) := by
  induction L with
  | nil => rw [insertions_nil]; exact Controlled.one p
  | cons w L ih =>
    rw [insertions_cons]
    simp only [List.forall_mem_cons] at h
    exact (incoming_control tendsto_const_nhds h.1.1 w.2).mul (ih h.2)

theorem deletion_control (E : Finset ℕ) {μ : ι → ℕ → ℂ} {ν : ℕ → ℂ}
    (h : ∀ j ∈ E, Tendsto (fun i => μ i j) p (𝓝 (ν j))) :
    Controlled p (fun i => deletions E (μ i)) (deletions E ν) := by
  have eq (w : ℕ → ℂ) : deletions E w =
      fun z => ∏ j ∈ E, outgoing (w j,true) z := by
    funext z
    simp [outgoing,deletions,removed,Finset.prod_div_distrib,mult,pow_mul]
  simp only [eq]
  exact Controlled.prod E (fun j hj => outgoing_control (h j hj) true)

theorem Controlled.regular_const {U : ℂ → ℂ}
    (c : Controlled (atTop : Filter ℕ) (fun _ => U) U) : Regular U :=
  c.regular.exists.choose_spec

end Pricing
