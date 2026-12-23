module

public import Analysis46.Locations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {a b : ℝ} {E : Finset ℕ} {L : List Block}

def tagged (μ : ℕ → ℂ) (p : ℕ × Bool) : ℂ :=
  if p.2 then μ p.1 else conj (μ p.1)

theorem mu_im (hb : 0 < b) (j : ℕ) : 0 < (mu b j).im := by
  rw [mu,Complex.div_im,Complex.ofReal_im,zero_mul,zero_div,Complex.ofReal_re]
  have im : (1 - Complex.I * π * ((j:ℂ)+1/2)).im = -(π*((j:ℝ)+1/2)) := by
    simp [Complex.mul_im,Complex.mul_re]
  have nz : 1 - Complex.I * π * ((j:ℂ)+1/2) ≠ 0 := by
    intro e
    apply phase_ne j
    rw [phase,e,mul_zero]
  rw [im,mul_neg,neg_div,sub_neg_eq_add,zero_add]
  exact div_pos (by positivity) (Complex.normSq_pos.mpr nz)

theorem mu_inj (hb : 0 < b) : Function.Injective (mu b) := by
  intro i j e
  have nb := Complex.ofReal_ne_zero.mpr hb.ne'
  simp only [mu,div_eq_mul_inv,mul_right_inj' nb,inv_inj,sub_right_inj,
    mul_right_inj' (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr pi_pos.ne')),add_left_inj,Nat.cast_inj] at e
  exact e

theorem tagged_inj (hb : 0 < b) : Function.Injective (tagged (mu b)) := by
  have ne (i j : ℕ) : mu b i ≠ conj (mu b j) := by
    intro e
    have u := mu_im hb i
    rw [e,Complex.conj_im] at u
    linarith [mu_im hb j]
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩
  · simp only [tagged,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,and_true]
    exact fun e => mu_inj hb (by simpa using congrArg conj e)
  · simp [tagged,(ne j i).symm]
  · simp [tagged,ne i j]
  · simp [tagged,(mu_inj hb).eq_iff]

theorem tagged_limit (a b : ℝ) (D : ℕ) (i : ℕ × Bool) :
    Tendsto (fun m => tagged (location a b D m) i) atTop (𝓝 (tagged (mu b) i)) := by
  rcases i with ⟨j,_|_⟩
  · exact continuous_star.continuousAt.tendsto.comp (location_limit a b D j)
  exact location_limit a b D j

theorem Data.distinct (h : Data a b E L) (D : ℕ) :
    ∀ᶠ m in atTop, Set.InjOn (tagged (location a b D m))
      (↑(E ×ˢ (Finset.univ : Finset Bool)) : Set (ℕ × Bool)) := by
  let J := E ×ˢ (Finset.univ : Finset Bool)
  have ev : ∀ᶠ m in atTop, ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      tagged (location a b D m) i ≠ tagged (location a b D m) j := by
    apply J.eventually_all.mpr
    intro i hi
    have hb := h.pos.lt_of_ne (fun e => by simp [J,h.empty e.symm] at hi)
    apply J.eventually_all.mpr
    intro j _
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ e => (e eq).elim
    have sep := ((tagged_limit a b D i).sub (tagged_limit a b D j)).eventually_ne
      (sub_ne_zero.mpr ((tagged_inj hb).ne eq))
    filter_upwards [sep] with m hm
    exact fun _ => sub_ne_zero.mp hm
  filter_upwards [ev] with m hm
  exact fun i hi j hj e => by_contra fun ne => hm i hi j hj ne e

end Pricing
