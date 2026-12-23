module

public import Analysis46.Delete
public import Analysis46.Margin
public import Excitation.Reconstruct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Polynomial Excitation
variable {m : ℕ} {a b : ℝ} {E : Finset ℕ} {L : List Block} {P : ℂ[X]} {z : ℂ}

theorem Prepared.place (p : Prepared a b E L m P) :
    ∃ k : Gain m, Hurwitz (d m) k ∧ ∀ z : ℂ, z ≠ 0 → denom (d m) k z = flipPoly (m+1) P z := by
  let R := P.comp (lin (d m))
  have deg : R.natDegree = m+1 := by unfold R; rw [natDegree_comp,p.1.deg,deg_lin,mul_one]
  have mon : R.Monic := p.1.monic.comp (mon_lin _) (by simp)
  have real : R.map conj = R := by
    unfold R
    rw [Polynomial.map_comp,p.1.real,map_lin,Complex.conj_ofReal]
  obtain ⟨k,eq⟩ := realize_monic deg.le real (by rw [← deg]; exact mon.coeff_natDegree)
  refine ⟨k,fun x hx => ?_,fun x hx => ?_⟩
  · change (characteristic (-k)).eval x = 0 at hx
    rw [eq] at hx
    unfold R at hx
    rw [eval_comp,eval_lin] at hx
    by_contra! bad
    exact p.2.1 _ (show 0 ≤ (x+(d m:ℂ)).re by simpa [add_comm] using bad) hx
  rw [denom_characteristic _ _ hx,eq]
  unfold R
  rw [eval_comp,eval_lin,sub_add_cancel]
  rfl

def finiteSource (a b : ℝ) (E : Finset ℕ) (L : List Block) (m : ℕ) (z : ℂ) :=
  let D := excess E L
  base D m a b z * straight (-(d m:ℂ)) z ^ D *
    deletions E (location a b D m) z * insertions L z

theorem Data.finite_control (h : Data a b E L) :
    Controlled atTop (finiteSource a b E L) (source a b E L) := by
  let D := excess E L
  have term : Tendsto (fun m => -(d m:ℂ)) atTop (𝓝 0) := by simpa using d_zeroC.neg
  have add := insertion_control (p := (atTop : Filter ℕ)) h.poles
  have del := deletion_control E (μ := location a b D) (ν := mu b)
    (fun j _ => location_limit a b D j)
  exact (((h.base_control D).mul ((straight_control term).pow D)).mul del).mul add

theorem Prepared.identity (p : Prepared a b E L m P) (h : Data a b E L)
    (big : excess E L ≤ m+1) (nz : z ≠ 0) :
    removed E (location a b (excess E L) m) z * flipPoly (m+1) P z =
      blend (excess E L) m a b z * added L z := by
  have bal := h.balance
  have eq : 2 * E.card + (m+1) = width (excess E L) m + weight L := by unfold width; omega
  rw [← flip_delete E _ nz,← flip_insert L nz,← flip_blend _ _ _ _ nz,
    ← flip_mul,← flip_mul,p.2.2,eq]

theorem open_power (D : ℕ) (big : D ≤ m+1) (z : ℂ) :
    openPower m z = raised D m (-1) z * (1 + -(d m:ℂ)*z)^D := by
  simp only [raised,step,Complex.ofReal_neg,Complex.ofReal_one,one_mul,← pow_add,width,
    Nat.sub_add_cancel big,neg_mul,← sub_eq_add_neg,openPower]

theorem Prepared.finite_eq (p : Prepared a b E L m P) (h : Data a b E L)
    (big : excess E L ≤ m+1) (nz : z ≠ 0) (hz : z ∈ half) :
    finiteSource a b E L m z = openPower m z / flipPoly (m+1) P z := by
  let D := excess E L
  have nb := h.blend_ne D m hz
  have na := added_ne h.poles hz
  have np : flipPoly (m+1) P z ≠ 0 := mul_ne_zero (pow_ne_zero (m+1) nz) (p.2.1 _ (in_half_inv hz))
  unfold finiteSource
  dsimp only
  rw [h.simplify hz,base,open_power _ big,div_eq_div_iff na np]
  have identity := p.identity h big nz
  rw [mul_assoc,identity]
  change raised D m (-1) z / blend D m a b z * _ * (blend D m a b z * _) = _
  field_simp
  exact mul_comm ..

theorem Data.rows (h : Data a b E L) :
    ∀ᶠ m in atTop, ∃ k : Gain m, Hurwitz (d m) k ∧
      ∀ z ∈ half, z ≠ 0 → (quotient k z)⁻¹ = finiteSource a b E L m z := by
  filter_upwards [h.prepare,eventually_ge_atTop (excess E L)] with m poly big
  obtain ⟨P,p⟩ := poly
  obtain ⟨k,hk,eq⟩ := p.place
  refine ⟨k,hk,fun z hz nz => ?_⟩
  rw [p.finite_eq h (by omega) nz hz,quotient_eq,eq z nz,inv_div]

end Pricing
