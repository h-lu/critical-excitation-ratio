module

public import Analysis46.Twin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {a b : ℝ} {E : Finset ℕ} {L : List Block} {z : ℂ} {h : ℝ → ℝ}

/-- Equation (4.4) on the right half-plane, where no deletion factor vanishes. -/
def trial (a b : ℝ) (E : Finset ℕ) (L : List Block) (z : ℂ) : ℂ :=
  Complex.exp (a * z) * (Complex.cosh (1 + b * z) / Complex.cosh 1) *
    (L.map fun w => factor w z).prod / ∏ j ∈ E, factor (mu b j, true) z

def excess (E : Finset ℕ) (L : List Block) := weight L - 2 * E.card

def source (a b : ℝ) (E : Finset ℕ) (L : List Block) (z : ℂ) :=
  (twin a b z)⁻¹ * straight 0 z ^ excess E L * deletions E (mu b) z * insertions L z

theorem Data.balance (d : Data a b E L) : excess E L + 2 * E.card = weight L :=
  Nat.sub_add_cancel d.size

theorem Data.simplify (d : Data a b E L) (hz : z ∈ half) (u x : ℂ) (μ : ℕ → ℂ) :
    x * straight u z ^ excess E L * deletions E μ z * insertions L z =
      x * (1 + u*z) ^ excess E L * removed E μ z / added L z := by
  unfold straight deletions insertions
  rw [← d.balance,pow_add,div_pow]
  have := Excitation.one_plus_ne hz
  have := added_ne d.poles hz
  field_simp

theorem trial_eq (a b : ℝ) (E : Finset ℕ) (L : List Block) (z : ℂ) :
    trial a b E L z = twin a b z * added L z / removed E (mu b) z := by
  rw [twin_cosh]
  rfl

theorem Data.source_eq (d : Data a b E L) (hz : z ∈ half) :
    source a b E L z = (trial a b E L z)⁻¹ := by
  rw [source,d.simplify hz,trial_eq]
  simp only [zero_mul,add_zero,one_pow,mul_one,inv_inv,div_eq_mul_inv,mul_inv]
  ring

theorem Data.trial_ne (d : Data a b E L) (hz : z ∈ half) : trial a b E L z ≠ 0 := by
  rw [trial_eq]
  exact div_ne_zero (mul_ne_zero (twin_ne d.pos hz) (added_ne d.poles hz)) (d.removed_ne hz)

theorem Data.source_ne (d : Data a b E L) (hz : z ∈ half) : source a b E L z ≠ 0 := by
  rw [d.source_eq hz]
  exact inv_ne_zero (d.trial_ne hz)

theorem Data.tracks (d : Data a b E L) :
    Tracks (source a b E L) h ↔ Inverse (trial a b E L) h := by
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [d.source_eq (in_half_inv (show 0 ≤ z.re from hz.le))]

theorem mu_continuous (j : ℕ) : Continuous (fun b => mu b j) := by
  unfold mu
  fun_prop

theorem Data.control {ι : Type} {p : Filter ι} {u v : ι → ℝ} {F : ι → List Block}
    (d : Data a b E L) (hu : Tendsto u p (𝓝 a)) (hv : Tendsto v p (𝓝 b))
    (ok : ∀ᶠ i in p, Data (u i) (v i) E (F i) ∧ weight (F i) = weight L)
    (ins : Controlled p (fun i => insertions (F i)) (insertions L)) :
    Controlled p (fun i => source (u i) (v i) E (F i)) (source a b E L) := by
  have twinC := twin_control hu hv d.pos (ok.mono fun i hi =>
    ⟨hi.1.pos, le_trans (by norm_num) hi.1.total⟩)
  have plain := (straight_control (p := p) (ξ := 0) tendsto_const_nhds).pow (excess E L)
  have del := deletion_control E (μ := fun i => mu (v i)) (ν := mu b) (p := p)
    (fun j _ => (mu_continuous j).continuousAt.tendsto.comp hv)
  refine (((twinC.mul plain).mul del).mul ins).congr ?_ rfl
  filter_upwards [ok] with i hi
  funext z
  simp only [source,excess,hi.2]

theorem Data.regular (d : Data a b E L) : Regular (source a b E L) :=
  Controlled.regular_const (d.control tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ => ⟨d,rfl⟩) (insertion_control d.poles))

end Pricing
