module

public import Analysis46.ModelPoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {a b : ℝ} {E : Finset ℕ} {L : List Block} {F G : ℂ → ℂ} {h : ℝ → ℝ} {z : ℂ}

/-- Set the deleted blocks to neutral factors, even when the evaluation
point itself is a deleted zero. -/
def leave (b : ℝ) (E : Finset ℕ) (j : ℕ) : Block :=
  if j ∈ E then (0,false) else model b j

theorem leave_valid (hb : 0 ≤ b) (E : Finset ℕ) : Valid true (leave b E) := by
  have v := model_valid hb
  constructor
  · intro j
    unfold leave
    split
    · simp
    exact v.1 j
  apply (summable_congr_atTop ?_).mpr v.2
  filter_upwards [E.finite_toSet.eventually_cofinite_notMem.filter_mono atTop_le_cofinite]
    with j hj
  simp [leave,show j ∉ E from hj]

theorem leave_mul (hb : 0 ≤ b) (E : Finset ℕ) (a : ℝ) (z : ℂ) :
    product a (leave b E) z * removed E (mu b) z = product a (model b) z := by
  let u (j : ℕ) := if j ∈ E then factor (model b j) z else 1
  have p : HasProd u (removed E (mu b) z) := by
    have eq : removed E (mu b) z = ∏ j ∈ E, u j :=
      Finset.prod_congr rfl fun _ hj => (ite_eq_left hj).symm
    rw [eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hj => ite_eq_right hj)
  rw [product,product,mul_assoc,← (((leave_valid hb E).multi z).hasProd.mul p).tprod_eq]
  congr 1
  refine tprod_congr fun j => ?_
  by_cases e : j ∈ E <;> simp [leave,u,e]

theorem twin_product (a : ℝ) (hb : 0 ≤ b) : product a (model b) = twin a b := by
  apply readings_inj ((model_valid hb).entire a) (twin_diff a b)
  exact funext fun n => model_twin a hb (probe_pos n).le

theorem Data.extension (d : Data a b E L) : ∃ F, IsTrial a b E L F := by
  refine ⟨fun z => product a (leave b E) z * added L z,
    ((leave_valid d.pos E).entire a).mul (added_diff L), fun z => ?_⟩
  change product a (leave b E) z * added L z * removed E (mu b) z = _
  rw [mul_right_comm,leave_mul d.pos,twin_product a d.pos,twin_cosh]
  rfl

theorem IsTrial.value (v : IsTrial a b E L F) (d : Data a b E L) (hz : z ∈ half) :
    F z = trial a b E L z :=
  (eq_div_iff (d.removed_ne hz)).mpr (v.2 z)

theorem IsTrial.unique (u : IsTrial a b E L F) (v : IsTrial a b E L G) (d : Data a b E L) :
    F = G := by
  apply readings_inj u.1 v.1
  exact funext fun n => (u.value d (probe_pos n).le).trans (v.value d (probe_pos n).le).symm

theorem IsTrial.inverse_iff (v : IsTrial a b E L F) (d : Data a b E L) :
    Inverse F h ↔ Inverse (trial a b E L) h := by
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [v.value d (in_half_inv (show 0 ≤ z.re from hz.le))]

end Pricing
