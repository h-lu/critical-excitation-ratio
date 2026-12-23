module

public import Analysis46.ListCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open scoped ENNReal

/-- The class in (4.7)–(4.9), using arbitrary countable index types, without padding. -/
def OrdinaryH (f : ℂ → ℂ) (h : ℝ → ℝ) : Prop :=
  (∃ (a : ℝ) (I : Type) (P : PoleList true I), Countable I ∧ 1 ≤ a ∧ f = P.entireProduct a) ∧
  Inverse f h ∧ ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re →
    ‖(f z)⁻¹‖ ≤ K * (1 + ‖z‖)^2 * Real.exp (-2 * z.re)

/-- The function in (9.3) with no padding and the denominator inside the product. -/
def OrdinaryForm {I : Type} (P : PoleList false I) (f : ℂ → ℂ) (p : ℕ) (a : ℝ) : Prop :=
  (p = 0 ∨ p = 1) ∧ 1 ≤ a ∧ f = P.normalizedProduct p a

def OrdinaryProfile (f : ℂ → ℂ) : Prop :=
  (∃ (p : ℕ) (a : ℝ) (I : Type) (P : PoleList false I), Countable I ∧ OrdinaryForm P f p a) ∧
  (∃ D, 2 ≤ D ∧ RealType f D) ∧ ∀ᶠ s in rightZero, ∃ h, Shifted f s h

variable {f : ℂ → ℂ} {h : ℝ → ℝ} {I : Type} {P : PoleList false I} {L : ℕ → Block}
  {a D : ℝ} {p : ℕ}

theorem ordinary_h_iff : OrdinaryH f h ↔ Admissible f h := by
  refine and_congr_left' ⟨?_,?_⟩
  · rintro ⟨a,J,Q,inst,ha,e⟩
    obtain ⟨L,⟨v⟩⟩ := Q.enumerate
    exact ⟨a,L,ha,v.valid,e.trans (v.entire a)⟩
  rintro ⟨a,L,ha,v,e⟩
  exact ⟨a,Entries.Occ L,Entries.unpack v,inferInstance,ha,e.trans ((Entries.coding v).entire a).symm⟩

theorem form_iff (v : P.Coding L) :
    OrdinaryForm P f p a ↔ Represents f p a L := by
  constructor
  · rintro ⟨hp,ha,rfl⟩
    exact ⟨by omega,ha,v.valid,v.norm_product p a⟩
  rintro ⟨hp,ha,_,e⟩
  exact ⟨by omega,ha,funext fun z => (e z).trans (v.norm_product p a z).symm⟩

theorem ordinary_profile_iff : OrdinaryProfile f ↔ Profile f := by
  refine and_congr_left' ⟨?_,?_⟩
  · rintro ⟨p,a,J,Q,inst,r⟩
    obtain ⟨L,⟨v⟩⟩ := Q.enumerate
    exact ⟨p,a,L,(form_iff v).mp r⟩
  rintro ⟨p,a,L,r⟩
  have v := r.2.2.1
  exact ⟨p,a,Entries.Occ L,Entries.unpack v,inferInstance,(form_iff (Entries.coding v)).mpr r⟩

theorem ordinary_h_glb : IsGLB {v | ∃ f h, OrdinaryH f h ∧ v = cost h} starPrice := by
  simp only [ordinary_h_iff]
  exact attainable_glb

theorem ordinary_minimum :
    IsLeast (action '' {f | OrdinaryProfile f}) (ENNReal.ofReal starPrice) := by
  simp only [ordinary_profile_iff]
  exact least_action

theorem ordinary_minimizes :
    (OrdinaryProfile f ∧ ∀ g, OrdinaryProfile g → action f ≤ action g) ↔ OptimalLimit f := by
  simp only [ordinary_profile_iff]
  exact minimizing_iff

theorem ordinary_count [Countable I] (m : Minimizer f) (r : OrdinaryForm P f p a)
    (t : RealType f D) :
    (∀ x > 0, {i | x ≤ ‖P.point i‖}.Finite) ∧
    Tendsto (fun x => Real.pi*x/2*({i | x ≤ ‖P.point i‖}.ncard : ℝ)) rightZero (𝓝 (D-a)) ∧
    a = max 1 (2-(D-a)) := by
  obtain ⟨L,⟨v⟩⟩ := P.enumerate
  have rep := (form_iff v).mp r
  have ty := rep.type_iff.mp t
  refine ⟨fun _ hx => P.finite_above hx,(rep.cardinality ty).2.congr' ?_,
    m.realized.optimal.coefficient rep ty⟩
  filter_upwards [right_pos] with x hx
  rw [v.count_eq hx]

end Pricing
