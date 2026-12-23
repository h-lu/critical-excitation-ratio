module

public import Analysis46.Recovery
public import Analysis46.ThresholdIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {f : ℂ → ℂ} {h : ℝ → ℝ}

abbrev attainable := {v | ∃ f h, Admissible f h ∧ v = cost h}

theorem raised_at_zero (c : ℝ) :
    Tendsto (fun s => raisedPrice s c) rightZero (𝓝 c) := by
  have lim := (tendsto_const_nhds (x := c)).div
    ((right_zero.mul_const c).const_sub 1) (by simp)
  simpa [raisedPrice] using! lim

theorem star_lower : starPrice ∈ lowerBounds attainable := by
  rintro _ ⟨_,_,g,rfl⟩
  exact g.star_le

theorem lower_le_limit {x : ℝ} (low : x ∈ lowerBounds attainable) :
    x ≤ limitPrice := by
  obtain ⟨D,k,c,w,near,l⟩ := exists_candidate
  apply ge_of_tendsto (raised_at_zero limitPrice)
  filter_upwards [(near.profile l).admissible,small_eventually] with s a hs
  obtain ⟨g,t,b⟩ := near.shifted l hs
  exact (low ⟨_,_,a.2 _ t,rfl⟩).trans b

theorem limit_eq_star : limitPrice = starPrice :=
  le_antisymm limit_le_star (lower_le_limit star_lower)

theorem attainable_glb : IsGLB attainable starPrice :=
  ⟨star_lower,fun _ b => (lower_le_limit b).trans_eq limit_eq_star⟩

theorem star_lt_one : starPrice < 1 := limit_eq_star ▸ limit_lt_one

theorem full_limit : Tendsto price atTop (𝓝 starPrice) := limit_eq_star ▸ price_limit

theorem admissible_nonempty : ∃ f h, Admissible f h := by
  obtain ⟨D,k,c,w,near,l⟩ := exists_candidate
  obtain ⟨s,⟨h,t⟩,accept⟩ := (near.profile l).admissible.exists
  exact ⟨_,h,accept h t⟩

theorem Critical.star {γ : ℕ → ℝ} (g : Critical γ) :
    Tendsto (fun n : ℕ => (n:ℝ) * (1-γ n)) atTop (𝓝 (1 / starPrice)) := by
  rw [← limit_eq_star]
  exact g.loss

theorem Critical.constant {γ : ℕ → ℝ} {C : ℝ} (g : Critical γ)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * (1-γ n)) atTop (𝓝 C)) : C = 1 / starPrice :=
  tendsto_nhds_unique h g.star

theorem loss_constant_gt_one : 1 < 1 / starPrice := by
  rw [one_lt_div star_pos]
  exact star_lt_one

/-- Equation (1.6), for the threshold sequence of any solution of (1.4). -/
theorem Critical.finite_identity {γ : ℕ → ℝ} (g : Critical γ) (m : ℕ) :
    price m = 1 / (((m+1 : ℕ) : ℝ) * (1 - γ (m+1))) := by
  have known : Critical Excitation.gamma := Excitation.critical_gamma
  rw [price_eq, g.agree known _ (Nat.succ_pos m),one_div]
  rfl

theorem variational_formula : Theorem46 := by
  obtain ⟨γ,g,_⟩ := thresholds
  exact ⟨fun _ _ _ _ d => d.data.realize,price_glb,trials_nonempty,star_glb,star_pos,
    full_limit,admissible_nonempty,attainable_glb,star_lt_one,loss_constant_gt_one,⟨γ,g⟩,
    fun _ h => ⟨h.finite_identity,h.star,fun _ limit => h.constant limit⟩⟩

end Pricing
