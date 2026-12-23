module

public import Analysis46.Realization
public import Analysis46.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {f : ℂ → ℂ} {p : ℕ} {a R D : ℝ} {L : ℕ → Block}

theorem OptimalLimit.scale_bound (o : OptimalLimit f)
    (r : Represents f p a L) (t : TypeLimit f D)
    (rp : 0 < R) (high : 1 ≤ R*a) (large : 2 ≤ R*D) :
    starPrice ≤ R*starPrice := by
  apply ge_of_tendsto (o.cost_limit.const_mul R)
  filter_upwards [small_eventually] with s hs
  obtain ⟨k,tk⟩ := o.shifted hs
  obtain ⟨B,v,e⟩ := r.shiftProduct hs.1
  have g := o.admissible hs tk
  have b := (g.dilated rp e v (r.shiftType hs.1 t) high large).star_le
  rwa [tk.cost_eq,← cost_dilate tk.1 rp]

theorem OptimalLimit.coefficient (o : OptimalLimit f)
    (r : Represents f p a L) (t : TypeLimit f D) : a = max 1 (2-(D-a)) := by
  obtain ⟨D',l,t'⟩ := o.profile.2.1
  have eq : D = D' := tendsto_nhds_unique t (r.type_iff.mp t')
  have ge : 2 ≤ D := eq.symm ▸ l
  apply le_antisymm _ (max_le r.2.1 (by linarith))
  by_contra! h
  obtain ⟨ha,hd⟩ := max_lt_iff.mp h
  have ap := zero_lt_one.trans ha
  have dp : 0 < D := by linarith
  let R := max (1/a) (2/D)
  have rp : 0 < R := lt_of_lt_of_le (div_pos zero_lt_one ap) (le_max_left ..)
  have lt : R < 1 := max_lt ((div_lt_one ap).mpr ha) ((div_lt_one dp).mpr (by linarith))
  have b := o.scale_bound r t rp ((div_le_iff₀ ap).mp (le_max_left ..))
    ((div_le_iff₀ dp).mp (le_max_right ..))
  exact (mul_lt_of_lt_one_left star_pos lt).not_ge b

theorem optimal_profiles : Theorem93 := by
  refine ⟨least_action,fun _ => minimizing_iff,fun f m => ?_⟩
  have o := m.realized.optimal
  obtain ⟨_,_,_,v⟩ := m.1.1
  refine ⟨m.realized,fun _ hs => ⟨o.shifted hs,fun _ t => o.bounds hs t⟩,
    fun _ hx => v.positive hx,?_,o.cost_limit,o.selector_limit⟩
  intro p a L D r t
  have normType := r.type_iff.mp t
  obtain ⟨fin,lim⟩ := r.cardinality normType
  exact ⟨fin,lim,o.coefficient r normType⟩

end Pricing
