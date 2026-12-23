module

public import Analysis46.Optimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {f : ℂ → ℂ} {p : ℕ} {a c : ℝ} {L : ℕ → Block}

theorem Represents.observe_shift (r : Represents f p a L) :
    Tendsto (fun s : ℝ => observe (fun z => (sectionAt f s z)⁻¹))
      rightZero (𝓝 (readings f)) := by
  have arg (z : ℂ) : Tendsto (fun s : ℝ => f ((s:ℂ)+z)) rightZero (𝓝 (f z)) := by
    have u : Tendsto (fun s : ℝ => (s:ℂ)+z) rightZero (𝓝 z) := by
      simpa using right_zero.ofReal.add_const z
    exact (r.entire.continuous.tendsto _).comp u
  apply tendsto_pi_nhds.mpr
  intro n
  have lim := (arg (probe n)).div (arg 1) (r.ne (show 0 < (1:ℂ).re from zero_lt_one))
  rw [r.one,div_one] at lim
  apply lim.congr'
  filter_upwards [right_pos] with s hs
  rw [observe,inv_div_inv,sectionAt,sectionAt,
    div_div_div_cancel_right₀ (r.ne (show 0 < (s:ℂ).re from hs))]
  rfl

theorem Minimizer.approach (m : Minimizer f) (hc : starPrice < c) :
    ∃ᶠ s in rightZero, shiftedCost f s < c := by
  have cp := star_pos.trans hc
  have l : action f < ENNReal.ofReal c := m.action_eq.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff cp).mpr hc)
  exact (frequently_lt_of_liminf_lt (h := l)).mono fun _ b =>
    (ENNReal.ofReal_lt_ofReal_iff cp).mp b

theorem Minimizer.nearby (m : Minimizer f) (hc : starPrice < c) : Nearby (readings f) c := by
  obtain ⟨p,a,L,r⟩ := m.1.1
  intro U hU
  obtain ⟨s,lt,⟨⟨k,t⟩,good⟩,u⟩ := ((m.approach hc).and_eventually (m.1.admissible.and
    (r.observe_shift.eventually (eventually_eventually_nhds.mpr hU)))).exists
  rw [t.cost_eq] at lt
  exact ((good k t).recover lt).2 U u

theorem weak_growth {k : ∀ n, Gain n} {v : ℕ → ℝ}
    (ev : ∀ᶠ n in atTop, ∃ δ > 0, Growth (k n) (v n) δ) :
    ∀ᶠ n in atTop, Growth (k n) (v n) 0 := by
  filter_upwards [ev] with n ok
  obtain ⟨δ,p,h⟩ := ok
  exact h.weak p.le

theorem Minimizer.realized (m : Minimizer f) : Realized f := by
  obtain ⟨k,v,lim,good,pt⟩ := approximate_rows (fun _ h => m.nearby h)
  obtain ⟨p,a,L,r⟩ := m.1.1
  have near : NearOptimal id k v := ⟨tendsto_id,by rw [limit_eq_star]; exact lim,weak_growth good⟩
  refine ⟨k,v,lim,?_,(LocalLimit.iff_disks tendsto_id).mpr (near.upgrade r.entire pt)⟩
  filter_upwards [good,eventually_gt_atTop 0,weak_growth good] with m h hm b
  exact ⟨hm,b.normalizer hm,h⟩

theorem Realized.optimal (r : Realized f) : OptimalLimit f := by
  obtain ⟨k,v,lim,good,l⟩ := r
  have strict := good.mono fun _ h => h.2.2
  exact optimal_of_tail tendsto_id lim (weak_growth strict) ((LocalLimit.iff_disks tendsto_id).mp l)

theorem minimizing_iff : Minimizer f ↔ OptimalLimit f :=
  ⟨fun m => m.realized.optimal,fun o => o.minimal⟩

end Pricing
