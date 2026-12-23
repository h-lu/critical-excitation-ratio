module

public import Analysis46.RealRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation
variable {s a D K : ℝ} {L : ℕ → Block} {f : ℂ → ℂ} {h : ℝ → ℝ} {p : ℕ}

theorem lower_zero (hK : 0 < K) (ne : ∀ z : ℂ, 0 < z.re → f z ≠ 0)
    (b : ∀ z : ℂ, 0 < z.re → ‖(f z)⁻¹‖ ≤ K*‖1+z‖^2) : Lower f 0 := by
  refine ⟨K,hK,fun z hz => ?_⟩
  have v := b z hz
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (ne z hz))] at v
  rw [zero_mul,exp_zero]; exact v

theorem Represents.shiftLower (r : Represents f p a L) (hs : Small s)
    (t : Shifted f (s/2) h) : Lower (sectionAt f s) 0 := by
  obtain ⟨M,hm,b⟩ := t.1.bound
  have halfs : s/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hs.1,by linarith [hs.2]⟩
  let V := f s / f (s/2:ℝ)
  have ne : V ≠ 0 := div_ne_zero (r.ne hs.1) (r.ne halfs.1)
  have pos := norm_pos_iff.mpr ne
  have hp := halfs.1
  apply lower_zero (show 0 < ‖V‖ * (1+M/(s/2)) by positivity)
  · exact fun z hz => div_ne_zero (r.ne (add_pos hs.1 hz)) (r.ne hs.1)
  intro z hz
  have eq : (sectionAt f s z)⁻¹ = V * (f (s/2:ℝ) / f ((s/2:ℝ) + ((s/2:ℝ) + z))) := by
    unfold V
    rw [sectionAt,inv_div,← add_assoc,← Complex.ofReal_add,add_halves,
      div_mul_div_cancel₀ (r.ne halfs.1)]
  rw [eq,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((shifted_tracks t).half_bound hm.le b halfs hz.le)
    (norm_nonneg _)

theorem Represents.admissible (r : Represents f p a L) (hs : Small s)
    (ht : TypeLimit f D) (hd : 2 ≤ D) (t : Shifted f s h)
    (sm : ∃ g, Shifted f (s/2) g) : Admissible (sectionAt f s) h := by
  obtain ⟨B,v,e⟩ := r.shiftProduct hs.1
  obtain ⟨g,tg⟩ := sm
  have diff : Differentiable ℂ (sectionAt f s) := e.symm ▸ v.entire a
  have l := (r.shiftLower hs tg).improve diff (r.shiftType hs.1 ht)
  exact ⟨⟨a,B,r.2.1,v,e⟩,shifted_inv t,(l.weaken hd).inverse diff.continuous⟩

theorem small_eventually : ∀ᶠ s in 𝓝[>] (0:ℝ), Small s :=
  (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num)))

theorem half_zero : Tendsto (fun s : ℝ => s/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_eventually.mono fun _ h => half_pos h.1⟩
  simpa using (show Continuous (fun s : ℝ => s/2) by fun_prop).continuousWithinAt
    (x := 0) (s := Ioi 0) |>.tendsto

theorem Profile.admissible (pr : Profile f) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (∃ h, Shifted f s h) ∧
      ∀ h, Shifted f s h → Admissible (sectionAt f s) h := by
  obtain ⟨⟨p,a,L,r⟩,⟨D,hd,ht⟩,ev⟩ := pr
  filter_upwards [small_eventually,ev,half_zero.eventually ev] with s hs ok half
  exact ⟨ok,fun _ sh => r.admissible hs (r.type_iff.mp ht) hd sh half⟩

theorem NearOptimal.profile {d : ℕ → ℕ} {k : ∀ i, Gain (d i)} {c : ℕ → ℝ}
    (h : NearOptimal d k c) (l : DiskLimit d k f) : Profile f := by
  have g := h.candidate l
  obtain ⟨_,_,_,r⟩ := g.raw
  obtain ⟨D,hD,t⟩ := g.type
  refine ⟨g.raw,⟨D,hD,r.type_iff.mpr t⟩,?_⟩
  filter_upwards [small_eventually] with s hs
  obtain ⟨v,t,_⟩ := h.shifted l hs
  exact ⟨v,t⟩

end Pricing
