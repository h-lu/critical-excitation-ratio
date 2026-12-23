module

public import Analysis46.Canonical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric
variable {ι : Type} {p : Filter ι} {u : ι → Block} {w : Block} {z : ℂ} {v : ι → ℂ}
  {L : List Block} {s : ℝ}

theorem tag_limit (h : Tendsto u p (𝓝 w)) : ∀ᶠ i in p, (u i).2 = w.2 :=
  h.snd_nhds.eventually ((isOpen_discrete {w.2}).mem_nhds (mem_singleton _))

theorem mass_limit (h : Tendsto u p (𝓝 w)) :
    Tendsto (fun i => mass (u i)) p (𝓝 (mass w)) := by
  have m : Tendsto (fun i => (mult (u i):ℝ)) p (𝓝 (mult w:ℝ)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tag_limit h] with i hi
    simp [mult,hi]
  exact m.mul (Complex.continuous_re.continuousAt.tendsto.comp h.fst_nhds)

theorem factor_limit (h : Tendsto u p (𝓝 w)) (hz : Tendsto v p (𝓝 z)) :
    Tendsto (fun i => factor (u i) (v i)) p (𝓝 (factor w z)) := by
  have l := (h.fst_nhds.mul hz).const_add 1
  have r := ((continuous_star.continuousAt.tendsto.comp h.fst_nhds).mul hz).const_add 1
  cases q : w.2
  · simp only [factor,q,Bool.false_eq_true,↓reduceIte,mul_one]
    apply l.congr'
    filter_upwards [tag_limit h] with i hi
    simp [hi,q]
  · simp only [factor,q,↓reduceIte]
    apply (l.mul r).congr'
    filter_upwards [tag_limit h] with i hi
    simp [hi,q]

theorem canonical_limit (h : Tendsto u p (𝓝 w)) (hz : Tendsto v p (𝓝 z)) :
    Tendsto (fun i => canonical (u i) (v i)) p (𝓝 (canonical w z)) :=
  (factor_limit h hz).mul (((mass_limit h).ofReal.mul hz).neg.cexp)

theorem exact_limit [p.NeBot] (h : Tendsto u p (𝓝 w)) (v : ∀ᶠ i in p, Exact (u i)) :
    Exact w := by
  intro hw
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h.fst_nhds)
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [v,tag_limit h] with i e q
  exact e (q.trans hw)

theorem round_limit [p.NeBot] (h : Tendsto u p (𝓝 w)) (v : ∀ᶠ i in p, Round s (u i).1) :
    Round s w.1 :=
  le_of_tendsto_of_tendsto ((h.fst_nhds.norm.pow 2).const_mul s)
    (Complex.continuous_re.continuousAt.tendsto.comp h.fst_nhds) v

theorem pad_mass (L : List Block) : HasSum (fun j => mass (pad L j)) (L.map mass).sum := by
  rw [← pad_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [pad_out (by simpa using hj),mass_blank]

theorem pad_factors (L : List Block) (z : ℂ) :
    HasProd (fun j => factor (pad L j) z) (added L z) := by
  rw [← pad_added]
  apply hasProd_prod_of_ne_finset_one
  intro j hj
  rw [pad_out (by simpa using hj),factor_blank]

theorem pad_valid (hs : 0 < s) (v : ∀ w ∈ L, Exact w ∧ Round s w.1) : Valid true (pad L) := by
  refine ⟨fun j => ⟨⟨round_nonneg hs.le (pad_round v j).2,
    fun _ => round_pos hs (pad_round v j).2⟩,(pad_round v j).1⟩,?_⟩
  apply summable_of_ne_finset_zero (s := Finset.range L.length)
  intro j hj
  simp [pad_out (show L.length ≤ j by simpa using hj),blank]

end Pricing
