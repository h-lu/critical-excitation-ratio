module

public import Analysis46.BlockLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Metric
variable {ι : Type} {p : Filter ι} {s T : ℝ} {H : ι → List Block} {L : ℕ → Block}

structure ChainBound (s : ℝ) (K : List Block) : Prop where
  valid : ∀ w ∈ K, Exact w ∧ Round s w.1
  decay : ∀ j, ‖(pad K j).1‖ ≤ cutoff s * d j
  total : (K.map mass).sum ≤ 3/s

theorem Selection.chain {m : ℕ} {k : Gain m} {c : ℝ} {K : List Block}
    (h : Selection s c k K) (hs : Small s) (hc : c ≤ 2) : ChainBound s K :=
  ⟨h.valid,h.decay,h.trace.trans ((sub_le_self _ zero_le_one).trans (hs.bound hc))⟩

theorem ChainBound.norm {K : List Block} (h : ChainBound s K) (hs : Small s) (j : ℕ) :
    ‖(pad K j).1‖ ≤ cutoff s :=
  (h.decay j).trans (mul_le_of_le_one_right hs.cut_pos.le (d_le _))

theorem ChainBound.terms {K : List Block} (h : ChainBound s K) (hs : Small s) (j : ℕ) :
    0 ≤ mass (pad K j) := mass_nonneg (round_nonneg hs.1.le (pad_round h.valid j).2)

theorem extract_blocks {K : ℕ → List Block} (hs : Small s)
    (good : ∀ᶠ i in atTop, ChainBound s (K i)) :
    ∃ (L : ℕ → Block) (T : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ j, Tendsto (fun i => pad (K (φ i)) j) atTop (𝓝 (L j))) ∧
      Tendsto (fun i => ((K (φ i)).map mass).sum) atTop (𝓝 T) := by
  let S := (closedBall (0:ℂ) (cutoff s)) ×ˢ (Set.univ : Set Bool)
  have comp : IsCompact S := (isCompact_closedBall ..).prod isCompact_univ
  have hc := (isCompact_univ_pi (fun _ : ℕ => comp)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 3/s))
  let seq := fun i => (pad (K i), ((K i).map mass).sum)
  have ok : ∀ᶠ i in atTop, seq i ∈ (univ.pi (fun _ : ℕ => S)) ×ˢ Icc (0:ℝ) (3/s) := by
    filter_upwards [good] with i hi
    refine ⟨fun j _ => ⟨mem_closedBall_zero_iff.mpr (hi.norm hs j),mem_univ _⟩,?_,hi.total⟩
    change 0 ≤ ((K i).map mass).sum
    rw [← (pad_mass _).tsum_eq]
    exact tsum_nonneg (hi.terms hs)
  obtain ⟨⟨L,T⟩,_,φ,mono,lim⟩ := hc.tendsto_subseq' ok.frequently
  exact ⟨L,T,φ,mono,tendsto_pi_nhds.mp lim.fst_nhds,lim.snd_nhds⟩

structure Blocks (p : Filter ι) (s : ℝ) (H : ι → List Block) (L : ℕ → Block) (T : ℝ) : Prop where
  small : Small s
  good : ∀ᶠ i in p, ChainBound s (H i)
  terms : ∀ j, Tendsto (fun i => pad (H i) j) p (𝓝 (L j))
  total : Tendsto (fun i => ((H i).map mass).sum) p (𝓝 T)

namespace Blocks
variable [p.NeBot] (b : Blocks p s H L T)
include b

theorem exact (j : ℕ) : Exact (L j) :=
  exact_limit (b.terms j) (b.good.mono fun _ hi => (pad_round hi.valid _).1)

theorem round (j : ℕ) : Round s (L j).1 :=
  round_limit (b.terms j) (b.good.mono fun _ hi => (pad_round hi.valid _).2)

theorem real (j : ℕ) : 0 ≤ (L j).1.re := round_nonneg b.small.1.le (b.round j)

theorem norm (j : ℕ) : ‖(L j).1‖ ≤ cutoff s * d j :=
  le_of_tendsto (b.terms j).fst_nhds.norm (b.good.mono fun _ hi => hi.decay j)

theorem partial_mass (J : Finset ℕ) : ∑ j ∈ J, mass (L j) ≤ T := by
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum J fun j _ => mass_limit (b.terms j)) b.total
  filter_upwards [b.good] with i hi
  change ∑ j ∈ J, mass (pad (H i) j) ≤ ((H i).map mass).sum
  rw [← (pad_mass _).tsum_eq]
  exact (pad_mass _).summable.sum_le_tsum _ (fun j _ => hi.terms b.small j)

theorem summable : Summable (fun j => mass (L j)) :=
  summable_of_sum_le (fun j => mass_nonneg (b.real j)) b.partial_mass

theorem total_le : totalMass L ≤ T := b.summable.tsum_le_of_sum_le b.partial_mass

theorem valid : Valid true L := by
  refine ⟨fun j => ⟨⟨b.real j,fun _ => round_pos b.small.1 (b.round j)⟩,b.exact j⟩,?_⟩
  have reSum := b.summable.of_nonneg_of_le b.real (fun j => re_mass (b.real j))
  apply reSum.add
  apply (d_sq.mul_left (cutoff s ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro j
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (b.norm j) 2

end Blocks

end Pricing
