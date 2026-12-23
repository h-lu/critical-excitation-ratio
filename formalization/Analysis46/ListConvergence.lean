module

public import Analysis46.Pairing

/-! Convergence of the products in (4.7) and (9.3). The finite subsets run
through all groups, with no assumed order, even for a finite or empty list. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Pricing

variable {b : Bool} {I : Type} {L : ℕ → Block} {P : PoleList b I}

theorem Valid.local_div_prod (v : Valid b L) :
    HasProdLocallyUniformly (fun j z => factor (L j) z / factor (L j) 1)
      (fun z => blockProd L z / blockProd L 1) := by
  have step : Joint atTop
      (fun (s : Finset ℕ) z => ∏ j ∈ s, factor (L j) z / factor (L j) 1)
      (fun z => blockProd L z / blockProd L 1) := by
    intro α l i w z hi hw
    have ne : blockProd L 1 ≠ 0 := right_ne_zero_of_mul (v.open_ne 0 (z := 1) zero_lt_one)
    refine ((v.normal.truncations hi hw).div
      (v.normal.truncations hi (tendsto_const_nhds (x := (1:ℂ)))) ne).congr ?_
    intro t
    exact (Finset.prod_div_distrib (s := i t) (fun j => factor (L j) (w t))
      (fun j => factor (L j) 1)).symm
  exact step.loc (v.normal.continuous.div_const _)

/-- Removing all neutral entries from a locally uniformly convergent product. -/
theorem PoleList.Coding.remove_padding (v : P.Coding L) (g : Block → ℂ → ℂ)
    (one : ∀ w : Block, w.1 = 0 → ∀ z, g w z = 1)
    {f : ℂ → ℂ} (h : HasProdLocallyUniformly (fun j => g (L j)) f) :
    HasProdLocallyUniformly (fun i => g (P.block i)) f := by
  classical
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hk u hu
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp h K hk u hu)
  refine eventually_atTop.mpr ⟨T.preimage v.code v.injective.injOn,?_⟩
  intro S hs z hz
  have eq : (∏ j ∈ S.image v.code ∪ T, g (L j) z) = ∏ i ∈ S, g (P.block i) z := by
    have r : (∏ j ∈ S.image v.code, g (L j) z) = ∏ j ∈ S.image v.code ∪ T, g (L j) z := by
      apply Finset.prod_subset Finset.subset_union_left
      intro j hj ne
      have ht := (Finset.mem_union.mp hj).resolve_left ne
      apply one _ (v.off j ?_)
      rintro ⟨i,rfl⟩
      exact ne (Finset.mem_image_of_mem _ (hs (Finset.mem_preimage.mpr ht)))
    rw [← r,Finset.prod_image v.injective.injOn]
    simp only [v.on]
  have m := hT (S.image v.code ∪ T) Finset.subset_union_right z hz
  simpa only [eq] using m

theorem PoleList.entire_convergence [Countable I] (Q : PoleList b I) :
    HasProdLocallyUniformly Q.term (fun z => ∏' i, Q.term i z) := by
  obtain ⟨L,⟨v⟩⟩ := Q.enumerate
  have ht : Q.term = fun i => factor (Q.block i) := funext fun i =>
    funext fun z => (Q.block_term i z).symm
  rw [ht]
  have h := v.remove_padding factor (by intro w e z; simp [factor,e])
    (v.valid.normal.truncations.loc v.valid.normal.continuous)
  exact h.multipliableLocallyUniformly.hasProdLocallyUniformly

theorem PoleList.normalized_convergence [Countable I] (Q : PoleList b I) :
    HasProdLocallyUniformly (fun i z => Q.term i z / Q.term i 1)
      (fun z => ∏' i, Q.term i z / Q.term i 1) := by
  obtain ⟨L,⟨v⟩⟩ := Q.enumerate
  simp only [← Q.block_term]
  have h := v.remove_padding (fun w z => factor w z / factor w 1)
    (by intro w e z; simp [factor,e]) v.valid.local_div_prod
  exact h.multipliableLocallyUniformly.hasProdLocallyUniformly

end Pricing
