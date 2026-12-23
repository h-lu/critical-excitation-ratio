module

public import Analysis46.Pairing

/-! The products in (4.7) and (9.3) depend only on the point multiplicities.
We take logarithms of the moduli only on the positive real axis. There all
the summands are nonnegative, so splitting the conjugate pairs is justified.
The identity theorem then gives equality even at complex zeros. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace Pricing.PoleList

variable {b c : Bool} {I J : Type} {x : ℝ} (P : PoleList b I)

theorem read_linear (p : P.Places) (x : ℝ) :
    ‖1 + P.point (P.read p) * x‖ = ‖1 + (P.block p.1).1 * x‖ := by
  rw [read]
  split
  · rfl
  rw [P.conjugate, show 1 + conj (P.point p.1) * x = conj (1 + P.point p.1 * x) by simp,
    Complex.norm_conj]
  rfl

/-- A real logarithmic sum with one summand for each occurrence of a point. -/
theorem raw_log_sum [Countable I] (a : ℝ) (hx : 0 < x) :
    HasSum (fun i => Real.log ‖1 + P.point i * x‖)
      (Real.log ‖P.entireProduct a x‖ - a*x) := by
  obtain ⟨L,⟨v⟩⟩ := P.enumerate
  let t (p : P.Places) := Real.log ‖1 + P.point (P.read p) * x‖
  have nn (p : P.Places) : 0 ≤ t p :=
    Real.log_nonneg (linear_ge (P.right _) hx.le)
  have hs : HasSum (fun i => Real.log ‖factor (P.block i) x‖)
      (Real.log ‖P.entireProduct a x‖ - a*x) := by
    have h := (v.injective.hasSum_iff (f := fun j => Real.log ‖factor (L j) x‖)
      (by intro j hj; simp [factor,v.off j hj])).mpr (v.valid.log_sum a hx)
    rw [v.entire]
    simpa only [Function.comp_def,v.on] using h
  have part (i : P.heads) :
      HasSum (fun k => t ⟨i,k⟩) (Real.log ‖factor (P.block i) x‖) := by
    simpa only [t,P.read_linear,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      norm_factor,Real.log_pow] using hasSum_fintype (fun k => t ⟨i,k⟩)
  have ht : Summable t := by
    rw [summable_sigma_of_nonneg nn]
    exact ⟨fun i => (part i).summable,hs.summable.congr fun i => (part i).tsum_eq.symm⟩
  let e := Equiv.ofBijective P.read ⟨P.read_injective,P.read_surjective⟩
  exact e.hasSum_iff.mp (hs.sigma_of_hasSum part ht)

variable [Countable I] [Countable J] (Q : PoleList c J)

/-- Reindexing is allowed even across two different choices of conjugate pairs. -/
theorem entire_reindex (e : I ≃ J) (he : ∀ i, P.point i = Q.point (e i)) (a : ℝ) :
    P.entireProduct a = Q.entireProduct a := by
  obtain ⟨L,⟨v⟩⟩ := P.enumerate
  obtain ⟨M,⟨w⟩⟩ := Q.enumerate
  have eq (x : ℝ) (hx : 0 < x) : product a L x = product a M x := by
    have h := e.hasSum_iff.mpr (Q.raw_log_sum a hx)
    simp only [Function.comp_def,← he] at h
    have ll := sub_left_inj.mp ((P.raw_log_sum a hx).unique h)
    rw [v.entire,w.entire] at ll
    have nz : 0 < (x:ℂ).re := hx
    have hn := Real.log_injOn_pos (norm_pos_iff.mpr (v.valid.open_ne a nz))
        (norm_pos_iff.mpr (w.valid.open_ne a nz)) ll
    exact (v.valid.ray_product a hx).symm.trans
      ((congrArg Complex.ofReal hn).trans (w.valid.ray_product a hx))
  rw [v.entire,w.entire]
  apply readings_inj (v.valid.entire a) (w.valid.entire a)
  funext j
  simpa only [readings,probe,Complex.ofReal_add,Complex.ofReal_one] using
    eq (1 + d j) (add_pos zero_lt_one (d_pos j))

/-- Equal point multiplicities imply equality of the two entire products
for all exponents, including the normalized form carrying the factor z^p. -/
theorem products_unique
    (same : ∀ z, {i | P.point i = z}.ncard = {j | Q.point j = z}.ncard)
    (a : ℝ) (p : ℕ) :
    P.entireProduct a = Q.entireProduct a ∧
    P.normalizedProduct p a = Q.normalizedProduct p a := by
  have u : ClosedList b P.point := closed_list_iff.mpr ⟨P,rfl⟩
  have v : ClosedList c Q.point := closed_list_iff.mpr ⟨Q,rfl⟩
  let A (z : ℂ) := {i // P.point i = z}
  let B (z : ℂ) := {j // Q.point j = z}
  have q (z : ℂ) : Nonempty (A z ≃ B z) := by
    let instA : Finite (A z) := (u.fiber z).to_subtype
    let instB : Finite (B z) := (v.fiber z).to_subtype
    apply Finite.card_eq.mp
    change Nat.card (↥{i | P.point i = z}) = Nat.card (↥{i | Q.point i = z})
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,same]
  let e := Equiv.sigmaCongrRight (β₁ := A) (β₂ := B) (fun z => (q z).some)
  let g := (Equiv.sigmaFiberEquiv P.point).symm.trans
    (e.trans (Equiv.sigmaFiberEquiv Q.point))
  have eq := P.entire_reindex Q g (fun i => ((q (P.point i)).some ⟨i,rfl⟩).property.symm) a
  refine ⟨eq,?_⟩
  obtain ⟨L,⟨s⟩⟩ := P.enumerate
  obtain ⟨M,⟨t⟩⟩ := Q.enumerate
  rw [s.entire,t.entire] at eq
  funext z
  rw [s.norm_product,t.norm_product,eq]

end Pricing.PoleList
