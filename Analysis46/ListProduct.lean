module

public import Analysis46.Ungrouped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

variable {b : Bool} {I : Type} {L : ℕ → Block} {P : PoleList b I}

theorem Valid.div_prod (v : Valid b L) (z : ℂ) :
    HasProd (fun j => factor (L j) z / factor (L j) 1)
      (blockProd L z / blockProd L 1) := by
  have ne : blockProd L 1 ≠ 0 := right_ne_zero_of_mul (v.open_ne 0 (z := 1) zero_lt_one)
  have u : Tendsto (fun s : Finset ℕ => ∏ j ∈ s, factor (L j) z) atTop
      (𝓝 (blockProd L z)) := (v.multi z).hasProd
  have w : Tendsto (fun s : Finset ℕ => ∏ j ∈ s, factor (L j) 1) atTop
      (𝓝 (blockProd L 1)) := (v.multi 1).hasProd
  exact (u.div w ne).congr fun s => (Finset.prod_div_distrib _ _).symm

theorem PoleList.Coding.entire (v : P.Coding L) (a : ℝ) :
    P.entireProduct a = product a L := by
  funext z
  unfold entireProduct product
  simp only [← P.block_term]
  rw [v.tprod (fun w => factor w z) (by intro w e; simp [factor,e])]

theorem PoleList.Coding.norm_product (v : P.Coding L) (p : ℕ) (a : ℝ) (z : ℂ) :
    P.normalizedProduct p a z = z^p * product a L z / product a L 1 := by
  simp only [normalizedProduct,← P.block_term]
  rw [v.tprod (fun w => factor w z / factor w 1) (by intro w e; simp [factor,e]),
    (v.valid.div_prod z).tprod_eq,mul_sub,mul_one,Complex.exp_sub]
  change _ = z^p * (Complex.exp (a*z) * blockProd L z) / (Complex.exp (a*1) * blockProd L 1)
  rw [mul_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Pricing
