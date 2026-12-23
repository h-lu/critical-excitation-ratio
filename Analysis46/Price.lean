module

public import Analysis46.Model
public import Excitation.Convergence
public import Excitation.Unrestricted
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {m : ℕ} {k : Gain m} {c δ : ℝ}

def limitPrice := lossLimit⁻¹
def d (m : ℕ) := 1 / ((m+1 : ℕ) : ℝ)

theorem d_pos (m : ℕ) : 0 < d m := by unfold d; positivity

theorem dim_d (m : ℕ) : ((m+1 : ℕ) : ℝ) * d m = 1 := by
  rw [d, one_div, mul_inv_cancel₀ (by positivity)]

theorem limit_pos : 0 < limitPrice := inv_pos.mpr (zero_lt_one.trans loss_gt_one)

theorem limit_lt_one : limitPrice < 1 :=
  inv_lt_one_of_one_lt₀ loss_gt_one

theorem thresholds :
    ∃ gamma, Critical gamma ∧ Tendsto (fun n : ℕ => (n : ℝ) * (1-gamma n))
      atTop (𝓝 (1 / limitPrice)) := by
  rw [one_div,limitPrice,inv_inv]
  exact ⟨Excitation.gamma,critical_gamma,loss_limit⟩

theorem growth_iff : Growth k c δ ↔ CommonGrowth (A m) (B k) (c-δ) (-δ) := Iff.rfl

theorem growth_zero : Growth k c 0 ↔ CommonGrowth (A m) (B k) c 0 := by
  rw [growth_iff, sub_zero,neg_zero]

theorem Growth.weak (hg : Growth k c δ) (hd : 0 ≤ δ) : Growth k c 0 := by
  obtain ⟨N,hN,b⟩ := hg
  refine ⟨N,hN,fun t ht x => ?_⟩
  obtain ⟨norm,eq⟩ := chainNorm_iff.mp hN
  have pos : 0 ≤ N x := eq ▸ norm.nonneg _
  exact ⟨(b t ht x).1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) ht)) pos),
    (b t ht x).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) ht)) pos)⟩

theorem price_eq (m : ℕ) : price m = unitPrice (m+1) := by
  simp only [price, growth_zero]
  exact common_price m

theorem price_limit : Tendsto price atTop (𝓝 limitPrice) := by
  simp only [funext price_eq]
  exact (loss_limit.inv₀ (zero_lt_one.trans loss_gt_one).ne').comp (tendsto_add_atTop_nat 1)

theorem Growth.price_le (hg : Growth k c 0) : price m ≤ c := by
  rw [price_eq]
  obtain ⟨measure,ha,hb⟩ := commonGrowth_iff.mp (growth_zero.mp hg)
  have b := (feasible_iff_priced.mp
    (show FeasiblePrice m (d m) c from ⟨k,measure,ha,hb⟩)).bound (d_pos m)
  simpa only [dim_d,one_mul] using b

theorem price_approach (m : ℕ) (hc : price m < c) : ∃ k : Gain m, Growth k c 0 := by
  rw [price_eq] at hc
  have paid : Priced m (d m) c := priced_of_gt (d_pos m) (by simpa only [dim_d,one_mul] using hc)
  obtain ⟨k,measure,ha,hb⟩ := feasible_iff_priced.mpr paid
  exact ⟨k,growth_zero.mpr (commonGrowth_iff.mpr ⟨measure,ha,hb⟩)⟩

end Pricing
