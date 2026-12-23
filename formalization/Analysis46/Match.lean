module

public import Analysis46.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {h : ℝ → ℝ} {a D t C : ℝ} {z : ℂ}

theorem Settings.exp_match (g : Settings a L C t) (hz : z ∈ half) (E : ℂ) :
    Complex.exp (discrepancy a L t z E) * (1+insertion a L t*z)^copies t *
      Complex.exp ((a-debit a L t : ℝ)*z) * (1+((t^100:ℝ):ℂ)*z)^degree L (t^90) =
    Complex.exp (a*warp (t^100) z) *
      Complex.exp (E + totalMass (rest L (t^90)) * (warp (t^100) z-z)) := by
  have p := warp_denom (by positivity : 0 ≤ t^100) hz
  have q := warp_denom g.ins_pos.le hz
  have eq (x : ℂ) (ne : x ≠ 0) (n : ℕ) :
      x^n = Complex.exp ((n:ℂ)*Complex.log x) := by rw [Complex.exp_nat_mul,Complex.exp_log ne]
  rw [eq _ q,eq _ p,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  apply congrArg Complex.exp
  unfold discrepancy budgetMass
  rw [Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem Settings.transfer (g : Settings a L C t) (hz : z ∈ half) (E : ℂ)
    (e : Complex.exp (E + totalMass (rest L (t^90)) * (warp (t^100) z-z)) *
      blockProd (rest L (t^90)) z = blockProd (rest L (t^90)) (warp (t^100) z)) :
    Complex.exp (discrepancy a L t z E) * replacement a L t z = product a L (warp (t^100) z) := by
  have hp := pow_pos g.pos 90
  have he := pow_pos g.pos 100
  have ne := warp_denom he.le hz
  apply mul_right_cancel₀ (pow_ne_zero (degree L (t^90)) ne)
  rw [replacement,amended,(g.valid.relocate hp he).attach_prod g.ins_pos]
  change Complex.exp _ * (_ * (Complex.exp _ * blockProd _ _)) * _ =
    Complex.exp _ * blockProd _ _ * _
  rw [g.valid.split_move hp,mul_assoc (Complex.exp ((a:ℂ)*_)) (blockProd _ _),
    g.valid.warp_transfer hp he.le hz,← e,← mul_assoc,← mul_assoc,← mul_assoc]
  calc
    _ = (Complex.exp (discrepancy a L t z E) * (1+insertion a L t*z)^copies t *
      Complex.exp ((a-debit a L t : ℝ)*z) * (1+((t^100:ℝ):ℂ)*z)^degree L (t^90)) *
      (retained L (t^90) (t^100) z * blockProd (rest L (t^90)) z) := by ring
    _ = _ := by rw [g.exp_match hz]; ring

theorem Settings.matching (g : Settings a L C t) (hz : z ∈ half) (sm : ‖z‖ ≤ (t^51)⁻¹) :
    ∃ d : ℂ, ‖d‖ ≤ 16*C*t^190*‖z‖^3 ∧
      altered a L t z = Complex.exp d * reference a L t z := by
  have rp := pow_pos g.pos 90
  have ep := pow_pos g.pos 100
  have b := g.short sm
  obtain ⟨E,bd,e⟩ := change_prod (g.valid.rest rp) ep.le hz (b.2.1.trans (by norm_num))
    (fun j => (mul_le_mul_of_nonneg_right (rest_lt L rp j).le (norm_nonneg _)).trans b.1)
  refine ⟨_,g.error hz sm bd,?_⟩
  rw [reference,← g.transfer hz E e,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]
  rfl

theorem Settings.estimate (g : Settings a L C t) (tiny : t^37 ≤ 1/(16*C))
    (hz : z ∈ half) (sm : ‖z‖ ≤ (t^51)⁻¹) :
    ‖altered a L t z - reference a L t z‖ ≤ 32*C*t^190 * ‖z‖^3 * ‖reference a L t z‖ := by
  obtain ⟨d,bd,eq⟩ := g.matching hz sm
  have cp := g.positive
  have ht := g.pos
  have small : ‖d‖ ≤ 1 := by
    refine bd.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) sm 3)
      (by positivity)).trans ?_)
    rw [show 16*C*t^190*((t^51)⁻¹)^3 = 16*C*t^37 by field_simp]
    exact (le_div_iff₀' (by positivity)).mp tiny
  rw [eq,← sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_sub_one_le small).trans
    ((mul_le_mul_of_nonneg_left bd zero_le_two).trans_eq (by ring))) (norm_nonneg _)

end Pricing
