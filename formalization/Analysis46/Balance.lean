module

public import Analysis46.Change
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {s a t C : ℝ} {z : ℂ}

def powerErr (n : ℕ) (s : ℝ) (z : ℂ) :=
  (n:ℂ) * Complex.log (1+s*z) - n * (s*z - (s*z)^2/2)

def discrepancy (a : ℝ) (L : ℕ → Block) (t : ℝ) (z E : ℂ) :=
  E + budgetMass a L t * (warp (t^100) z - z) + debit a L t * z -
    degree L (t^90) * Complex.log (1 + ((t^100:ℝ):ℂ)*z) -
    copies t * Complex.log (1+insertion a L t * z)

theorem Settings.cancel (g : Settings a L C t) (z E : ℂ) :
    discrepancy a L t z E =
    E + budgetMass a L t * (warp (t^100) z - z + ((t^100:ℝ):ℂ)*z^2) -
      powerErr (degree L (t^90)) (t^100) z -
      powerErr (copies t) (insertion a L t) z := by
  have bal : (copies t:ℂ) * (insertion a L t:ℂ)^2 =
      (2*(budgetMass a L t:ℂ) - (moveMass L t:ℂ))*((t^100:ℝ):ℂ) := by
    exact_mod_cast g.balance
  have nm : (moveMass L t:ℂ) = (degree L (t^90):ℂ)*((t^100:ℝ):ℂ) := by
    rw [moveMass,← g.valid.degree (pow_pos g.pos 90),Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [nm] at bal
  rw [discrepancy,debit,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,nm]
  unfold powerErr
  linear_combination (z^2/2) * bal

theorem Settings.short (g : Settings a L C t) (sm : ‖z‖ ≤ (t^51)⁻¹) :
    t^90*‖z‖ ≤ 1/4 ∧ t^100*‖z‖ ≤ 1/4 ∧ insertion a L t * ‖z‖ ≤ 1/4 := by
  have ht := g.pos
  have l : t^90 * ‖z‖ ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left sm (by positivity)).trans
      ((show t^90*(t^51)⁻¹ = t^39 by field_simp).trans_le g.thin)
  exact ⟨l,(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le g.small
    (show (90:ℕ) ≤ 100 by decide)) (norm_nonneg z)).trans l,
    (mul_le_mul_of_nonneg_right g.ins_le (norm_nonneg z)).trans l⟩

theorem Settings.move_cube (g : Settings a L C t) :
    (degree L (t^90):ℝ) * (t^100)^3 ≤ C*t^190 := by
  have ht := g.pos
  rw [g.valid.degree (by positivity),
    show count L (t^90)*(t^100)^3 = moveMass L t * t^200 by unfold moveMass; ring]
  exact mul_le_mul (by linarith [g.slow,g.moves,g.unit])
    (pow_le_pow_of_le_one ht.le g.small (by decide)) (by positivity) g.positive.le

theorem Settings.insert_cube (g : Settings a L C t) :
    (copies t:ℝ) * insertion a L t ^3 ≤ 2*C*t^190 := by
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul g.quadratic.2 g.ins_le g.ins_pos.le
    (by have := g.positive; positivity)).trans_eq (by ring)

theorem Settings.error (g : Settings a L C t) (hz : z ∈ half) (sm : ‖z‖ ≤ (t^51)⁻¹)
    {E : ℂ} (he : ‖E‖ ≤ 12*t^100*‖z‖^3*squares (rest L (t^90))) :
    ‖discrepancy a L t z E‖ ≤ 16*C*t^190*‖z‖^3 := by
  have ht := g.pos
  have cp := g.positive
  have short := g.short sm
  have move := Excitation.log_quadratic_scaled (degree L (t^90)) (by positivity : 0 ≤ t^100)
    (le_refl ‖z‖) (short.2.1.trans (by norm_num))
  have ins := Excitation.log_quadratic_scaled (copies t) g.ins_pos.le
    (le_refl ‖z‖) (short.2.2.trans (by norm_num))
  have wb : ‖(budgetMass a L t:ℂ) * (warp (t^100) z - z + ((t^100:ℝ):ℂ)*z^2)‖ ≤
      C*(t^190*‖z‖^3) := by
    rw [norm_mul,Complex.norm_of_nonneg (zero_lt_one.trans g.high).le]
    refine mul_le_mul g.mass ((warp_error (by positivity : 0 ≤ t^100) hz).trans ?_)
      (norm_nonneg _) cp.le
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le g.small
      (show 190 ≤ (100:ℕ)*2 by decide)) (by positivity)
  rw [g.cancel]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_left g.tail (by positivity))) wb))
        (move.trans (mul_le_mul_of_nonneg_right g.move_cube (by positivity)))))
    (ins.trans (mul_le_mul_of_nonneg_right g.insert_cube (by positivity)))).trans_eq (by ring))

end Pricing
