module

public import Analysis46.OuterTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L M : ℕ → Block} {w : Block} {r R c α : ℝ} {z : ℂ}

theorem rest_mass_limit (v : Valid true L) :
    Tendsto (fun r => totalMass (rest L r)) rightZero (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun r => mass (rest L r j)) rightZero (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases n : (L j).1 = 0
    · filter_upwards [right_pos] with r hr
      simp [rest,mass,n,not_le.mpr hr]
    filter_upwards [right_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr n))] with r hr
    simp [rest,mass,hr.le]
  have dom (r : ℝ) (j : ℕ) : ‖mass (rest L r j)‖ ≤ mass (L j) := by
    unfold rest
    split
    · simpa [mass] using mass_nonneg (v.re j)
    rw [Real.norm_of_nonneg (mass_nonneg (v.re j))]
  simpa [totalMass] using tendsto_tsum_of_dominated_convergence
    (f := fun r j => mass (rest L r j)) (g := fun _ => 0)
    v.mass h (Eventually.of_forall dom)

def extraCount (L : ℕ → Block) (c r : ℝ) :=
  ⌈2*tax c*totalMass (rest L r)/r⌉₊

theorem extra_limit (v : Valid true L) (p : 0 < c) (lt : c < 1) :
    Tendsto (fun r => (extraCount L c r:ℝ)*r) rightZero (𝓝 0) := by
  have lim := ((rest_mass_limit v).const_mul (2*tax c)).add right_zero
  rw [mul_zero,add_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [right_pos] with r hr using mul_nonneg (Nat.cast_nonneg _) hr.le
  filter_upwards [right_pos] with r hr
  have h := total_nonneg (v.rest hr)
  have g := tax_pos p lt
  have le : (extraCount L c r:ℝ) ≤ 2*tax c*totalMass (rest L r)/r + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  exact (mul_le_mul_of_nonneg_right le hr.le).trans_eq
    (by rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul])

theorem real_log_cost (hr : 0 < r) (hz : z.re = 0) (le : r*‖z‖ ≤ 1) :
    (r*‖z‖)^2/2 ≤ 2*log ‖1+r*z‖ := by
  have h : 0 < 1+(r*‖z‖)^2 := by positivity
  have e := one_sub_inv_le_log_of_pos h
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,← log_pow,Excitation.norm_one_add_sq,
    Complex.re_ofReal_mul,hz,mul_zero,mul_zero,add_zero,norm_mul,Complex.norm_of_nonneg hr.le]
  refine le_trans ?_ e
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ h]
  have lt : (r*‖z‖)^2 ≤ 1 := pow_le_one₀ (by positivity) le
  nlinarith [mul_le_mul_of_nonneg_right lt (sq_nonneg (r*‖z‖))]

theorem compensate (L : ℕ → Block) (hr : 0 < r) (hz : z.re = 0) (le : r*‖z‖ ≤ 1)
    (c : ℝ) :
    tax c*r*‖z‖^2*totalMass (rest L r) ≤ 2*log ‖(1+r*z)^extraCount L c r‖ := by
  rw [norm_pow,log_pow,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (real_log_cost hr hz le) (Nat.cast_nonneg _))
  have lo : 2*tax c*totalMass (rest L r)/r ≤ (extraCount L c r:ℝ) := Nat.le_ceil _
  have h := (div_le_iff₀ hr).mp lo
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r*‖z‖^2)]

theorem outer_compare (v : Valid true L) (m : Valid true M)
    (ha : 0 < α) (ac : α < c) (cl : c < 1) (hr : 0 < r)
    (e : Separated L M α c r) (hz : z.re = 0) (p : 0 < ‖z‖) (le : r*‖z‖ ≤ 1) :
    ‖blockProd (rest L r) z‖ ≤
      ‖blockProd (rest M (α*r)) z‖ * ‖(1+r*z)^extraCount L c r‖ := by
  have b := e.rewards v m ha ac cl hr p le
  have h := log_rest_le v (ha.trans ac) cl hr hz p le
  have g := log_rest_ge m (mul_pos ha hr) hz p (by
    rw [mul_assoc]
    exact (mul_le_of_le_one_right ha.le le).trans_lt (ac.trans cl))
  have k := compensate L hr hz le c
  have f := norm_pos_iff.mpr ((v.rest hr).block_ne hz.ge)
  have i := norm_pos_iff.mpr ((m.rest (mul_pos ha hr)).block_ne hz.ge)
  have j := norm_pos_iff.mpr (pow_ne_zero (extraCount L c r) (warp_denom hr.le hz.ge))
  rw [← log_le_log_iff f (mul_pos i j),log_mul i.ne' j.ne']
  linarith

end Pricing
