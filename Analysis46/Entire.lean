module

public import Analysis46.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {w : Block} {L : ℕ → Block} {z : ℂ} {a R : ℝ} {b : Bool}

def squareMass (w : Block) : ℝ := if w.2 then ‖w.1‖^2 else 0

theorem squareMass_mem (w : Block) : squareMass w ∈ Icc (0:ℝ) (‖w.1‖^2) := by
  unfold squareMass
  split <;> exact ⟨by positivity,by first | exact le_rfl | positivity⟩

theorem mass_bound (w : Block) : |mass w| ≤ 2 * ‖w.1‖ := by
  rw [mass,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (mult_le w) (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)

theorem Exact.factor_eq (e : Exact w) (z : ℂ) :
    factor w z = 1 + (mass w:ℂ)*z + squareMass w * z^2 := by
  rcases w with ⟨x,_|_⟩
  · have eq : (x.re:ℂ) = x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (e rfl))
    simp [factor,mass,mult,squareMass,eq]
  change (1+x*z) * (1+conj x*z) = 1 + ((((2:ℕ):ℝ)*x.re:ℝ):ℂ)*z + ((‖x‖^2:ℝ):ℂ)*z^2
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    Nat.cast_ofNat,← Complex.add_conj]
  ring

theorem Exact.factor_bound (e : Exact w) (hp : 0 ≤ w.1.re) (hz : ‖z‖ ≤ R) :
    ‖factor w z - 1‖ ≤ mass w * R + ‖w.1‖^2 * R^2 := by
  rw [e.factor_eq,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg hp)]
    exact mul_le_mul_of_nonneg_left hz (mass_nonneg hp)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (squareMass_mem _).1,norm_pow]
  exact mul_le_mul (squareMass_mem _).2 (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (sq_nonneg _) (sq_nonneg _)

theorem Valid.re (v : Valid b L) (j : ℕ) : 0 ≤ (L j).1.re := (v.1 j).1.1
theorem Valid.exact (v : Valid b L) (j : ℕ) : Exact (L j) := (v.1 j).2

theorem Valid.real_sum (v : Valid b L) : Summable (fun j => (L j).1.re) :=
  v.2.of_nonneg_of_le v.re fun _ => le_add_of_nonneg_right (sq_nonneg _)

theorem Valid.squares (v : Valid b L) : Summable (fun j => ‖(L j).1‖^2) :=
  v.2.of_nonneg_of_le (fun _ => sq_nonneg _) fun j => le_add_of_nonneg_left (v.re j)

theorem Valid.mass (v : Valid b L) : Summable (fun j => mass (L j)) :=
  (v.real_sum.mul_left 2).of_nonneg_of_le (fun j => mass_nonneg (v.re j))
    fun j => mul_le_mul_of_nonneg_right (mult_le _) (v.re j)

theorem Valid.normal (v : Valid b L) : NormalProd (fun j => factor (L j)) := by
  refine ⟨fun j => factor_diff _,fun R _ => ?_⟩
  exact ⟨_,(v.mass.mul_right R).add (v.squares.mul_right (R^2)),
    fun _ hz j => (v.exact j).factor_bound (v.re j) hz⟩

theorem Valid.multi (v : Valid b L) (z : ℂ) :
    Multipliable (fun j => factor (L j) z) := prod_good (v.normal.sum z)

theorem Valid.entire (v : Valid b L) (a : ℝ) : Differentiable ℂ (product a L) :=
  (Differentiable.mul (by fun_prop) v.normal.diff)

theorem Valid.open_ne (v : Valid b L) (a : ℝ) (hz : 0 < z.re) :
    product a L z ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (prod_ne (v.normal.sum z) (fun j => ?_))
  unfold factor
  refine mul_ne_zero (half_factor_ne (v.re j) hz) ?_
  split
  · exact half_factor_ne (by simpa [half] using v.re j) hz
  exact one_ne_zero

theorem Valid.closed_ne (v : Valid true L) (a : ℝ) (hz : z ∈ half) :
    product a L z ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) (prod_ne (v.normal.sum z) (fun j => ?_))
  by_cases e : (L j).1 = 0
  · simp [factor,e]
  exact Positive.ne ⟨(v.1 j).1.2 rfl e,v.exact j⟩ hz

@[simp] theorem product_zero (a : ℝ) (L : ℕ → Block) : product a L 0 = 1 := by
  simp [product]

theorem Valid.origin (v : Valid b L) (a : ℝ) :
    Origin (atTop : Filter ℕ) (fun _ => product a L) :=
  Origin.const _ (product_zero ..) (v.entire a)

end Pricing
