module

public import Analysis46.TestsAlgebra
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {β a D u : ℝ} {b : Bool}

def resolTest (u y : ℝ) := 1/(1+u*y)

theorem mean_resol (hu : 0 ≤ u) (β : ℝ) :
    mean β (resolTest u) = β / √(1+u) := by
  have p : 0 < 1+u := by positivity
  have s := sqrt_pos.mpr p
  have eq : (fun x : ℝ => chart (√(1+u)*x) * resolTest u (chart (√(1+u)*x))) =
      (fun x => (1+u)⁻¹ * chart x) := by
    ext x
    unfold chart resolTest
    rw [mul_pow,sq_sqrt p.le]
    field_simp
    ring
  unfold mean
  have le := integral_comp_mul_left_Ioi' (fun x => chart x * resolTest u (chart x)) 0 s
  rw [mul_zero,eq,integral_const_mul,chart_integral,smul_eq_mul] at le
  rw [← le]
  have := pi_pos
  field_simp
  ring_nf
  rw [sq_sqrt p.le]
  ring

theorem matches_resol (v : Valid b L) (t : TypeLimit (product a L) D) (hu : 0 ≤ u) :
    Matches L (D-a) (resolTest u) := by
  have p : 0 < 1+u := by positivity
  refine ⟨continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    fun y hy => (show (0:ℝ) < 1+u*y from by have := hy.1; positivity).ne',?_⟩
  rw [mean_resol hu]
  apply (stieltjes_limit v t p).congr
  intro x
  refine congrArg (· / x) (tsum_congr fun j => ?_)
  have n := amount_nn (L j) x
  unfold stTerm obsTerm position resolTest
  field_simp
  ring

theorem matches_one (v : Valid b L) (t : TypeLimit (product a L) D) :
    Matches L (D-a) (fun _ => 1) := by
  rw [show (fun _ : ℝ => (1:ℝ)) = resolTest 0 from by ext; simp [resolTest]]
  exact matches_resol v t (le_refl (0:ℝ))

theorem matches_pow_aux (v : Valid b L) (t : TypeLimit (product a L) D) (n : ℕ) :
    Matches L (D-a) (fun y => y^n) ∧
    ∀ u > (0:ℝ), Matches L (D-a) (fun y => y^n * resolTest u y) := by
  have nn := sub_nonneg.mpr (v.type_ge t)
  induction n with
  | zero =>
    simpa using And.intro (matches_one v t) (show ∀ u > (0:ℝ), Matches L (D-a) (resolTest u)
      from fun _ h => matches_resol v t h.le)
  | succ n ih =>
    have rat : ∀ u > (0:ℝ), Matches L (D-a) (fun y => y^(n+1)*resolTest u y) := by
      intro u hu
      apply Matches.congr v nn (((ih.1.add v ((ih.2 u hu).mul (-1))).mul u⁻¹))
      intro y hy
      have yn := hy.1
      unfold resolTest
      field_simp
      ring
    refine ⟨match_closure v nn (matches_one v t) (continuousOn_id.pow _) ?_,rat⟩
    intro ε hp
    refine ⟨_,rat ε hp,fun y hy => ?_⟩
    have h := hy.1
    have p : 0 < 1 + ε*y := by positivity
    have l : y^(n+2) ≤ 1 := pow_le_one₀ h hy.2
    rw [pow_succ y (n+1)] at l
    rw [resolTest,mul_one_div,abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ p]
      nlinarith [mul_le_mul_of_nonneg_left l hp.le,pow_succ y (n+1),sq_nonneg ε,
        mul_nonneg (sq_nonneg ε) h]
    rw [sub_le_iff_le_add]
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_left hp.le)

theorem matches_polynomial (v : Valid b L) (t : TypeLimit (product a L) D)
    (p : Polynomial ℝ) : Matches L (D-a) (fun y => p.eval y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add v hq
  | monomial n c => simpa only [Polynomial.eval_monomial] using (matches_pow_aux v t n).1.mul c

theorem matches_all (v : Valid b L) (t : TypeLimit (product a L) D)
    {g : ℝ → ℝ} (h : Test g) : Matches L (D-a) g := by
  apply match_closure v (sub_nonneg.mpr (v.type_ge t)) (matches_one v t) h
  intro ε hp
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g h ε hp
  exact ⟨_,matches_polynomial v t p,fun y hy => (hp y hy).le⟩

end Pricing
