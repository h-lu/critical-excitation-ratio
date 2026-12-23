module

public import Analysis46.Stieltjes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {β x t : ℝ} {g q : ℝ → ℝ} {b : Bool}

abbrev unitRange := Icc (0:ℝ) 1
abbrev Test (g : ℝ → ℝ) := ContinuousOn g unitRange

def position (w : Block) (x : ℝ) := amount w x / (1+amount w x)
def chart (t : ℝ) := (1+t^2)⁻¹
def obsTerm (w : Block) (x : ℝ) (g : ℝ → ℝ) :=
  (mult w : ℝ)*position w x*g (position w x)
def average (L : ℕ → Block) (g : ℝ → ℝ) (x : ℝ) := (∑' j, obsTerm (L j) x g)/x
def mean (β : ℝ) (g : ℝ → ℝ) :=
  (2*β/π)*(∫ t in Ioi (0:ℝ), chart t * g (chart t))
def Matches (L : ℕ → Block) (β : ℝ) (g : ℝ → ℝ) : Prop :=
  Test g ∧ Tendsto (average L g) atTop (𝓝 (mean β g))

theorem pos_mem (w : Block) (x : ℝ) : position w x ∈ unitRange := by
  have n := amount_nn w x
  exact ⟨div_nonneg n (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem chart_pos (t : ℝ) : 0 < chart t := by unfold chart; positivity

theorem chart_mem (t : ℝ) : chart t ∈ unitRange :=
  ⟨(chart_pos t).le,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem chart_cont : Continuous chart := by unfold chart; fun_prop (disch := intro; positivity)

theorem chart_int : IntegrableOn chart (Ioi (0:ℝ)) := integrable_inv_one_add_sq.integrableOn

theorem chart_integral : (∫ t in Ioi (0:ℝ), chart t) = π/2 := by
  simp [chart,integral_Ioi_inv_one_add_sq]

theorem obs_bound (w : Block) (x : ℝ) (g : ℝ → ℝ) {M : ℝ}
    (b : ∀ y ∈ unitRange, ‖g y‖ ≤ M) :
    ‖obsTerm w x g‖ ≤ stTerm w 1 x * M := by
  have pos := (pos_mem w x).1
  rw [obsTerm,norm_mul,Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pos)]
  have eq : stTerm w 1 x = (mult w:ℝ)*position w x := by
    rw [stTerm,position,one_mul,mul_div_assoc]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (b _ (pos_mem w x)) (mul_nonneg (Nat.cast_nonneg _) pos)

theorem obs_sum (v : Valid b L) (c : Test g) (x : ℝ) :
    Summable (fun j => obsTerm (L j) x g) := by
  obtain ⟨M,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  exact Summable.of_norm_bounded ((v.st_sum zero_le_one x).mul_right M)
    (fun j => obs_bound _ _ _ bd)

theorem test_int (c : Test g) :
    IntegrableOn (fun t => chart t*g (chart t)) (Ioi 0) := by
  obtain ⟨M,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have con : Continuous (fun t => chart t*g (chart t)) :=
    chart_cont.mul (c.comp_continuous chart_cont chart_mem)
  refine (chart_int.mul_const M).mono' con.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul,Real.norm_of_nonneg (chart_pos t).le]
  exact mul_le_mul_of_nonneg_left (bd _ (chart_mem t)) (chart_pos t).le

theorem obs_mono (v : Valid b L) (c : Test g) (d : Test q) (hx : 0 < x)
    (le : ∀ y ∈ unitRange, g y ≤ q y) : average L g x ≤ average L q x :=
  div_le_div_of_nonneg_right ((obs_sum v c x).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (le _ (pos_mem (L j) x))
      (mul_nonneg (Nat.cast_nonneg _) (pos_mem _ _).1)) (obs_sum v d x)) hx.le

theorem mean_mono (hb : 0 ≤ β) (c : Test g) (d : Test q)
    (le : ∀ y ∈ unitRange, g y ≤ q y) : mean β g ≤ mean β q :=
  mul_le_mul_of_nonneg_left (integral_mono (test_int c) (test_int d)
    (fun t => mul_le_mul_of_nonneg_left (le _ (chart_mem t)) (chart_pos _).le)) (by positivity)

end Pricing
