module

public import Analysis46.Precompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Metric
variable {s M d₀ R : ℝ} {m : ℕ} {c : ℝ} {k : Gain m}

def expSeries (v : ℕ → ℝ) (t : ℝ) := ∑' n : ℕ, t^n / n.factorial * v n
def seqBound (M d₀ : ℝ) (v : ℕ → ℝ) := ∀ n, |v n| ≤ M*d₀^n

def Frame.coefficient (f : Frame k s c) (n : ℕ) := f.out ((f.brake^n) f.col)

theorem Frame.coef_bound (f : Frame k s c) : seqBound (3/s) (2/s) f.coefficient := by
  intro n
  have sp := f.small.1
  have h : f.N.size ((f.brake^n) f.col) ≤ (2/s)^n * f.N.size f.col := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      exact (f.onOp.contract f.small _).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))
  apply le_of_mul_le_mul_right _ (f.N.positive f.col_ne)
  rw [mul_assoc]
  exact (f.read_loose _).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem Frame.series (f : Frame k s c) : expSeries f.coefficient = f.kernel :=
  funext fun t => (impulse_series f.brake f.col f.out t).tsum_eq

theorem series_summable (M d₀ R : ℝ) :
    Summable (fun n : ℕ => R^n / n.factorial * (M*d₀^n)) := by
  apply ((NormedSpace.expSeries_div_hasSum_exp (R*d₀)).summable.mul_right M).congr
  intro n
  rw [mul_pow]
  ring

theorem seqBound.summable {v : ℕ → ℝ} (h : seqBound M d₀ v) (t : ℝ) :
    Summable (fun n : ℕ => t^n / n.factorial * v n) := by
  apply Summable.of_norm_bounded (series_summable M d₀ |t|)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ n.factorial)]
  exact mul_le_mul_of_nonneg_left (h n) (by positivity)

variable {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ}

theorem series_limit (ok : ∀ᶠ i in atTop, seqBound M d₀ (u i))
    (lim : ∀ j, Tendsto (fun i => u i j) atTop (𝓝 (v j))) (hr : 0 ≤ R) :
    TendstoUniformlyOn (fun i => expSeries (u i)) (expSeries v) atTop (Icc 0 R) := by
  have b : seqBound M d₀ v := fun j =>
    le_of_tendsto (lim j).abs (ok.mono fun i hi => hi j)
  let err := fun i n => R^n / (n.factorial:ℝ) * |v n - u i n|
  have bound (i : ℕ) (hi : seqBound M d₀ (u i)) (n : ℕ) :
      ‖err i n‖ ≤ R^n / (n.factorial:ℝ) * ((2*M)*d₀^n) := by
    unfold err
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [b n, hi n]))
      (by positivity)
  have le : Tendsto (fun i => ∑' n, err i n) atTop (𝓝 0) := by
    have t (j : ℕ) : Tendsto (fun i => err i j) atTop (𝓝 0) := by
      simpa [err] using ((lim j).const_sub (v j)).abs.const_mul (R^j/(j.factorial:ℝ))
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (g := fun _ => (0:ℝ)) (series_summable (2*M) d₀ R) t
        (ok.mono fun i hi => bound i hi)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [ok,le.eventually (gt_mem_nhds he)] with i hi sm
  intro t ht
  rw [dist_eq_norm,expSeries,expSeries,← (b.summable t).tsum_sub (hi.summable t)]
  have sum := Summable.of_norm_bounded (series_summable (2*M) d₀ R) (bound i hi)
  apply lt_of_le_of_lt _ sm
  refine (norm_tsum_le_tsum_norm ((b.summable t).sub (hi.summable t)).norm).trans ?_
  apply ((b.summable t).sub (hi.summable t)).norm.tsum_le_tsum _ sum
  intro n
  simp only [← mul_sub,norm_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (pow_nonneg ht.1 _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ht.1 ht.2 n) (Nat.cast_nonneg _)) (abs_nonneg _)

end Pricing
