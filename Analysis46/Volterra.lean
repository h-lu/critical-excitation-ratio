module

public import Analysis46.Model
public import Excitation.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real

/-- An arbitrary admissible interruption on a nonnegative interval. -/
structure Window (u : ℝ → ℝ) (s t : ℝ) : Prop where
  signal : Signal u
  start : 0 ≤ s
  le : s ≤ t

variable {h g r u q v : ℝ → ℝ} {s t x M N l : ℝ}

theorem Window.sub (w : Window u s t) {a b : ℝ} (ha : s ≤ a) (hab : a ≤ b) (_hb : b ≤ t) :
    Window u a b :=
  ⟨w.signal, w.start.trans ha, hab⟩

theorem Window.left (w : Window u s t) (hx : x ∈ Icc s t) : Window u s x :=
  w.sub le_rfl hx.1 hx.2

theorem Window.int (w : Window u s t) : IntervalIntegrable u volume s t :=
  Excitation.Signal.integrable w.signal w.start w.le

theorem Window.pos (w : Window u s t) : 0 ≤ ∫ v in s..t, u v :=
  Excitation.Signal.mass_nonneg w.signal w.start w.le

theorem Window.loss (w : Window u s t) (hx : x ∈ Icc s t) :
    (∫ v in s..x, u v) ≤ ∫ v in s..t, u v := by
  have w' := w.sub hx.1 hx.2 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (w.left hx).int w'.int]
  exact le_add_of_nonneg_right w'.pos

theorem Window.level (w : Window u s t) (hx : x ∈ Icc s t) : 0 ≤ u x :=
  (w.signal.2 _ (w.start.trans hx.1)).1

theorem Kernel.bound (hh : Kernel h) : ∃ M : ℝ, 0 < M ∧ ∀ t ≥ 0, |h t| ≤ M := by
  obtain ⟨N, hN⟩ := hh.2
  exact ⟨N + 1, by linarith [(abs_nonneg _).trans (hN 0 le_rfl)],
    fun x hx => (hN x hx).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem Kernel.translate (hh : Kernel h) (s t : ℝ) :
    ContinuousOn (fun x => h (x-s)) (Icc s t) :=
  hh.1.comp (by fun_prop) (fun _ hx => sub_nonneg.mpr hx.1)

theorem Window.integrates (w : Window u s t) (hh : Kernel h)
    (hr : ContinuousOn r (Icc s t)) :
    IntervalIntegrable (fun v => h (t-v) * u v * r v) volume s t := by
  have hc : ContinuousOn (fun v => h (t-v)) (Icc s t) :=
    hh.1.comp (by fun_prop) (fun _ hv => sub_nonneg.mpr hv.2)
  rw [← uIcc_of_le w.le] at hc hr
  exact (w.int.continuousOn_mul hc).mul_continuousOn hr

/-- The same Volterra operator with an arbitrary initial forcing g. -/
def Reacts (h u : ℝ → ℝ) (s t : ℝ) (g r : ℝ → ℝ) : Prop :=
  ContinuousOn r (Icc s t) ∧ ∀ x ∈ Icc s t,
    r x = g x + ∫ v in s..x, h (x-v) * u v * r v

theorem Reacts.left (hr : Reacts h u s t g r) (hx : x ∈ Icc s t) : Reacts h u s x g r :=
  let inc := Icc_subset_Icc (le_refl s) hx.2
  ⟨hr.1.mono inc, fun _ hv => hr.2 _ (inc hv)⟩

theorem Reacts.lin (hr : Reacts h u s t g r) (hq : Reacts h u s t v q)
    (hh : Kernel h) (w : Window u s t) (a : ℝ) :
    Reacts h u s t (fun i => g i + a * v i) (fun i => r i + a * q i) := by
  refine ⟨hr.1.add (continuousOn_const.mul hq.1), fun i hi => ?_⟩
  dsimp only
  rw [hr.2 i hi, hq.2 i hi, mul_add, ← intervalIntegral.integral_const_mul,
    add_add_add_comm, ← intervalIntegral.integral_add
      ((w.left hi).integrates hh (hr.left hi).1)
      (((w.left hi).integrates hh (hq.left hi).1).const_mul a)]
  congr 1
  exact intervalIntegral.integral_congr fun x _ => by ring

theorem Window.gronwall (w : Window u s t)
    (hr : ContinuousOn r (Icc s t)) (hm : 0 ≤ M)
    (le : ∀ x ∈ Icc s t, |r x| ≤ N + ∫ i in s..x, M * u i * |r i|) :
    |r t| ≤ exp (M * ∫ i in s..t, u i) * N := by
  let p x := N + ∫ i in s..x, M * u i * |r i|
  have int := (w.int.const_mul M).mul_continuousOn (show ContinuousOn (fun i => |r i|) (uIcc s t) by
    rw [uIcc_of_le w.le]; exact hr.abs)
  have ac : AbsolutelyContinuousOnInterval p s t :=
    ((LipschitzWith.const (α := ℝ) N).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hd := int.ae_hasDerivAt_integral
  rw [uIcc_of_le w.le] at hd
  have b := Excitation.ac_comparison w.le ac (w.int.const_mul M) (by
    filter_upwards [hd] with i hi
    intro hx
    rw [((hi hx s (left_mem_Icc.mpr w.le)).const_add N).deriv]
    exact mul_le_mul_of_nonneg_left (le i hx) (mul_nonneg hm (w.level hx)))
  rw [intervalIntegral.integral_const_mul, show p s = N by simp [p]] at b
  exact (le t (right_mem_Icc.mpr w.le)).trans b

theorem Reacts.bound (hr : Reacts h u s t g r) (w : Window u s t)
    (hm : 0 ≤ M) (cap : ∀ i ∈ Icc 0 (t-s), |h i| ≤ M)
    (hg : ∀ i ∈ Icc s t, |g i| ≤ N) :
    |r t| ≤ exp (M * ∫ i in s..t, u i) * N := by
  apply w.gronwall hr.1 hm
  intro x hx
  rw [hr.2 x hx]
  refine (abs_add_le _ _).trans <| add_le_add (hg x hx) ?_
  have wc := w.left hx
  have int := (wc.int.const_mul M).mul_continuousOn
    (show ContinuousOn (fun i => |r i|) (uIcc s x) by
      rw [uIcc_of_le hx.1]; exact (hr.left hx).1.abs)
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le hx.1 _ int
  apply ae_of_all
  intro i hi
  have hu := wc.level (Ioc_subset_Icc_self hi)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap (x-i)
    ⟨sub_nonneg.mpr hi.2, sub_le_sub hx.2 hi.1.le⟩) hu) (abs_nonneg _)

theorem Reacts.unique (hr : Reacts h u s t g r) (hq : Reacts h u s t v q)
    (hh : Kernel h) (w : Window u s t) (eq : EqOn g v (Icc s t)) : r t = q t := by
  obtain ⟨M, hm, b⟩ := hh.bound
  have le := (hr.lin hq hh w (-1)).bound w hm.le (fun _ hi => b _ hi.1)
    (N := 0) (by intro i hi; simp [eq hi])
  simpa [← sub_eq_add_neg, sub_eq_zero] using le

end Pricing
