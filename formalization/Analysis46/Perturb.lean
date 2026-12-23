module

public import Analysis46.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real

variable {h g r q u : ℝ → ℝ} {s t ε M K l c : ℝ}

theorem Response.diff (hr : Response h u s t r) (hq : Response g u s t q)
    (w : Window u s t) (hh : Kernel h) (hg : Kernel g)
    (hm : 0 ≤ M) (cap : ∀ i ∈ Icc 0 (t-s), |h i| ≤ M)
    (he : 0 ≤ ε) (close : ∀ i ∈ Icc 0 (t-s), |h i - g i| ≤ ε)
    (hk : 0 ≤ K) (b : ∀ i ∈ Icc s t, |q i| ≤ K)
    (hl : (∫ i in s..t, u i) ≤ l) :
    |r t - q t| ≤ exp (M*l) * (ε + l * (ε*K)) := by
  have hl' := w.pos.trans hl
  let d i := h i - g i
  have hd : Kernel d := by
    obtain ⟨A,ha⟩ := hh.2
    obtain ⟨B,hb⟩ := hg.2
    exact ⟨hh.1.sub hg.1,A+B,fun i hi => (abs_sub _ _).trans (add_le_add (ha i hi) (hb i hi))⟩
  let force x := d (x-s) + ∫ i in s..x, d (x-i) * u i * q i
  have sol : Reacts h u s t force (fun i => r i - q i) := by
    refine ⟨hr.1.sub hq.1,fun x hx => ?_⟩
    have wc := w.left hx
    dsimp only [force, d]
    rw [hr.2 x hx,hq.2 x hx,← sub_add_sub_comm,
      ← intervalIntegral.integral_sub (wc.integrates hh (hr.left hx).1)
        (wc.integrates hg (hq.left hx).1),add_assoc]
    erw [← intervalIntegral.integral_add (wc.integrates hd (hq.left hx).1)
        (wc.integrates hh ((hr.left hx).1.sub (hq.left hx).1))]
    congr 1
    apply intervalIntegral.integral_congr
    intro i _
    simp only [Pi.sub_apply, d]
    ring
  refine (sol.bound w hm cap (N := ε + l * (ε*K)) ?_).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hm)) (by positivity))
  intro x hx
  have wc := w.left hx
  refine (abs_add_le _ _).trans (add_le_add
    (close _ ⟨sub_nonneg.mpr hx.1,sub_le_sub hx.2 le_rfl⟩) ?_)
  refine (wc.abs_le_loss (M := ε*K) ?_).trans
    (mul_le_mul_of_nonneg_right ((w.loss hx).trans hl) (by positivity))
  intro i hi
  rw [abs_mul, abs_mul, abs_of_nonneg (wc.level hi), mul_comm _ (u i), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (close (x-i) ⟨sub_nonneg.mpr hi.2,sub_le_sub hx.2 hi.1⟩)
    (b i ⟨hi.1,hi.2.trans hx.2⟩) (abs_nonneg _) he) (wc.level hi)

theorem S_close (hh : Kernel h) (hg : Kernel g) (hl : 0 ≤ l)
    (hm : 0 ≤ M) (cap : ∀ i ≥ 0, |h i| ≤ M)
    (he : 0 ≤ ε) (close : ∀ i ≥ 0, |h i - g i| ≤ ε) (bound : S g l ≤ K) :
    S h l ≤ K + exp (M*l) * (ε + l * (ε*K)) := by
  apply S_le hh hl
  intro s t u r w hr le
  obtain ⟨q,hq⟩ := w.response hg
  have b (i : ℝ) (hi : i ∈ Icc s t) : |q i| ≤ K :=
    ((hq.left hi).le_S (w.left hi) hg ((w.loss hi).trans le)).trans bound
  have diff := hr.diff hq w hh hg hm (fun _ hi => cap _ hi.1) he
    (fun _ hi => close _ hi.1) ((S_nonneg hg hl).trans bound) b le
  have abs := abs_add_le (q t) (r t-q t)
  rw [add_sub_cancel] at abs
  exact abs.trans (add_le_add (b _ (right_mem_Icc.mpr w.le)) diff)

/-- A fixed integer budget works for every sufficiently close kernel, even
if the reference varies with a damping parameter. -/
theorem cost_near (hh : Kernel h) (hc : cost h < c) (M : ℝ) (hm : 0 ≤ M) :
    ∃ ε > 0, ∀ g f, Kernel g → Kernel f → (∀ t ≥ 0, |g t| ≤ M) →
      (∀ l ≥ 0, S g l ≤ S h l) → (∀ i ≥ 0, |f i - g i| ≤ ε) →
      ∃ n : ℕ, 1 ≤ n ∧ quoteAt f n < c := by
  obtain ⟨n,hn,trial⟩ := (cost_lt_iff hh).mp hc
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  let p (e : ℝ) := 1 + n * (S h n + exp ((1+M)*n) * (e + n * (e * S h n)))
  have cont : Continuous p := by unfold p; fun_prop
  have small : p 0 < exp (c*n) := by simpa [p] using (quote_lt_iff hh pos).mp trial
  have ev : ∀ᶠ e in 𝓝[>] (0:ℝ), p e < exp (c*n) :=
    (cont.continuousWithinAt.tendsto).eventually (gt_mem_nhds small)
  have plus : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have less : ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,le,he,one⟩ := (ev.and (plus.and less)).exists
  refine ⟨e,he,fun g f hg hf b lo close => ⟨n,hn,(quote_lt_iff hf pos).mpr ?_⟩⟩
  have cap (i : ℝ) (hi : 0 ≤ i) : |f i| ≤ 1 + M := by
    have eq := abs_add_le (f i - g i) (g i)
    rw [sub_add_cancel] at eq
    exact eq.trans (add_le_add ((close i hi).trans one.le) (b i hi))
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
    (S_close hf hg pos.le (by positivity) cap (le_of_lt he) close (lo _ pos.le)) pos.le) _) le

end Pricing
