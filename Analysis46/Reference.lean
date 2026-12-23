module

public import Analysis46.Insert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {a D s t : ℝ} {z : ℂ} {L : ℕ → Block} {h : ℝ → ℝ}

theorem warp_bound (hs : 0 < s) (hz : z ∈ half) : ‖warp s z‖ ≤ s⁻¹ := by
  by_cases zero : warp s z = 0
  · rw [zero,norm_zero]; positivity
  rw [← one_div,le_div_iff₀' hs]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  rw [mul_assoc,← sq,one_mul]
  exact (warp_round hs.le hz).trans (Complex.re_le_norm _)

theorem warp_far (ht : 0 < t) (ts : t ≤ 1) (hz : z ∈ half) (big : (t^51)⁻¹ ≤ ‖z‖) :
    (t^2)⁻¹ ≤ 2 * (warp (t^100) z).re := by
  have den := norm_pos_iff.mpr (warp_denom (by positivity : 0 ≤ t^100) hz)
  have sq : 1 ≤ t^2 * (t^100*‖z‖^2) := by
    have le := (inv_le_iff_one_le_mul₀ (by positivity)).mp big
    refine (one_le_pow₀ le (n := 2)).trans_eq (by ring)
  have small := pow_le_pow_of_le_one ht.le ts (show (2:ℕ) ≤ 100 by decide)
  have high : (t^100*‖z‖)^2 ≤ t^2 * (t^100*‖z‖^2) := by
    exact (show (t^100*‖z‖)^2 = t^100*(t^100*‖z‖^2) by ring).trans_le
      (mul_le_mul_of_nonneg_right small (by positivity))
  rw [warp_re,← mul_div_assoc,inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,
    one_le_div (by positivity),Excitation.norm_one_add_sq,Complex.re_ofReal_mul,norm_mul,
    Complex.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ z.re from hz)]

theorem StrictPair.ref_regular (g : StrictPair a D L h) (ht : 0 < t) :
    Regular (reference a L t) := by
  have w : Origin (atTop : Filter ℕ) (fun _ z => product a L (warp (t^100) z)) := by
    have ct : ContinuousAt (fun z => 1 + ((t^100:ℝ):ℂ)*z) (0:ℂ) := by fun_prop
    have hd : ∀ᶠ z in 𝓝 (0:ℂ), 1 + ((t^100:ℝ):ℂ)*z ≠ 0 :=
      ct.tendsto.eventually_ne (by simp)
    have co : ContinuousAt (fun z => product a L (warp (t^100) z)) (0:ℂ) :=
      (g.valid.entire a).continuous.continuousAt.comp
        (continuousAt_id.div ct (by simp))
    refine ⟨Eventually.of_forall fun _ => by simp [warp],?_,?_⟩
    · filter_upwards [tendsto_snd.eventually hd] with q ne
      exact (g.valid.entire a _).comp _ (differentiableAt_id.div
        (by fun_prop) ne)
    simpa [Function.comp_def,warp] using
      co.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (0:ℂ)))
  have p : 0 < t^100 := by positivity
  apply of_origin w.inv
  · refine ContinuousOn.inv₀ ((g.valid.entire a).continuous.comp_continuousOn
      (continuousOn_id.div (by fun_prop) fun _ h => warp_denom p.le h)) ?_
    exact fun _ h => g.valid.closed_ne _ (warp_half p.le h)
  obtain ⟨K,hk,bd⟩ := g.bound
  refine ⟨K*(1+(t^100)⁻¹)^2,fun z hz => (bd _ (warp_half p.le hz)).trans ?_⟩
  exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (warp_half p.le hz)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by gcongr; exact warp_bound p hz) _) hk.le)

theorem warp_inv (z : ℂ) (ne : z ≠ 0) (s : ℝ) : warp s z⁻¹ = (z+s)⁻¹ := by
  rw [warp,← inv_div,div_inv_eq_mul,add_mul,one_mul,mul_assoc,inv_mul_cancel₀ ne,mul_one]

theorem StrictPair.ref_tracks (g : StrictPair a D L h) (ht : 0 < t) :
    Tracks (reference a L t) (damp (t^100) h) := by
  have p := pow_pos ht 100
  refine ⟨g.inverse.1.damp p.le,fun z hz => ?_⟩
  have nz : z ≠ 0 := fun e => by simp [e] at hz
  rw [laplace_damp,g.inverse.2 _ (by rw [Complex.add_re,Complex.ofReal_re]; exact add_pos hz p),reference,warp_inv z nz]

theorem StrictPair.ref_value (g : StrictPair a D L h) (ht : 0 < t) (y : ℝ) (hy : y ≠ 0) :
    reference a L t (line 0 y)⁻¹ = 1 - laplace h (line (t^100) y) := by
  have ne : line 0 y ≠ 0 := fun e => hy (by simpa using congrArg Complex.im e)
  have p : 0 < (line (t^100) y).re := by rw [line_re]; positivity
  rw [reference,warp_inv _ ne,g.inverse.2 _ p]
  simp [line,add_comm]

theorem StrictPair.ref_far (g : StrictPair a D L h) :
    ∀ᶠ t in rightZero, ∀ z ∈ half, (t^51)⁻¹ ≤ ‖z‖ → ‖reference a L t z‖ ≤ 1 := by
  obtain ⟨K,hk,bd⟩ := g.bound
  have lim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 100).comp
    (tendsto_inv_nhdsGT_zero.comp (pow_right (n := 2) (by decide)))
  have u := lim.const_mul (4*K)
  rw [mul_zero] at u
  filter_upwards [right_small,u.eventually (gt_mem_nhds zero_lt_one)] with t ts ok
  obtain ⟨ht,ts⟩ := ts
  intro z hz big
  have p := pow_pos ht 100
  refine (bd _ (warp_half p.le hz)).trans (le_trans ?_ ok.le)
  have on : 1 ≤ (t^100)⁻¹ := (one_le_inv₀ p).mpr (pow_le_one₀ ht.le ts)
  have est : K*(1+‖warp (t^100) z‖)^2 ≤ 4*K*((t^2)⁻¹)^100 := by
    have lt := add_le_add on (warp_bound p hz)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lt 2) hk.le).trans_eq ?_
    simp only [inv_pow]
    ring
  simp only [Function.comp_apply]
  rw [← mul_assoc (4*K)]
  exact mul_le_mul est (exp_le_exp.mpr (by linarith [warp_far ht ts hz big]))
    (exp_pos _).le (by positivity)

end Pricing
