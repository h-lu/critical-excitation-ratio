module

public import Analysis46.ShiftLap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {m : ℕ} {k : Gain m} {s c t M : ℝ} {z : ℂ} {h : ℝ → ℝ} {U : ℂ → ℂ}

theorem norm_add_le_one (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ half) :
    ‖t+z‖ ≤ ‖1+z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_one_add_sq,
    Complex.sq_norm,Complex.normSq_add,Complex.normSq_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero,← Complex.sq_norm]
  nlinarith [ht.1,ht.2,show 0 ≤ z.re from hz]

theorem Tracks.at_inv (tr : Tracks U h) (hz : 0 < z.re) :
    U z = 1 - laplace h z⁻¹ := by rw [tr.2 _ (re_inv_pos hz),inv_inv]

theorem Tracks.distance (tr : Tracks U h) (b : ∀ x ≥ 0, |h x| ≤ M) (hz : 0 < z.re) :
    ‖1-U z‖ ≤ M * ‖z‖^2 / z.re := by
  rw [tr.at_inv hz,sub_sub_cancel]
  apply (laplace_bound b (re_inv_pos hz)).trans_eq
  rw [Complex.inv_re,← Complex.sq_norm,div_div_eq_mul_div]

theorem Tracks.half_bound (tr : Tracks U h) (hm : 0 ≤ M) (b : ∀ x ≥ 0, |h x| ≤ M)
    (ht : t ∈ Ioc (0:ℝ) 1) (hz : z ∈ half) :
    ‖U (t+z)‖ ≤ (1+M/t)*‖1+z‖^2 := by
  have tp := ht.1
  have e : t ≤ ((t:ℂ)+z).re := by simpa using (show 0 ≤ z.re from hz)
  have bound := tr.distance b (tp.trans_le e)
  have v := norm_sub_le (1:ℂ) (1-U (t+z))
  rw [sub_sub_cancel,norm_one] at v
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  refine v.trans (add_le_add (one_le_pow₀ (norm_one_add_ge hz)) (bound.trans ?_))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_add_le_one ⟨tp.le,ht.2⟩ hz) 2) hm) tp e

def envelope (s : ℝ) := 2*(1+(3/(s-s/10))/(s/10))
theorem Small.env_pos (hs : Small s) : 0 < envelope s := by
  have sp := hs.1
  have : 0 < s-s/10 := by linarith
  unfold envelope
  positivity

theorem Growth.half_bound (g : Growth k c 0) (hs : Small s) (hi : c ≤ 2) (hz : z ∈ half) :
    ‖shifted k s z‖ ≤ envelope s * ‖1+z‖^2 := by
  let t := s/10
  let v := s-t
  have sp := hs.1
  have lt := hs.2
  have hv : Small v := by unfold v t; constructor <;> linarith
  have ht : t ∈ Ioc (0:ℝ) 1 := by unfold t; constructor <;> linarith
  obtain ⟨f⟩ := g.frame hv hi
  have close := f.lap.distance f.bound (show 0 < (t:ℂ).re from ht.1)
  rw [Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
    sq,← mul_assoc,mul_div_cancel_right₀ _ ht.1.ne'] at close
  have sm : 3/v*t ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hv.1]
    unfold v t
    linarith
  have lo : 1/2 ≤ ‖shifted k v t‖ := by
    have u := norm_sub_le (1-shifted k v t) (-(shifted k v t))
    rw [sub_neg_eq_add,sub_add_cancel,norm_one,norm_neg] at u
    linarith
  have eq : shifted k s z = shifted k v (t+z) / shifted k v t := by
    unfold shifted
    have eq' : (v:ℂ) + t = (s:ℂ) := by rw [← Complex.ofReal_add]; simp [v]
    rw [← add_assoc,eq']
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    have := f.ne
    rw [mul_mul_mul_comm,mul_inv_cancel₀ this,one_mul,mul_comm]
  have vp := hv.1
  have tp := ht.1
  rw [eq,norm_div]
  refine (div_le_div₀ (by positivity) (f.lap.half_bound (by positivity) f.bound ht hz)
    (by norm_num : (0:ℝ) < 1/2) lo).trans_eq ?_
  unfold envelope v t
  ring

end Pricing
