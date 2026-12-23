module

public import Analysis46.Warp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {m n : ℕ} {k : Gain m} {s c : ℝ} {z : ℂ} {p : Fin (m+1) → ℂ}

structure Spectrum (k : Gain m) (p : Fin (m+1) → ℂ) : Prop where
  paired : Paired p
  hp : ∀ j, p j ∈ half
  det : delta (B k) = packet p

theorem Frame.spectrum (f : Frame k s c) : ∃ p, Spectrum k p := by
  obtain ⟨w,_,prod,_⟩ := gain_spectrum k
  let p := fun j => -((d m:ℂ)+w j)
  have eq : delta (B k) = packet p := by
    funext z
    rw [delta_B,denom_product _ _ _ prod]
    simp only [packet,p,sub_eq_add_neg,neg_mul]
  refine ⟨p,(gain_paired prod).transform (fun x => -((d m:ℂ)+x)) (by simp),?_,eq⟩
  intro j
  change 0 ≤ (p j).re
  by_contra! bad
  have pos : 0 < (-p j).re := by simpa
  have ne := delta_ne f.flow (re_inv_pos pos)
  rw [eq,packet] at ne
  apply ne
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [inv_neg,mul_neg,mul_inv_cancel₀ (neg_ne_zero.mp (re_ne pos)),add_neg_cancel]

def reach (m : ℕ) (s : ℝ) := ((m+1:ℕ):ℝ) - s
def advance (m : ℕ) (s : ℝ) (z : ℂ) := (1-z/(reach m s:ℂ))^(m+1)
def moved {n : ℕ} (s : ℝ) (p : Fin n → ℂ) (j : Fin n) := warp s (p j)

theorem Small.reach_pos (hs : Small s) (m : ℕ) : 0 < reach m s := by
  unfold reach
  have : (1:ℝ) ≤ ((m+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
  linarith [hs.2]

theorem Spectrum.shift (sp : Spectrum k p) (hs : 0 ≤ s) (z : ℂ) :
    delta (B k) s * packet (moved s p) z = delta (B k) (s+z) := by
  rw [sp.det,packet,packet,packet,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => warp_factor hs (sp.hp j) z

theorem advance_eq (hs : Small s) (m : ℕ) (z : ℂ) :
    advance m s z = delta (A m) (s+z) / delta (A m) s := by
  rw [delta_A,delta_A,openPower,openPower,← div_pow,advance]
  congr 1
  have pos := hs.reach_pos m
  have ne : (reach m s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have en : ((m+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have eq : 1 - (d m:ℂ)*s = (reach m s:ℂ) / ((m+1:ℕ):ℂ) := by
    rw [reach,d,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
    field_simp
  rw [eq,d,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  field_simp
  rw [reach,Complex.ofReal_sub,Complex.ofReal_natCast]
  ring

theorem Frame.det_drive (f : Frame k s c) : delta f.drive = advance m s := by
  funext z
  rw [drive,f.off.translate f.small,advance_eq f.small]

theorem Frame.det_brake (f : Frame k s c) (sp : Spectrum k p) :
    delta f.brake = packet (moved s p) := by
  funext z
  rw [brake,f.onOp.translate f.small,← sp.shift f.small.1.le,mul_div_cancel_left₀ _ f.onOp.det]

theorem Frame.shifted_eq (f : Frame k s c) (sp : Spectrum k p) (z : ℂ) :
    shifted k s z = advance m s z / packet (moved s p) z := by
  rw [← f.det_drive,← f.det_brake sp,drive,brake,f.off.translate f.small,
    f.onOp.translate f.small,shifted,quotient_delta,quotient_delta]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem Spectrum.round (sp : Spectrum k p) (hs : 0 ≤ s) (j : Fin (m+1)) :
    Round s (moved s p j) := warp_round hs (sp.hp j)

theorem Spectrum.nozero (sp : Spectrum k p) (hs : 0 < s) (hz : z ∈ half) :
    packet (moved s p) z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => round_ne hs (sp.round hs.le j) hz

end Pricing
