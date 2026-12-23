module

public import Analysis46.Reference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {w : Block} {s r a t C K : ℝ} {z : ℂ}

theorem push_norm (h : 0 ≤ w.1.re) (hs : 0 ≤ s) (hz : z ∈ half) :
    ‖factor w z‖ ≤ ‖factor (pushReal s w) z‖ := by
  simp only [pushReal,factor,norm_mul,map_add,Complex.conj_ofReal]
  refine mul_le_mul (Excitation.shift_increases h hs hz) ?_ (norm_nonneg _) (norm_nonneg _)
  split
  · exact Excitation.shift_increases (by simpa using h) hs hz
  exact le_rfl

theorem moved_norm (v : Valid true L) (hs : 0 < s) (hr : 0 < r) (hz : z ∈ half) :
    ‖∏' j, factor (L j) z‖ ≤ ‖∏' j, factor (relocate L r s j) z‖ := by
  apply le_of_tendsto_of_tendsto' (v.multi z).hasProd.norm
    ((v.relocate hr hs).multi z).hasProd.norm
  intro J
  rw [norm_prod,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  unfold relocate
  split
  · exact push_norm (v.re j) hs.le hz
  exact le_rfl

theorem Settings.product_le (g : Settings a L C t) (hz : z ∈ half) :
    ‖product a L z‖ ≤ exp (debit a L t * z.re) *
      ‖product (a-debit a L t) (relocate L (t^90) (t^100)) z‖ := by
  simp only [product,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,← mul_assoc,← exp_add]
  rw [show debit a L t*z.re+(a-debit a L t)*z.re = a*z.re by ring]
  exact mul_le_mul_of_nonneg_left (moved_norm g.valid (pow_pos g.pos _) (pow_pos g.pos _) hz)
    (exp_pos _).le

theorem Settings.altered_le (g : Settings a L C t)
    (bd : ‖(product a L z)⁻¹‖ ≤ K*(1+‖z‖)^2*exp (-2*z.re)) (hk : 0 < K) (hz : z ∈ half) :
    ‖altered a L t z‖ * ‖1+insertion a L t*z‖^copies t ≤ K*(1+‖z‖)^2 := by
  have ne := norm_pos_iff.mpr (g.valid.closed_ne a hz)
  rw [norm_inv,inv_le_iff_one_le_mul₀ ne] at bd
  have p := g.valid.relocate (pow_pos g.pos 90) (pow_pos g.pos 100)
  have nz := norm_pos_iff.mpr (p.closed_ne (a-debit a L t) hz)
  have ins := norm_pos_iff.mpr (factor_ne_half (by exact g.ins_pos :
    0 < (insertion a L t:ℂ).re) hz)
  rw [altered,replacement,amended,p.attach_prod g.ins_pos,norm_inv,norm_mul,norm_pow,
    mul_inv, mul_right_comm,inv_mul_cancel₀ (pow_pos ins _).ne',one_mul,inv_le_iff_one_le_mul₀ nz]
  have small : exp (-2*z.re) * exp (debit a L t*z.re) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    have l := (lt_min_iff.mp g.debit_lt).1
    linarith [mul_le_mul_of_nonneg_right (show debit a L t ≤ 2 by linarith) (show 0 ≤ z.re from hz)]
  refine bd.trans ((mul_le_mul_of_nonneg_left (g.product_le hz) (by positivity)).trans ?_)
  rw [← mul_assoc, mul_assoc (K*_)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) small) (norm_nonneg _)

theorem Settings.insert_floor (g : Settings a L C t) (hz : z ∈ half) :
    (t^100/256*‖z‖^2)^128 ≤ ‖1+insertion a L t*z‖^copies t := by
  have q := g.quadratic.1
  rw [copies,Nat.cast_mul,Nat.cast_ofNat] at q
  have v : t^100/256 ≤ slots t * insertion a L t ^ 2 := by linarith
  rw [copies,show 256*slots t = 2*slots t*128 by ring,pow_mul,pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (le_add_of_nonneg_left zero_le_one).trans
    ((one_add_mul_le_pow (by have : 0 ≤ insertion a L t ^ 2 * ‖z‖^2 := (by positivity); linarith)
      (slots t)).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  rw [Excitation.norm_one_add_sq,Complex.re_ofReal_mul,norm_mul,Complex.norm_of_nonneg g.ins_pos.le,
    mul_pow]
  linarith [mul_nonneg g.ins_pos.le (show 0 ≤ z.re from hz)]

end Pricing
