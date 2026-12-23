module

public import Excitation.Variance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set
namespace Excitation

def priceCap : ℝ := 1 - 1 / 100000

def fourth (energy mean slope : ℝ) : ℝ := 1024 * energy ^ 2 - mean ^ 3 * slope

def fourthRate (energy mean slope accel level : ℝ) : ℝ :=
  4096 * energy * ((1 - 2 * level) * mean ^ 2) -
    (3 * mean ^ 2 * (mean - slope - 2 * level * mean) * slope + mean ^ 3 * accel)

private theorem third_bound (mean slope : ℝ) :
    -(mean ^ 4 / 32 + 8 * mean ^ 2 * slope ^ 2) ≤ mean ^ 3 * slope ∧
    mean ^ 3 * slope ≤ mean ^ 4 / 32 + 8 * mean ^ 2 * slope ^ 2 := by
  constructor <;> linarith [sq_nonneg (mean ^ 2 - 16 * mean * slope),
    sq_nonneg (mean ^ 2 + 16 * mean * slope)]

theorem fourth_bounds {energy mean slope : ℝ} (spread : slope ^ 2 ≤ energy - mean ^ 2) :
    energy ^ 2 ≤ fourth energy mean slope ∧ fourth energy mean slope ≤ 2048 * energy ^ 2 := by
  have variation := mul_le_mul_of_nonneg_left spread (sq_nonneg mean)
  obtain ⟨low, high⟩ := third_bound mean slope
  unfold fourth
  constructor <;> linarith [sq_nonneg (energy - mean ^ 2), sq_nonneg (mean ^ 2),
    sq_nonneg energy]

theorem fourth_rate_le {energy mean slope accel coeff level : ℝ}
    (spread : slope ^ 2 ≤ energy - mean ^ 2) (high : 1 / 4 ≤ coeff)
    (bend : (accel - mean * coeff) ^ 2 ≤ 4 * (energy - mean ^ 2))
    (within : level ∈ Icc (0 : ℝ) 1) :
    fourthRate energy mean slope accel level ≤
      4 * (priceCap * (1 - level)) * fourth energy mean slope := by
  have variation := mul_le_mul_of_nonneg_left spread (sq_nonneg mean)
  have quadratic := mul_le_mul_of_nonneg_left bend (sq_nonneg mean)
  have quartic := mul_le_mul_of_nonneg_right high (show 0 ≤ mean ^ 4 by positivity)
  have cross := (third_bound mean slope).2
  have other := (third_bound mean (accel - mean * coeff)).1
  have norm := (fourth_bounds spread).2
  have nonneg := mul_nonneg (sq_nonneg mean) ((sq_nonneg _).trans spread)
  have off : fourthRate energy mean slope accel 0 ≤ 4 * priceCap * fourth energy mean slope := by
    unfold priceCap fourthRate fourth at *
    linarith [sq_nonneg (energy - mean ^ 2), sq_nonneg (mean ^ 2)]
  have active : fourthRate energy mean slope accel 1 ≤ 0 := by
    unfold fourthRate
    linarith [sq_nonneg (mean ^ 2)]
  have first := mul_le_mul_of_nonneg_left off (sub_nonneg.mpr within.2)
  have last := mul_le_mul_of_nonneg_left active within.1
  unfold fourthRate at first last ⊢
  linarith only [first, last]

variable {order : ℕ}

def potential (point : Chain order) : ℝ :=
  fourth (dot point point) (average order point) (tilt order point)

theorem dot_deriv {path : ℝ → Chain order} {motion : Chain order} {time : ℝ}
    (smooth : HasDerivAt path motion time) :
    HasDerivAt (fun moment => dot (path moment) (path moment))
      (2 * dot (path time) motion) time := by
  have each (idx : Fin (order + 1)) := (hasDerivAt_pi.mp smooth idx).fun_pow 2
  have diff := (HasDerivAt.fun_sum (u := Finset.univ) fun idx _ => each idx).div_const (width order)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, ← Finset.mul_sum] at diff
  simp only [dot_sq, dot_apply, ← mul_div_assoc]
  exact diff

theorem potential_deriv {path : ℝ → Chain order} {level time : ℝ}
    (smooth : HasDerivAt path (triangle order (path time) -
      (2 * level * average order (path time)) • ones order) time) :
    HasDerivAt (fun moment => potential (path moment))
      (fourthRate (dot (path time) (path time)) (average order (path time))
        (tilt order (path time)) (tilt order (triangle order (path time))) level) time := by
  have mean := (average order).hasFDerivAt.comp_hasDerivAt time smooth
  have slope := (tilt order).hasFDerivAt.comp_hasDerivAt time smooth
  have energy := dot_deriv smooth
  have scalar := triangle_symmetric (path time) (path time)
  have diag : dot (path time) (triangle order (path time)) = average order (path time) ^ 2 := by
    unfold average
    linarith
  rw [map_sub, map_smul, smul_eq_mul, diag, dot_comm _ (ones order)] at energy
  rw [map_sub, map_smul, smul_eq_mul, average_triangle, unit_average] at mean
  rw [map_sub, map_smul, smul_eq_mul, unit_tilt] at slope
  have result := ((energy.pow 2).const_mul 1024).sub ((mean.pow 3).mul slope)
  convert result using 1
  · funext moment
    simp [potential, fourth]
  unfold fourthRate average
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Function.comp_apply]
  ring

end Excitation
