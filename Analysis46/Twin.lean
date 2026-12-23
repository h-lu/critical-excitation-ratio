module

public import Analysis46.Modifiers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation

def q : ℝ := Real.exp (-2)
def mixPair (x y : ℂ) : ℂ := (x + q * y) / (1 + (q:ℂ))
def twin (a b : ℝ) (z : ℂ) :=
  mixPair (Complex.exp ((a+b:ℝ)*z)) (Complex.exp ((a-b:ℝ)*z))
def Q := (1+q)/(1-q)

theorem q_pos : 0 < q := Real.exp_pos _
theorem q_lt : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
theorem Q_pos : 0 < Q := div_pos (by linarith [q_pos]) (sub_pos.mpr q_lt)
theorem q_ne : 1 + (q:ℂ) ≠ 0 := by
  exact_mod_cast (show (1:ℝ)+q ≠ 0 by linarith [q_pos])

@[simp] theorem mix_one : mixPair 1 1 = 1 := by simp [mixPair,q_ne]
@[simp] theorem twin_zero (a b : ℝ) : twin a b 0 = 1 := by simp [twin]

theorem mix_mul (x y z : ℂ) : mixPair x y * z = mixPair (x*z) (y*z) := by
  unfold mixPair
  ring

theorem mix_bound {x y : ℂ} (le : ‖y‖ ≤ ‖x‖) :
    ‖x‖ ≤ Q * ‖mixPair x y‖ := by
  have bp := q_pos
  have sm := sub_pos.mpr q_lt
  have eq : ‖1+(q:ℂ)‖ = 1+q := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [mixPair,norm_div,eq,Q]
  have id : (1+q) / (1-q) * (‖x+(q:ℂ)*y‖ / (1+q)) =
      ‖x+(q:ℂ)*y‖ / (1-q) := by field_simp
  rw [id, le_div_iff₀ sm]
  have e := norm_sub_le (x + (q:ℂ)*y) ((q:ℂ)*y)
  rw [add_sub_cancel_right, norm_mul,Complex.norm_real,Real.norm_of_nonneg bp.le] at e
  linarith [mul_le_mul_of_nonneg_left le bp.le]

theorem mix_ne {x y : ℂ} (le : ‖y‖ ≤ ‖x‖) (nz : x ≠ 0) : mixPair x y ≠ 0 := by
  have b := mix_bound le
  intro e
  rw [e,norm_zero,mul_zero] at b
  exact (norm_pos_iff.mpr nz).not_ge b

theorem twin_cosh (a b : ℝ) (z : ℂ) :
    twin a b z = Complex.exp (a*z) * (Complex.cosh (1+b*z)/Complex.cosh 1) := by
  have hq : (q:ℂ) = Complex.exp (-2) := by simp [q]
  have eq (b : ℝ) : Complex.cosh (1+b*z) = (Complex.exp 1 / 2) *
      (Complex.exp (b*z) + (q:ℂ) * Complex.exp (-(b*z))) := by
    rw [hq,Complex.cosh,neg_add,Complex.exp_add,Complex.exp_add,div_mul_eq_mul_div,
      mul_add,← mul_assoc,← Complex.exp_add 1 (-(2:ℂ)),show (1:ℂ) + -2 = -1 by norm_num]
  have one := eq 0
  simp only [Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,add_zero,mul_one] at one
  rw [eq,one,mul_div_mul_left _ _ (div_ne_zero (Complex.exp_ne_zero _) (by norm_num : (2:ℂ) ≠ 0)),
    ← mul_div_assoc,mul_add,mul_left_comm (Complex.exp _) (q:ℂ),← Complex.exp_add,← Complex.exp_add]
  simp [twin,mixPair,add_mul,sub_eq_add_neg]

theorem twin_le {a b : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : z ∈ half) :
    exp ((a+b)*z.re) ≤ Q * ‖twin a b z‖ := by
  have bound (x : ℝ) : ‖Complex.exp (x*z)‖ = exp (x*z.re) := by simp [Complex.norm_exp]
  rw [← bound]
  apply mix_bound
  rw [bound,bound,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) hz

theorem twin_ne {a b : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : z ∈ half) : twin a b z ≠ 0 := by
  intro eq
  have h := twin_le (a := a) hb hz
  rw [eq,norm_zero,mul_zero] at h
  exact (exp_pos _).not_ge h

theorem twin_diff (a b : ℝ) : Differentiable ℂ (twin a b) := by
  unfold twin mixPair
  fun_prop

variable {ι : Type} {p : Filter ι} {u v : ι → ℝ} {a b : ℝ}

theorem twin_control (hu : Tendsto u p (𝓝 a)) (hv : Tendsto v p (𝓝 b)) (hb : 0 ≤ b)
    (h : ∀ᶠ i in p, 0 ≤ v i ∧ 0 ≤ u i + v i) :
    Controlled p (fun i z => (twin (u i) (v i) z)⁻¹) (fun z => (twin a b z)⁻¹) := by
  have lim {α : Type} {l : Filter α} {x y : α → ℝ} {w : α → ℂ} {z : ℂ}
      (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (hw : Tendsto w l (𝓝 z)) :
      Tendsto (fun i => twin (x i) (y i) (w i)) l (𝓝 (twin a b z)) := by
    unfold twin mixPair
    have p1 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hx.add hy)
    have p2 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hx.sub hy)
    exact ((p1.mul hw).cexp.add ((p2.mul hw).cexp.const_mul _)).div_const _
  have orig : Origin p (fun i => twin (u i) (v i)) :=
    ⟨Eventually.of_forall (fun _ => twin_zero ..),
      Eventually.of_forall (fun _ => twin_diff ..),by
        simpa only [Function.comp_apply, twin_zero] using lim
          (hu.comp (tendsto_fst (g := 𝓝 (0:ℂ)))) (hv.comp tendsto_fst) tendsto_snd⟩
  refine ⟨orig.inv,?_,⟨Q,Q_pos,?_⟩,fun z hz => (lim hu hv tendsto_const_nhds).inv₀ (twin_ne hb hz)⟩
  · filter_upwards [h] with i hi
    exact (twin_diff _ _).continuous.continuousOn.inv₀ (fun _ hz => twin_ne hi.1 hz)
  filter_upwards [h] with i hi
  intro z hz
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (twin_ne hi.1 hz))]
  exact (one_le_exp (mul_nonneg hi.2 hz)).trans (twin_le hi.1 hz)

end Pricing
