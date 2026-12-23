module

public import Analysis46.PowerLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation

def upper (a b : ℝ) := a+b-1
def lower (a b : ℝ) := a-b-1
def blend (D m : ℕ) (a b : ℝ) (z : ℂ) :=
  mixPair (raised D m (upper a b) z) (raised D m (lower a b) z)
def base (D m : ℕ) (a b : ℝ) (z : ℂ) := raised D m (-1) z / blend D m a b z

variable {D m : ℕ} {a b x y : ℝ} {z : ℂ} {E : Finset ℕ} {L : List Block}

theorem Data.one_le (h : Data a b E L) : 1 ≤ upper a b := by
  unfold upper
  linarith [h.total]

theorem Data.lower_le (h : Data a b E L) : |lower a b| ≤ upper a b := by
  unfold lower upper
  rw [abs_le]
  constructor <;> linarith [h.large,h.pos]

theorem raised_mono (D m : ℕ) (h : |y| ≤ x) (hz : z ∈ half) :
    ‖raised D m y z‖ ≤ ‖raised D m x z‖ := by
  rw [raised,raised,norm_pow,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),step,step,norm_one_add_sq,norm_one_add_sq]
  have pos := d_pos m
  have xp := le_trans (abs_nonneg _) h
  simp only [← Complex.ofReal_mul, Complex.re_ofReal_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg pos.le,abs_of_nonneg xp]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    (pow_le_pow_left₀ (by positivity) ?_ _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_abs_self y).trans h) pos.le) hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h pos.le) (norm_nonneg _)

theorem Data.blend_ne (h : Data a b E L) (D m : ℕ) (hz : z ∈ half) :
    blend D m a b z ≠ 0 := by
  apply mix_ne (raised_mono D m h.lower_le hz)
  apply pow_ne_zero
  apply factor_ne_half _ hz
  simpa [Complex.mul_re] using mul_pos (zero_lt_one.trans_le h.one_le) (d_pos m)

theorem Data.base_le (h : Data a b E L) (D m : ℕ) (hz : z ∈ half) :
    ‖base D m a b z‖ ≤ Q := by
  rw [base,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.blend_ne D m hz))]
  exact (raised_mono D m (by simpa using h.one_le : |(-1:ℝ)| ≤ upper a b) hz).trans
    (mix_bound (raised_mono D m h.lower_le hz))

theorem mix_limit {ι : Type} {p : Filter ι} {F G : ι → ℂ} {u v : ℂ}
    (hf : Tendsto F p (𝓝 u)) (hg : Tendsto G p (𝓝 v)) :
    Tendsto (fun i => mixPair (F i) (G i)) p (𝓝 (mixPair u v)) :=
  (hf.add (hg.const_mul _)).div_const _

theorem blend_diff (D m : ℕ) (a b : ℝ) : Differentiable ℂ (blend D m a b) := by
  unfold blend mixPair raised step
  fun_prop

theorem blend_origin (D : ℕ) (a b : ℝ) :
    Origin atTop (fun m => blend D m a b) := by
  refine ⟨Eventually.of_forall (by simp [blend,raised,step]),
    Eventually.of_forall (fun _ => blend_diff ..),?_⟩
  simpa only [blend,mix_one] using mix_limit (raised_origin D (upper a b)).lim
    (raised_origin D (lower a b)).lim

theorem blend_limit (D : ℕ) (a b : ℝ) (z : ℂ) :
    Tendsto (fun m => blend D m a b z) atTop (𝓝 (twin a b z * Complex.exp (-z))) := by
  rw [twin,mix_mul,← Complex.exp_add,← Complex.exp_add]
  have eq (x : ℝ) : (x:ℂ)*z + -z = ((x-1:ℝ):ℂ)*z := by push_cast; ring
  rw [eq,eq]
  exact mix_limit (raised_limit D _ _) (raised_limit D _ _)

theorem Data.base_control (h : Data a b E L) (D : ℕ) :
    Controlled atTop (fun m => base D m a b) (fun z => (twin a b z)⁻¹) := by
  refine ⟨(raised_origin D (-1)).div (blend_origin D a b),
    Eventually.of_forall fun m => (raised_diff D m _).continuous.continuousOn.div
      (blend_diff D m a b).continuous.continuousOn (fun _ hz => h.blend_ne D m hz),
    ⟨Q,Q_pos,Eventually.of_forall fun m _ hz => h.base_le D m hz⟩,fun z hz => ?_⟩
  have top := raised_limit D (-1) z
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at top
  have ne := Complex.exp_ne_zero (-z)
  have lim := top.div (blend_limit D a b z) (mul_ne_zero (twin_ne h.pos hz) ne)
  rw [mul_comm (twin a b z),← div_div,div_self ne,one_div] at lim
  exact lim

end Pricing
