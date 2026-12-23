module

public import Analysis46.Separate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real Excitation
variable {L : ℕ → Block} {s a r : ℝ} {z y : ℂ} {w : Block}

theorem warp_sub (hs : 0 ≤ s) (hz : z ∈ half) :
    warp s z - z = -s * z * warp s z := by
  have ne := warp_denom hs hz
  rw [warp,← mul_div_assoc,div_sub' ne,div_left_inj₀ ne]
  ring

theorem warp_distance (hs : 0 ≤ s) (hz : z ∈ half) :
    ‖warp s z - z‖ ≤ s*‖z‖^2 := by
  rw [warp_sub hs hz,norm_mul,norm_mul,norm_neg,Complex.norm_of_nonneg hs,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (warp_le hs hz) (by positivity)

theorem warp_error (hs : 0 ≤ s) (hz : z ∈ half) :
    ‖warp s z - z + s*z^2‖ ≤ s^2 * ‖z‖^3 := by
  rw [show warp s z-z+s*z^2 = -(s:ℂ)*z*(warp s z-z) from by
    conv => lhs; rw [warp_sub hs hz]
    ring,norm_mul,norm_mul,norm_neg,Complex.norm_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (warp_distance hs hz) (by positivity)).trans_eq (by ring)

def groupChange (w : Block) (z y : ℂ) :=
  logChange w.1 z y + if w.2 then logChange (conj w.1) z y else 0
def groupError (w : Block) (z y : ℂ) :=
  groupChange w z y - mass w * (y-z)

theorem group_bound (e : Exact w) (hs : 0 ≤ s) (hz : z ∈ half) (sh : s*‖z‖ ≤ 1)
    (sm : ‖w.1‖ * ‖z‖ ≤ 1/4) :
    ‖groupError w z (warp s z)‖ ≤ 12*s*‖z‖^3 * ‖w.1‖^2 := by
  have b := logChange_bound hs le_rfl (warp_distance hs hz) sh sm
  rcases w with ⟨x,_|_⟩
  · have ex : (x.re:ℂ) = x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (e rfl))
    simp [groupError,groupChange,mass,mult,ex]
    exact b.trans (by gcongr; norm_num)
  have c := logChange_bound hs le_rfl (warp_distance hs hz) sh
    (show ‖conj x‖ * ‖z‖ ≤ 1/4 from by simpa using sm)
  rw [Complex.norm_conj] at c
  have eq : (mass (x,true) : ℂ) = x + conj x := by
    simp [mass,mult,Complex.add_conj]
  rw [groupError,eq,groupChange,ite_eq_left rfl,add_mul,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add b c).trans_eq (by ring))

theorem Valid.change_factor (v : Valid true L) (hz : z ∈ half) (hy : y ∈ half) (j : ℕ) :
    Complex.exp (groupChange (L j) z y) * factor (L j) z = factor (L j) y := by
  rw [groupChange,Complex.exp_add,logChange_exp (v.ne_single hz j) (v.ne_single hy j),
    factor,factor,mul_mul_mul_comm,div_mul_cancel₀ _ (v.ne_single hz j)]
  split
  · rw [logChange_exp (v.ne_conj hz j) (v.ne_conj hy j),
      div_mul_cancel₀ _ (v.ne_conj hz j)]
  simp

theorem change_prod (v : Valid true L) (hs : 0 ≤ s) (hz : z ∈ half)
    (sh : s*‖z‖ ≤ 1) (sm : ∀ j, ‖(L j).1‖ * ‖z‖ ≤ 1/4) :
    ∃ E : ℂ, ‖E‖ ≤ 12*s*‖z‖^3 * squares L ∧
      Complex.exp (E + totalMass L * (warp s z-z)) * blockProd L z =
        blockProd L (warp s z) := by
  let f := fun j => groupError (L j) z (warp s z)
  have b (j : ℕ) : ‖f j‖ ≤ 12*s*‖z‖^3 * ‖(L j).1‖^2 :=
    group_bound (v.exact j) hs hz sh (sm j)
  have su := v.squares.mul_left (12*s*‖z‖^3)
  have sf := Summable.of_norm_bounded su b
  refine ⟨∑' j, f j,(norm_tsum_le_tsum_norm sf.norm).trans
    ((sf.norm.tsum_le_tsum b su).trans_eq (tsum_mul_left ..)),?_⟩
  have lin : HasSum (fun j => (mass (L j):ℂ)) (totalMass L:ℂ) :=
    Complex.ofRealCLM.hasSum v.mass.hasSum
  have full := sf.hasSum.add (lin.mul_right (warp s z-z))
  refine Eq.trans (full.cexp.mul (v.multi z).hasProd).tprod_eq.symm (tprod_congr ?_)
  intro j
  simp only [Function.comp_apply,f,groupError,sub_add_cancel]
  exact v.change_factor hz (warp_half hs hz) _

end Pricing
