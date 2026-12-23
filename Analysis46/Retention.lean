module

public import Analysis46.Radii
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a r s C : ℝ} {ι : Type} {p : Filter ι} {u y : ι → ℝ}

def kept (L : ℕ → Block) (r s : ℝ) (j : ℕ) : Block :=
  if r ≤ ‖(L j).1‖ then pushReal (s*r) (L j) else (0,false)

theorem kept_valid (v : Valid true L) (hr : 0 < r) (hs : 0 ≤ s) :
    Valid true (kept L r s) := by
  constructor
  · intro j
    rw [kept]
    split
    next h =>
      rcases hs.eq_or_lt with rfl|t
      · simpa [pushReal] using v.1 j
      have q := v.pushed (mul_pos t hr) j
      exact ⟨⟨q.1.le,fun _ _ => q.1⟩,q.2⟩
    simp
  refine summable_of_ne_finset_zero (s := cut L r) fun j hj => ?_
  simp [kept,mt (v.cut_mem hr).mpr hj]

theorem kept_prod (v : Valid true L) (hr : 0 < r) (s : ℝ) (z : ℂ) :
    blockProd (kept L r s) z = retained L r (s*r) z := by
  rw [blockProd,tprod_eq_prod (s := cut L r) (fun j hj => by
    simp [kept,mt (v.cut_mem hr).mpr hj])]
  exact Finset.prod_congr rfl fun j hj => by rw [kept,ite_eq_left ((v.cut_mem hr).mp hj)]

theorem kept_mass (v : Valid true L) (hr : 0 < r) (s : ℝ) :
    totalMass (kept L r s) = totalMass L - totalMass (rest L r) + s * (r*count L r) := by
  have eq : totalMass L - totalMass (rest L r) = ∑ j ∈ cut L r, mass (L j) := by
    rw [totalMass,totalMass,← v.mass.tsum_sub (v.rest hr).mass,tsum_eq_sum (s := cut L r)
      (fun j hj => by simp [rest,mt (v.cut_mem hr).mpr hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [rest,(v.cut_mem hr).mp hj,mass]
  rw [eq,v.count_eq hr,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,totalMass,
    tsum_eq_sum (s := cut L r) (fun j hj => by simp [kept,mt (v.cut_mem hr).mpr hj,mass])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [kept,ite_eq_left ((v.cut_mem hr).mp hj),mass,push_mult,mass]
  simp only [pushReal,Complex.add_re,Complex.ofReal_re]
  ring

theorem kept_le (hr : 0 < r) (hs : s ∈ unitRange) (L : ℕ → Block) (j : ℕ) :
    ‖(kept L r s j).1‖ ≤ 2*‖(L j).1‖ := by
  rw [kept]
  split
  next h =>
    apply (norm_add_le _ _).trans
    rw [Complex.norm_of_nonneg (mul_nonneg hs.1 hr.le)]
    linarith [mul_le_of_le_one_left hr.le hs.2]
  simp

theorem kept_mass_limit (v : Valid true L) (d : Density L C)
    (hr : Tendsto u p rightZero) (hs : Tendsto y p (𝓝 0)) :
    Tendsto (fun i => totalMass (kept L (u i) (y i))) p (𝓝 (totalMass L)) := by
  have h := ((tendsto_const_nhds (x := totalMass L)).sub
    ((rest_mass_limit v).comp hr)).add (hs.mul (Tendsto.comp d hr))
  rw [sub_zero,zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [hr.eventually right_pos] with i hi using (kept_mass v hi (y i)).symm

theorem valid_size (v : Valid true L) (j : ℕ) : ‖(L j).1‖ ≤ 1 + squares L := by
  have q : ‖(L j).1‖^2 ≤ squares L := v.squares.le_tsum j (fun _ _ => sq_nonneg _)
  nlinarith [sq_nonneg (‖(L j).1‖-1)]

theorem kept_term (hr : Tendsto u p rightZero) (hs : Tendsto y p (𝓝 0))
    {w : ι → ℂ} {z : ℂ} (hw : Tendsto w p (𝓝 z)) (L : ℕ → Block) (j : ℕ) :
    Tendsto (fun i => canonical (kept L (u i) (y i) j) (w i)) p (𝓝 (canonical (L j) z)) := by
  by_cases h : (L j).1 = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [hr.eventually right_pos] with i hi
    simp [canonical,kept,mass,h,not_le.mpr hi,factor]
  have con : Continuous (fun x : ℝ × ℂ => canonical (pushReal x.1 (L j)) x.2) := by
    unfold canonical mass factor pushReal
    cases q : (L j).2 <;> simp [mult] <;> fun_prop
  have lim := (con.tendsto _).comp ((hs.mul (right_zero.comp hr)).prodMk_nhds hw)
  simp only [mul_zero,show pushReal 0 (L j) = L j by simp [pushReal]] at lim
  apply lim.congr'
  filter_upwards [(right_zero.comp hr).eventually (gt_mem_nhds (norm_pos_iff.mpr h))] with i hi
  change u i < _ at hi
  rw [kept,ite_eq_left hi.le]
  rfl

end Pricing
