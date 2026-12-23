module

public import Analysis46.Layers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L M : ℕ → Block} {r A B D u δ : ℝ}

/-- A density estimate uniform over all radii larger than the cutoff. -/
theorem Density.uniform (d : Density L A) (g : Valid true L) (hp : 0 < δ) :
    ∀ᶠ r in rightZero, ∀ y ≥ (1:ℝ), |r*count L (r*y)-A/y| ≤ δ/√y := by
  obtain ⟨K,kp,bd⟩ := d.global_bound g
  have l := (Metric.tendsto_nhds.mp d δ hp)
  obtain ⟨s,sp,sm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp l
  have ps : 0 < s := sp
  let W := K+|A|
  have w : 0 < W := add_pos_of_pos_of_nonneg kp (abs_nonneg _)
  filter_upwards [right_pos,right_zero.eventually
    (gt_mem_nhds (by positivity : 0 < s*δ^2/W^2))] with r pr tiny
  intro y hy
  have yp := zero_lt_one.trans_le hy
  have p := mul_pos pr yp
  have sq := sqrt_pos.mpr yp
  rw [show r * count L (r*y) - A/y = (r*y*count L (r*y)-A)/y by field_simp,
    abs_div,abs_of_pos yp,div_le_div_iff₀ yp sq,show δ*y = δ*√y*√y by rw [mul_assoc,← pow_two,sq_sqrt yp.le]]
  apply mul_le_mul_of_nonneg_right _ sq.le
  rcases le_total (r*y) s with h|h
  · have e : dist (r*y*count L (r*y)) A < δ := sm ⟨p,h⟩
    rw [Real.dist_eq] at e
    exact e.le.trans (le_mul_of_one_le_right hp.le (Real.one_le_sqrt.mpr hy))
  have e : |r*y*count L (r*y)-A| ≤ W := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (mul_nonneg p.le (count_nonneg _ _))]
    exact bd _ p
  refine e.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,sq_sqrt yp.le]
  apply le_of_mul_le_mul_left _ pr
  have tiny' := (lt_div_iff₀ (by positivity)).mp tiny
  nlinarith only [tiny',mul_le_mul_of_nonneg_right h (sq_nonneg δ)]

def logistic (x : ℝ) := (1+exp x)⁻¹
def slowExp (x : ℝ) := exp (-(1/4)*x)

theorem layer_lower (l : Valid true L) (m : Valid true M)
    (d : Density L A) (e : Density M D) (gap : D < A) (hp : 0 < δ) :
    ∀ᶠ r in rightZero, ∀ u ∈ unitRange, ∀ v,
      (A-D)*logistic v - 2*δ*slowExp v ≤ r*(layers L r u v - layers M r u v) := by
  filter_upwards [d.uniform l hp,e.uniform m hp] with r dr er
  intro u hu v
  have p := level_pos u v
  have le : logistic v ≤ (level u v)⁻¹ :=
    (inv_le_inv₀ (by positivity) p).mpr (level_le hu v)
  have sq : δ / √(level u v) ≤ δ*slowExp v := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have t : 0 < slowExp v := exp_pos _
    rw [inv_le_iff_one_le_mul₀ (sqrt_pos.mpr p)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,sq_sqrt p.le,mul_comm]
    exact level_decay_sq u v
  have gl := mul_le_mul_of_nonneg_left le (sub_nonneg.mpr gap.le)
  have bl := (abs_le.mp (dr _ (one_level u v))).1
  have bu := (abs_le.mp (er _ (one_level u v))).2
  unfold layers
  rw [div_eq_mul_inv A] at bl
  rw [div_eq_mul_inv D] at bu
  linarith

theorem logistic_int (B : ℝ) :
    IntegrableOn logistic (Ioi B) ∧ (∫ v in Ioi B, logistic v) = log (1+exp (-B)) := by
  let f := fun v => -log (1+exp (-v))
  have der (x : ℝ) : HasDerivAt f (logistic x) x := by
    have q := ((((hasDerivAt_id' x).neg.exp).const_add 1).log (by positivity)).neg
    convert q using 1
    unfold logistic
    simp only [Pi.neg_apply,exp_neg]
    field_simp
    ring
  have lim : Tendsto f atTop (𝓝 0) := by
    simpa using (((tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by norm_num)).neg)
  have i := integrableOn_Ioi_deriv_of_nonneg (der B).continuousAt.continuousWithinAt
    (fun x _ => der x) (fun x _ => by unfold logistic; positivity) lim
  exact ⟨i,(integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => der x) i lim).trans (by simp [f])⟩

theorem slow_int (B : ℝ) : IntegrableOn slowExp (Ioi B) :=
  integrableOn_exp_mul_Ioi (by norm_num : -((1:ℝ)/4) < 0) B

end Pricing
