module

public import Excitation.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Real
namespace Excitation

variable {order : ℕ} {off full mat : EndChain order}
  {ratio price rate cap tax duration mass : ℝ}

def Connects (off full : EndChain order) (tax : ℝ) : Prop :=
  ∀ first last : EndChain order, ∃ bridgeMass bridge,
    Walk off full 1 bridgeMass bridge ∧
    exp (-tax) * ‖first‖ * ‖last‖ ≤ ‖last * bridge * first‖

def Slow (full : EndChain order) : Prop :=
  ∀ time ≥ 0, exp (-time) ≤ ‖evolve full time‖

def charge (ratio price rate duration mass : ℝ) : ℝ :=
  rate * duration - price * (mass - ratio * duration)

theorem charge_add (ratio price rate early late firstMass lastMass : ℝ) :
    charge ratio price rate (early + late) (firstMass + lastMass) =
      charge ratio price rate early firstMass + charge ratio price rate late lastMass := by
  unfold charge
  ring

def Envelope (off full : EndChain order) (ratio price rate cap : ℝ) : Prop :=
  ∀ duration mass mat, Walk off full duration mass mat →
    ‖mat‖ ≤ exp (cap + charge ratio price rate duration mass)

def BoundedGrowth (off full : EndChain order) (ratio price rate : ℝ) : Prop :=
  ∃ cap, Envelope off full ratio price rate cap

theorem Envelope.cap_nonneg (bound : Envelope off full ratio price rate cap) : 0 ≤ cap := by
  simpa [charge] using bound _ _ _ (Walk.zero off full)

theorem BoundedGrowth.coercive (bound : BoundedGrowth off full ratio price rate)
    (slow : Slow full) : price * (1 - ratio) ≤ rate + 1 := by
  obtain ⟨cap, bound⟩ := bound
  by_contra! high
  have positive := sub_pos.mpr high
  let time := (cap + 1) / (price * (1 - ratio) - (rate + 1))
  have hcap := bound.cap_nonneg
  have ht : 0 ≤ time := by unfold time; positivity
  have contradiction := Real.exp_le_exp.mp ((slow time ht).trans
    (bound _ _ _ (Walk.active off full ht)))
  have cancel : time * (price * (1 - ratio) - (rate + 1)) = cap + 1 := div_mul_cancel₀ _ positive.ne'
  unfold charge at contradiction
  linarith

theorem Connects.join (connections : Connects off full tax)
    {first last : EndChain order} {early late firstMass lastMass firstLog lastLog : ℝ}
    (left : Walk off full early firstMass first) (right : Walk off full late lastMass last)
    (large : exp firstLog ≤ ‖first‖) (large' : exp lastLog ≤ ‖last‖) :
    ∃ extra ∈ Icc (0 : ℝ) 1, ∃ combined,
      Walk off full (early + 1 + late) (firstMass + extra + lastMass) combined ∧
        exp (-tax + firstLog + lastLog) ≤ ‖combined‖ := by
  obtain ⟨extra, bridge, motion, lower⟩ := connections first last
  refine ⟨extra, motion.range, last * (bridge * first), ?_, ?_⟩
  · exact (left.append motion).append right
  · rw [exp_add, exp_add, ← mul_assoc last bridge first]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left large (exp_pos _).le) large'
      (exp_pos _).le (by positivity)).trans lower

theorem BoundedGrowth.sharp (bound : BoundedGrowth off full ratio price rate)
    (connections : Connects off full tax) (hr : ratio ≤ 1) (hp : 0 ≤ price) :
    Envelope off full ratio price rate (tax + rate + price) := by
  obtain ⟨cap, bound⟩ := bound
  intro duration mass mat path
  by_contra! high
  let excess := log ‖mat‖ - (tax + rate + price + charge ratio price rate duration mass)
  have positive : 0 < ‖mat‖ := (exp_pos _).trans high
  have gain : 0 < excess := sub_pos.mpr ((lt_log_iff_exp_lt positive).mpr high)
  have repeatable (count : ℕ) : ∃ time transmitted product, Walk off full time transmitted product ∧
      exp (count * excess + charge ratio price rate time transmitted) ≤ ‖product‖ := by
    induction count with
    | zero => exact ⟨0, 0, 1, Walk.zero _ _, by simp [charge]⟩
    | succ count ih =>
      obtain ⟨time, transmitted, product, motion, estimate⟩ := ih
      obtain ⟨extra, allowed, combined, joined, large⟩ := connections.join motion path estimate
        (exp_log positive).le
      refine ⟨_, _, _, joined, (exp_le_exp.mpr ?_).trans large⟩
      rw [Nat.cast_succ, charge_add, charge_add]
      have rate_bound : charge ratio price rate 1 extra ≤ rate + price := by
        unfold charge
        linarith [mul_nonneg hp allowed.1, mul_le_mul_of_nonneg_left hr hp]
      unfold excess
      linarith
  obtain ⟨count, high_count⟩ := exists_nat_gt (cap / excess)
  obtain ⟨time, transmitted, product, motion, estimate⟩ := repeatable count
  have contradiction := exp_le_exp.mp (estimate.trans (bound _ _ _ motion))
  linarith [(div_lt_iff₀ gain).mp high_count]

def Optimal (off full : EndChain order) (ratio price rate : ℝ) : Prop :=
  0 ≤ price ∧ BoundedGrowth off full ratio price rate ∧
    ∀ competitor ≥ 0, ∀ slope, BoundedGrowth off full ratio competitor slope → rate ≤ slope

theorem optimal_exists (hr : ratio < 1) (slow : Slow full) (connections : Connects off full tax) :
    ∃ price rate, Optimal off full ratio price rate := by
  let ceiling := ‖off‖ + ‖off - full‖
  let limit := (ceiling + 1) / (1 - ratio)
  let feasible := {pair : ℝ × ℝ | Envelope off full ratio pair.1 pair.2 (tax + pair.2 + pair.1)}
  have closed : IsClosed feasible := by
    simp only [feasible, Envelope, ofPred_forall]
    apply isClosed_iInter
    intro duration
    apply isClosed_iInter
    intro mass
    apply isClosed_iInter
    intro mat
    apply isClosed_iInter
    intro path
    apply isClosed_le continuous_const
    unfold charge
    fun_prop
  let domain := Icc ((0 : ℝ), (-1 : ℝ)) (limit, ceiling) ∩ feasible
  have hcap : 0 ≤ ceiling := by unfold ceiling; positivity
  have small : 0 < 1 - ratio := sub_pos.mpr hr
  have initial : BoundedGrowth off full ratio 0 ceiling := by
    refine ⟨0, fun duration mass mat path => ?_⟩
    simpa [charge, ceiling] using path.bound
  have start : (0, ceiling) ∈ domain := by
    refine ⟨⟨⟨le_rfl, show (-1 : ℝ) ≤ ceiling by linarith⟩,
      ⟨show (0 : ℝ) ≤ limit by unfold limit; positivity, le_rfl⟩⟩, ?_⟩
    exact initial.sharp connections hr.le le_rfl
  have compact : IsCompact domain := isCompact_Icc.inter_right closed
  obtain ⟨pair, member, minimum⟩ := compact.exists_isMinOn ⟨_, start⟩ continuous_snd.continuousOn
  refine ⟨pair.1, pair.2, member.1.1.1, ⟨_, member.2⟩, ?_⟩
  intro competitor hp slope bound
  rcases le_total ceiling slope with high | low
  · exact le_trans (member.1.2.2) high
  have restriction := bound.coercive slow
  have lower : -1 ≤ slope := by linarith [mul_nonneg hp small.le]
  have upper : competitor ≤ limit := (le_div_iff₀ small).mpr (by linarith)
  exact minimum (show (competitor, slope) ∈ domain from
    ⟨⟨⟨hp, lower⟩, ⟨upper, low⟩⟩, bound.sharp connections hr.le hp⟩)

end Excitation
