module

public import Analysis46.Yosida
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {m : ℕ} {k : Gain m} {s c : ℝ}

structure Frame (k : Gain m) (s c : ℝ) where
  N : Gauge (X m)
  R : Op m
  V : Op m
  small : Small s
  pos : 0 < c
  hi : c ≤ 2
  off : Resolves N s c (A m) R
  onOp : Resolves N s 0 (B k) V
  flow : FlowCap N (B k) 0

theorem Growth.frame (h : Growth k c 0) (hs : Small s) (hi : c ≤ 2) :
    Nonempty (Frame k s c) := by
  obtain ⟨N,ha,hb⟩ := commonGrowth_iff.mp (growth_zero.mp h)
  obtain ⟨R,hr⟩ := resolve_exists ha hs hi
  obtain ⟨V,hv⟩ := resolve_exists hb hs (by norm_num)
  exact ⟨N,R,V,hs,h.price_pos,hi,hr,hv,hb⟩

namespace Frame

def col (f : Frame k s c) := f.R (actuator m)
def out (f : Frame k s c) := k.comp f.V
def drive (f : Frame k s c) := yosida s f.R
def brake (f : Frame k s c) := yosida s f.V
def kernel (f : Frame k s c) := impulse f.brake f.col f.out

theorem driven (f : Frame k s c) : FlowCap f.N f.drive (raisedPrice s c) :=
  f.off.flow f.small f.hi

theorem braked (f : Frame k s c) : FlowCap f.N f.brake 0 := by
  simpa only [brake,raisedPrice,zero_div] using f.onOp.flow f.small (by norm_num)

theorem col_ne (f : Frame k s c) : f.col ≠ 0 := f.off.ne (actuator_ne _)

theorem diff (f : Frame k s c) (x : X m) :
    f.R x - f.V x = s • (f.out x • f.col) := by
  have base : f.V x - s • B k (f.V x) =
      (f.V x - s • A m (f.V x)) + s • (k (f.V x) • actuator m) := by
    change f.V x - s • (A m (f.V x) - k (f.V x) • actuator m) = _
    rw [smul_sub,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  have e := congrArg f.R (f.onOp.right x)
  rw [base,map_add,f.off.left,map_smul,map_smul] at e
  exact sub_eq_iff_eq_add'.mpr e.symm

theorem rank (f : Frame k s c) : f.drive = f.brake + f.out.smulRight f.col := by
  apply ContinuousLinearMap.ext
  intro x
  change s⁻¹ • (f.R x - x) = s⁻¹ • (f.V x - x) + f.out x • f.col
  rw [← sub_eq_iff_eq_add',← smul_sub,sub_sub_sub_cancel_right,f.diff,inv_smul_smul₀ f.small.1.ne']

theorem read (f : Frame k s c) (x : X m) :
    |f.out x| * f.N.size f.col ≤ shiftBound s c * f.N.size x := by
  have hb : f.N.size (f.V x) ≤ f.N.size x := by simpa using f.onOp.bound x
  have b := (f.N.sub_le _ _).trans (add_le_add (f.off.bound x) hb)
  rw [f.diff,f.N.scale _ f.small.1.le,f.N.scale_abs] at b
  rw [shiftBound,div_mul_eq_mul_div,le_div_iff₀ f.small.1,add_mul,one_mul,mul_comm _ s]
  exact b

theorem read_loose (f : Frame k s c) (x : X m) : |f.out x| * f.N.size f.col ≤ 3/s * f.N.size x :=
  (f.read x).trans (mul_le_mul_of_nonneg_right (f.small.bound f.hi) (f.N.nonneg x))

theorem trace_upper (f : Frame k s c) : f.out f.col ≤ shiftBound s c :=
  (le_abs_self _).trans (le_of_mul_le_mul_right (f.read f.col) (f.N.positive f.col_ne))

theorem bound (f : Frame k s c) : ∀ t ≥ 0, |f.kernel t| ≤ 3/s :=
  pulse_bound f.braked f.col_ne f.read_loose

theorem valid (f : Frame k s c) : Kernel f.kernel :=
  ⟨(impulse_cont ..).continuousOn,3/s,f.bound⟩

theorem response (f : Frame k s c) (l : ℝ) (hl : 0 ≤ l) :
    S f.kernel l ≤ 3/s * Real.exp (raisedPrice s c*l) :=
  pulse_S f.braked f.driven
    (div_nonneg f.pos.le (by linarith [f.small.gap f.hi]))
    f.col_ne f.rank (div_nonneg (by norm_num) f.small.1.le) f.read_loose hl

end Frame

end Pricing
