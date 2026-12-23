module

public import Analysis46.Compensate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {a b r s c α β : ℝ} {z : ℂ}

def additions (L : ℕ → Block) (c s r : ℝ) :=
  ((cut L r).toList.map (fun j => pushReal (s*r) (L j))) ++
    List.replicate (extraCount L c r) ((r:ℂ),false)

def eraseSet (b α r : ℝ) := cut (model b) (α*r)

def exchange (a b : ℝ) (L : ℕ → Block) (α c s r : ℝ) :=
  source a b (eraseSet b α r) (additions L c s r)

theorem additions_weight (L : ℕ → Block) (c s r : ℝ) :
    weight (additions L c s r) = degree L r + extraCount L c r := by
  rw [additions,weight_append,weight,weight,List.map_map,List.map_replicate,
    List.sum_replicate,Finset.sum_map_toList]
  simp [degree,Function.comp_def,mult,pushReal]

theorem additions_prod (L : ℕ → Block) (c s r : ℝ) (z : ℂ) :
    added (additions L c s r) z = retained L r (s*r) z * (1+r*z)^extraCount L c r := by
  rw [additions,added_append,added,added,List.map_map,List.map_replicate,
    List.prod_replicate,Finset.prod_map_toList]
  simp [retained,factor]

theorem erasures_prod (b α r : ℝ) (z : ℂ) :
    removed (eraseSet b α r) (mu b) z = retained (model b) (α*r) 0 z := by
  simp [retained,eraseSet,removed,model,pushReal]

theorem model_empty (hp : 0 < α) (hr : 0 < r) : eraseSet 0 α r = ∅ := by
  have p := mul_pos hp hr
  ext j
  rw [eraseSet,(model_valid le_rfl).cut_mem p]
  simp [model,mu,not_le.mpr p]

theorem exchange_data (v : Valid true L) (ha : 1 < a) (hb : 0 ≤ b) (tot : 2 ≤ a+b)
    (hp : 0 < α) (hs : 0 < s) (hr : 0 < r) (sep : Separated L (model b) α c r) :
    Data a b (eraseSet b α r) (additions L c s r) := by
  refine ⟨ha,hb,tot,fun e => by rw [e,model_empty hp hr],?_,?_⟩
  · have le := sep.1
    rw [model_count hb (mul_pos hp hr),← v.degree hr] at le
    rw [additions_weight]
    exact le_trans (by unfold eraseSet; exact_mod_cast le) (Nat.le_add_right _ _)
  intro w hw
  simp only [additions,List.mem_append,List.mem_map,List.mem_replicate] at hw
  rcases hw with ⟨j,_,rfl⟩|⟨_,rfl⟩
  · exact v.pushed (mul_pos hs hr) j
  exact realBlock hr

theorem Data.source_formula {E : Finset ℕ} {A : List Block} (u : Data a b E A)
    (hz : 1+z ≠ 0) : source a b E A z =
      (twin a b z)⁻¹ * removed E (mu b) z * (added A z)⁻¹ := by
  rw [source,straight,zero_mul,add_zero,div_pow,one_pow,deletions,insertions,
    ← u.balance,pow_add,one_div]
  generalize hX : (1+z)^excess E A = X
  generalize hY : (1+z)^(2*E.card) = Y
  have nx : X ≠ 0 := hX ▸ pow_ne_zero _ hz
  have ny : Y ≠ 0 := hY ▸ pow_ne_zero _ hz
  rw [div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem exchange_eq (u : Data a b (eraseSet b α r) (additions L c s r)) (hz : 1+z ≠ 0) :
    exchange a b L α c s r z = (twin a b z)⁻¹ * retained (model b) (α*r) 0 z *
      (retained L r (s*r) z * (1+r*z)^extraCount L c r)⁻¹ := by
  rw [exchange,u.source_formula hz,erasures_prod,additions_prod]

theorem exchange_norm (u : Data a b (eraseSet b α r) (additions L c s r)) (hz : z ∈ half) :
    ‖exchange a b L α c s r z‖ = ‖twin a b z‖⁻¹ * ‖retained (model b) (α*r) 0 z‖ /
      (‖retained L r (s*r) z‖ * ‖(1+r*z)^extraCount L c r‖) := by
  rw [exchange_eq u (Excitation.one_plus_ne hz),norm_mul,norm_mul,norm_inv,norm_inv,norm_mul,
    div_eq_mul_inv]

end Pricing
