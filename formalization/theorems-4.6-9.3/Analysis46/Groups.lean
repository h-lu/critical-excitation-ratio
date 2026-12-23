module

public import Analysis46.PacketBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Excitation
variable {n : ℕ} {p : Fin n → ℂ} {w : Block} {L : List Block}

def mass (w : Block) : ℝ := mult w * w.1.re
def spread : List Block → Multiset ℂ
  | [] => 0
  | w::L => w.1 ::ₘ if w.2 then (conj w.1 ::ₘ spread L) else spread L

def Desc (L : List Block) := L.Pairwise (fun u v => ‖v.1‖ ≤ ‖u.1‖)

theorem spread_mem (hw : w ∈ L) : w.1 ∈ spread L := by
  induction L with
  | nil => simp at hw
  | cons a L ih =>
    rcases List.mem_cons.mp hw with rfl | h
    · simp [spread]
    rw [spread]
    split <;> simp [ih h]

theorem spread_mass (L : List Block) :
    ((spread L).map Complex.re).sum = (L.map mass).sum := by
  induction L with
  | nil => simp [spread]
  | cons w L ih =>
    rcases w with ⟨x,_|_⟩ <;> simp [spread,ih,mass,mult]
    ring

theorem spread_prod (L : List Block) (z : ℂ) :
    ((spread L).map (fun x => 1+x*z)).prod = added L z := by
  induction L with
  | nil => simp [spread]
  | cons w L ih =>
    rcases w with ⟨x,_|_⟩ <;> simp [spread,ih,factor,mul_assoc]

theorem pair_groups (S : Multiset ℂ) (h : S.map conj = S) :
    ∃ L : List Block, spread L = S ∧ Desc L ∧ ∀ w ∈ L, Exact w := by
  induction S using Multiset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S = 0
    · exact ⟨[],hn.symm,by simp [Desc],by simp⟩
    obtain ⟨x,hx,maximal⟩ := Multiset.exists_max_image (fun z : ℂ => ‖z‖) hn
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hx
    by_cases real : conj x = x
    · rw [Multiset.map_cons,real,Multiset.cons_inj_right] at h
      obtain ⟨K,e,d,v⟩ := ih T (Multiset.lt_cons_self ..) h
      refine ⟨(x,false)::K,by simp [spread,e],?_,?_⟩
      · refine List.pairwise_cons.mpr ⟨fun w hw => maximal w.1 ?_,d⟩
        exact Multiset.mem_cons_of_mem (e ▸ spread_mem hw)
      exact List.forall_mem_cons.mpr ⟨fun _ => Complex.conj_eq_iff_im.mp real,v⟩
    have mem := Multiset.mem_map_of_mem conj hx
    rw [h,Multiset.mem_cons] at mem
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem (mem.resolve_left real)
    rw [Multiset.map_cons,Multiset.map_cons,starRingEnd_self_apply,
      Multiset.cons_swap,Multiset.cons_inj_right,Multiset.cons_inj_right] at h
    obtain ⟨K,e,d,v⟩ := ih V ((Multiset.lt_cons_self V _).trans (Multiset.lt_cons_self ..)) h
    refine ⟨(x,true)::K,by simp [spread,e],?_,?_⟩
    · refine List.pairwise_cons.mpr ⟨fun w hw => maximal w.1 ?_,d⟩
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (e ▸ spread_mem hw))
    exact List.forall_mem_cons.mpr ⟨by simp [Exact],v⟩

theorem grouped {s : ℝ} (pair : Paired p) (h : ∀ j, Round s (p j)) :
    ∃ L, Desc L ∧ (∀ w ∈ L, Exact w ∧ Round s w.1) ∧
      (L.map mass).sum = ∑ j, (p j).re ∧ added L = packet p := by
  obtain ⟨L,e,d,v⟩ := pair_groups _ pair
  refine ⟨L,d,fun w hw => ⟨v w hw,?_⟩,?_,?_⟩
  · have mem := spread_mem hw
    rw [e,Multiset.mem_coe,List.mem_ofFn] at mem
    obtain ⟨j,eq⟩ := mem
    exact eq ▸ h j
  · rw [← spread_mass,e]
    simp [List.map_ofFn,List.sum_ofFn]
  funext z
  rw [← spread_prod,e]
  simp [List.map_ofFn,List.prod_ofFn,packet]

end Pricing
