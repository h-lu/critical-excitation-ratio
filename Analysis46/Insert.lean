module

public import Analysis46.TailSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
namespace Pricing

open Real
variable {L : ℕ → Block} {h : ℝ → ℝ} {a D C t : ℝ}

def slots (t : ℝ) := ⌈(t^90)⁻¹⌉₊
def copies (t : ℝ) := 256 * slots t
def budgetMass (a : ℝ) (L : ℕ → Block) (t : ℝ) := a + totalMass (rest L (t^90))
def moveMass (L : ℕ → Block) (t : ℝ) := count L (t^90) * t^100
def insertion (a : ℝ) (L : ℕ → Block) (t : ℝ) :=
  √((2*budgetMass a L t - moveMass L t)*t^100 / copies t)
def debit (a : ℝ) (L : ℕ → Block) (t : ℝ) :=
  moveMass L t + copies t * insertion a L t

/-- Quantitative hypotheses for matching through second order. -/
structure Settings (a : ℝ) (L : ℕ → Block) (C t : ℝ) : Prop where
  valid : Valid true L
  exponent : 1 < a
  unit : 1 ≤ C
  pos : 0 < t
  small : t ≤ 1
  thin : t^39 ≤ 1/4
  slow : 2*C*t^10 ≤ 1
  margin : 33*C*t^5 < min 1 (a-1)
  mass : budgetMass a L t ≤ C
  moves : moveMass L t ≤ C*t^10
  tail : squares (rest L (t^90)) ≤ C*t^90

theorem StrictPair.settings (g : StrictPair a D L h) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ t in rightZero, Settings a L C t := by
  have d := g.valid.density g.growth
  let C := max (max (1:ℝ) (a+totalMass L)) (max (2*(D-a)/π + 1) (2*(D-a+1)))
  have hi : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have cp := zero_lt_one.trans_le hi
  have p : 0 < min 1 (a-1) := lt_min zero_lt_one (sub_pos.mpr g.exponent)
  have nine : Tendsto (fun t : ℝ => t^90) rightZero rightZero := pow_right (by decide)
  refine ⟨C,hi,?_⟩
  filter_upwards [right_small,right_pow_lt (n := 39) (by decide) (by norm_num : (0:ℝ)<1/4),
    right_pow_lt (n := 10) (by decide) (by positivity : 0 < 1/(2*C)),
    right_pow_lt (n := 5) (by decide) (div_pos p (by positivity : 0 < 33*C)),
    nine.eventually d.bound,nine.eventually (square_tail_bound g.valid g.growth)]
    with t ts st md sl num sq
  refine ⟨g.valid,g.exponent,hi,ts.1,ts.2,st.le,
    (lt_div_iff₀' (by positivity : 0 < 2*C)).mp md |>.le,
    (lt_div_iff₀' (by positivity : 0 < 33*C)).mp sl,?_,?_,?_⟩
  · exact (add_le_add le_rfl (total_ge g.valid _)).trans
      ((le_max_right ..).trans (le_max_left ..))
  · rw [moveMass,show count L (t^90)*t^100 = t^90*count L (t^90)*t^10 by ring]
    exact mul_le_mul_of_nonneg_right (num.trans ((le_max_left ..).trans (le_max_right ..)))
      (by positivity)
  exact sq.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
    (by positivity))

theorem slots_pos (ht : 0 < t) : 0 < (slots t:ℝ) :=
  lt_of_lt_of_le (by positivity : 0 < (t^90)⁻¹) (Nat.le_ceil _)

theorem copies_pos (ht : 0 < t) : 0 < (copies t:ℝ) := by
  rw [copies,Nat.cast_mul]
  have := slots_pos ht
  positivity

theorem copies_le (ht : 0 < t) (ts : t ≤ 1) : (copies t:ℝ) ≤ 512*(t^90)⁻¹ := by
  have h : 1 ≤ (t^90)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ ht.le ts)
  have v : (slots t:ℝ) < (t^90)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [copies,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem copies_ge (ht : 0 < t) : (t^90)⁻¹ ≤ (copies t:ℝ) := by
  rw [copies,Nat.cast_mul,Nat.cast_ofNat]
  have l : (t^90)⁻¹ ≤ (slots t:ℝ) := Nat.le_ceil _
  exact l.trans (le_mul_of_one_le_left (slots_pos ht).le (by norm_num))

namespace Settings

variable (g : Settings a L C t)
include g

theorem positive : 0 < C := zero_lt_one.trans_le g.unit

theorem high : 1 < budgetMass a L t :=
  g.exponent.trans_le (le_add_of_nonneg_right (total_nonneg (g.valid.rest (pow_pos g.pos _))))

omit g in
theorem moves_nn (L : ℕ → Block) (t : ℝ) : 0 ≤ moveMass L t :=
  mul_nonneg (count_nonneg _ _) (by positivity)

theorem room : 1 ≤ 2*budgetMass a L t - moveMass L t := by
  linarith [g.high,g.moves,g.slow]

theorem ins_pos : 0 < insertion a L t := by
  have u := zero_lt_one.trans_le g.room
  have := copies_pos g.pos
  have ht := g.pos
  unfold insertion
  positivity

theorem balance : (copies t:ℝ)*insertion a L t ^ 2 =
    (2*budgetMass a L t - moveMass L t)*t^100 := by
  have u := zero_lt_one.trans_le g.room
  have k := copies_pos g.pos
  rw [insertion,sq_sqrt (by positivity),mul_div_cancel₀ _ k.ne']

theorem quadratic : t^100 ≤ (copies t:ℝ)*insertion a L t ^ 2 ∧
    (copies t:ℝ)*insertion a L t ^ 2 ≤ 2*C*t^100 := by
  rw [g.balance]
  exact ⟨le_mul_of_one_le_left (by positivity) g.room,
    mul_le_mul_of_nonneg_right (by linarith [g.mass,moves_nn L t]) (by positivity)⟩

theorem ins_le : insertion a L t ≤ t^90 := by
  have ht := g.pos
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (copies_pos ht)
  refine g.quadratic.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (copies_ge ht)
    (sq_nonneg (t^90))))
  rw [show 2*C*t^100 = 2*C*t^10*t^90 by ring,inv_mul_eq_div,
    sq (t^90),mul_div_cancel_right₀ _ (by positivity)]
  exact mul_le_of_le_one_left (by positivity) g.slow

theorem charge : (copies t:ℝ) * insertion a L t ≤ 32*C*t^5 := by
  have ht := g.pos
  have cp := g.positive
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (copies t:ℝ),mul_assoc]
  refine (mul_le_mul (copies_le ht g.small) g.quadratic.2 (by positivity) (by positivity)).trans ?_
  rw [show 512*(t^90)⁻¹*(2*C*t^100) = 1024*C*t^10 by field_simp; ring]
  nlinarith only [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right cp.le g.unit)
    (by positivity : 0 ≤ t^10)]

theorem debit_upper : debit a L t ≤ 33*C*t^5 := by
  have cp := g.positive
  have e := pow_le_pow_of_le_one g.pos.le g.small (show 5 ≤ (10:ℕ) by decide)
  unfold debit
  linarith [g.charge,g.moves,mul_le_mul_of_nonneg_left e cp.le]

theorem debit_lt : debit a L t < min 1 (a-1) := g.debit_upper.trans_lt g.margin

end Settings

theorem StrictPair.debit_limit (g : StrictPair a D L h) :
    Tendsto (debit a L) rightZero (𝓝 0) := by
  obtain ⟨C,_,ev⟩ := g.settings
  have lim : Tendsto (fun t => 33*C*t^5) rightZero (𝓝 0) := by
    simpa using (right_zero.pow 5).const_mul (33*C)
  refine squeeze_zero' ?_ (ev.mono fun _ h => h.debit_upper) lim
  filter_upwards [ev] with t b
  exact add_nonneg (Settings.moves_nn L t) (mul_nonneg (Nat.cast_nonneg _) b.ins_pos.le)

def amended (a : ℝ) (L : ℕ → Block) (t : ℝ) : ℕ → Block :=
  attach (relocate L (t^90) (t^100)) (insertion a L t) (copies t)

theorem Settings.amended_valid (g : Settings a L C t) : Valid true (amended a L t) :=
  (g.valid.relocate (pow_pos g.pos _) (pow_pos g.pos _)).attach g.ins_pos _

theorem StrictPair.amended_density (g : StrictPair a D L h) (e : Settings a L C t) :
    Density (amended a L t) (2*(D-a)/π) :=
  ((g.valid.density g.growth).relocate g.valid (pow_pos e.pos _) (pow_pos e.pos _).le).attach
    (g.valid.relocate (pow_pos e.pos _) (pow_pos e.pos _)) e.ins_pos _

def replacement (a : ℝ) (L : ℕ → Block) (t : ℝ) :=
  product (a - debit a L t) (amended a L t)

def altered (a : ℝ) (L : ℕ → Block) (t : ℝ) (z : ℂ) := (replacement a L t z)⁻¹
def reference (a : ℝ) (L : ℕ → Block) (t : ℝ) (z : ℂ) := (product a L (warp (t^100) z))⁻¹


end Pricing
