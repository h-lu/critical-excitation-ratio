module

public import Mathlib.Computability.Partrec
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# The critical excitation ratio for arbitrarily fast stabilization

Theorem 1.1 of Haibo Lu, version 1.0.0, 2026-12-23. A single sequence
classifies arbitrarily fast decay for every controllable real single-input
pair. The scaled loss converges to a number strictly above one. A total
algorithm encloses both the limit and an entire tail at each rational precision.
The final declaration records the independently specified statement. The theorem is proved in Solution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Excitation

/-- The real Euclidean state space in the specified dimension. -/
abbrev State (dim : ℕ) := EuclideanSpace ℝ (Fin dim)

/-- A constant real square matrix acting on the state space. -/
abbrev Plant (dim : ℕ) := State dim →L[ℝ] State dim

/-- A constant real feedback row. -/
abbrev Row (dim : ℕ) := State dim →L[ℝ] ℝ

variable {dim : ℕ}

/-- Kalman controllability of a single input. The first dim iterates of the
input column are linearly independent, hence form a basis. -/
def Controllable (plant : Plant dim) (input : State dim) : Prop :=
  LinearIndependent ℝ (fun idx : Fin dim => (plant ^ idx.val) input)

/-- A Lebesgue measurable signal on the nonnegative half-line with values
in the unit interval at every nonnegative time. Negative times are unused. -/
def Signal (signal : ℝ → ℝ) : Prop :=
  AEMeasurable signal (volume.restrict (Ici 0)) ∧
    ∀ time ≥ 0, signal time ∈ Icc (0 : ℝ) 1

/-- Persistent excitation (1.1) tests every sliding window of the given length. -/
def PE (window ratio : ℝ) (signal : ℝ → ℝ) : Prop :=
  Signal signal ∧ ∀ start ≥ 0,
    ratio * window ≤ ∫ time in start..start + window, signal time

/-- Integral form of (1.2) with a prescribed initial state. The identity on
all subintervals specifies the absolutely continuous solution. -/
def Trajectory (plant : Plant dim) (input : State dim) (gain : Row dim)
    (signal : ℝ → ℝ) (start stop : ℝ) (initial : State dim) (path : ℝ → State dim) : Prop :=
  ContinuousOn path (Icc start stop) ∧ path start = initial ∧
    ∀ left right, start ≤ left → left ≤ right → right ≤ stop →
      path right - path left = ∫ time in left..right,
        plant (path time) - (signal time * gain (path time)) • input

/-- Uniform bound (1.3) in Euclidean norm, tested on every initial vector.
The gain and finite prefactor precede the signal and both time quantifiers.
Existence of the solution is required alongside the estimate. -/
def Attainable (plant : Plant dim) (input : State dim) (window ratio rate : ℝ) : Prop :=
  ∃ (gain : Row dim) (prefactor : ℝ), 0 ≤ prefactor ∧
    ∀ signal, PE window ratio signal → ∀ start stop, 0 ≤ start → start ≤ stop →
      ∀ initial : State dim,
        (∃ path, Trajectory plant input gain signal start stop initial path) ∧
        ∀ path, Trajectory plant input gain signal start stop initial path →
          ‖path stop‖ ≤ prefactor * Real.exp (-rate * (stop - start)) * ‖initial‖

/-- Every real target rate is attainable, with new feedback allowed at each rate.
This is equivalent to the supremum of attainable rates being positive infinity. -/
def ArbitrarilyFast (plant : Plant dim) (input : State dim) (window ratio : ℝ) : Prop :=
  ∀ rate : ℝ, Attainable plant input window ratio rate

/-- Equation (1.4), including the dimension-one endpoint, positivity from
dimension two onwards and the finite upper bound at equality. -/
def Critical (gamma : ℕ → ℝ) : Prop :=
  gamma 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      gamma dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < gamma dim) ∧
      ∀ (plant : Plant dim) (input : State dim), Controllable plant input →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            ArbitrarilyFast plant input window ratio ↔ gamma dim < ratio) ∧
          ∃ bound : ℝ, ∀ rate : ℝ,
            Attainable plant input window (gamma dim) rate → rate ≤ bound

/-- Lower and upper numerators, common denominator and first dimension. -/
abbrev BracketCode := ℕ × ℕ × ℕ × ℕ

/-- A closed rational interval of strictly smaller length than the requested
precision containing the limit and every scaled loss from its first index on. -/
def Encloses (gamma : ℕ → ℝ) (limit : ℝ) (tolerance : ℚ) (output : BracketCode) : Prop :=
  let (leftNum, rightNum, denom, first) := output
  let lower : ℚ := leftNum / (denom : ℚ)
  let upper : ℚ := rightNum / (denom : ℚ)
  0 < denom ∧ 0 < first ∧ lower ≤ upper ∧ upper - lower < tolerance ∧
    limit ∈ Icc (lower : ℝ) (upper : ℝ) ∧
    ∀ dim : ℕ, first ≤ dim →
      (dim : ℝ) * (1 - gamma dim) ∈ Icc (lower : ℝ) (upper : ℝ)

/-- One total computable function works on every representation of a positive
rational as the quotient of two positive natural numbers. -/
def Effective (gamma : ℕ → ℝ) (limit : ℝ) : Prop :=
  ∃ algorithm : ℕ × ℕ → BracketCode, Computable algorithm ∧
    ∀ numerator denominator : ℕ, 0 < numerator → 0 < denominator →
      Encloses gamma limit (numerator / (denominator : ℚ)) (algorithm (numerator, denominator))

/-- The whole of Theorem 1.1. The thresholds, limit in (1.5), and effective
enclosures all refer to the same sequence and the same real limit. -/
def MainResult : Prop :=
  ∃ (gamma : ℕ → ℝ) (limit : ℝ), Critical gamma ∧ 1 < limit ∧
    Filter.Tendsto (fun dim : ℕ => (dim : ℝ) * (1 - gamma dim))
      Filter.atTop (nhds limit) ∧
    Effective gamma limit

end Excitation

theorem Excitation.theorem_1_1 : Excitation.MainResult := by sorry


/-! Theorems 4.6 and 9.3, Haibo Lu, v1.0.0. Positive dimensions are written m+1.
Finite lists use zero padding. All time-domain expressions use only nonnegative times. -/

open MeasureTheory Set

open Filter Topology
open scoped ComplexConjugate ENNReal
namespace Pricing

/-- The real Euclidean state space in the specified dimension. -/
abbrev State (dim : ℕ) := EuclideanSpace ℝ (Fin dim)

/-- A constant real square matrix acting on the state space. -/
abbrev Plant (dim : ℕ) := State dim →L[ℝ] State dim

/-- A constant real feedback row. -/
abbrev Row (dim : ℕ) := State dim →L[ℝ] ℝ

variable {dim : ℕ}

/-- Kalman controllability of a single input. The first dim iterates of the
input column are linearly independent, hence form a basis. -/
def Controllable (plant : Plant dim) (input : State dim) : Prop :=
  LinearIndependent ℝ (fun idx : Fin dim => (plant ^ idx.val) input)

/-- A Lebesgue measurable signal on the nonnegative half-line with values
in the unit interval at every nonnegative time. Negative times are unused. -/
def Signal (signal : ℝ → ℝ) : Prop :=
  AEMeasurable signal (volume.restrict (Ici 0)) ∧
    ∀ time ≥ 0, signal time ∈ Icc (0 : ℝ) 1

/-- Persistent excitation (1.1) tests every sliding window of the given length. -/
def PE (window ratio : ℝ) (signal : ℝ → ℝ) : Prop :=
  Signal signal ∧ ∀ start ≥ 0,
    ratio * window ≤ ∫ time in start..start + window, signal time

/-- Integral form of (1.2) with a prescribed initial state. The identity on
all subintervals specifies the absolutely continuous solution. -/
def Trajectory (plant : Plant dim) (input : State dim) (gain : Row dim)
    (signal : ℝ → ℝ) (start stop : ℝ) (initial : State dim) (path : ℝ → State dim) : Prop :=
  ContinuousOn path (Icc start stop) ∧ path start = initial ∧
    ∀ left right, start ≤ left → left ≤ right → right ≤ stop →
      path right - path left = ∫ time in left..right,
        plant (path time) - (signal time * gain (path time)) • input

/-- Uniform bound (1.3) in Euclidean norm, tested on every initial vector.
The gain and finite prefactor precede the signal and both time quantifiers.
Existence of the solution is required alongside the estimate. -/
def Attainable (plant : Plant dim) (input : State dim) (window ratio rate : ℝ) : Prop :=
  ∃ (gain : Row dim) (prefactor : ℝ), 0 ≤ prefactor ∧
    ∀ signal, PE window ratio signal → ∀ start stop, 0 ≤ start → start ≤ stop →
      ∀ initial : State dim,
        (∃ path, Trajectory plant input gain signal start stop initial path) ∧
        ∀ path, Trajectory plant input gain signal start stop initial path →
          ‖path stop‖ ≤ prefactor * Real.exp (-rate * (stop - start)) * ‖initial‖

/-- Every real target rate is attainable, with new feedback allowed at each rate.
This is equivalent to the supremum of attainable rates being positive infinity. -/
def ArbitrarilyFast (plant : Plant dim) (input : State dim) (window ratio : ℝ) : Prop :=
  ∀ rate : ℝ, Attainable plant input window ratio rate

/-- Equation (1.4), including the dimension-one endpoint, positivity from
dimension two onwards and the finite upper bound at equality. -/
def Critical (gamma : ℕ → ℝ) : Prop :=
  gamma 1 = 0 ∧
    ∀ dim : ℕ, 0 < dim →
      gamma dim ∈ Ico (0 : ℝ) 1 ∧ (2 ≤ dim → 0 < gamma dim) ∧
      ∀ (plant : Plant dim) (input : State dim), Controllable plant input →
        ∀ window : ℝ, 0 < window →
          (∀ ratio ∈ Icc (0 : ℝ) 1,
            ArbitrarilyFast plant input window ratio ↔ gamma dim < ratio) ∧
          ∃ bound : ℝ, ∀ rate : ℝ,
            Attainable plant input window (gamma dim) rate → rate ≤ bound

/-- The chain in dimension m+1. -/
abbrev X (m : ℕ) := Fin (m + 1) → ℝ
/-- A single real row for the chain. -/
abbrev Gain (m : ℕ) := X m →L[ℝ] ℝ
/-- Endomorphisms in chain coordinates. -/
abbrev Op (m : ℕ) := X m →L[ℝ] X m
variable {m : ℕ}
/-- The open-loop generator J + I/(m+1) in (2.2). -/
def A (m : ℕ) : Op m :=
  ContinuousLinearMap.pi (Fin.lastCases (motive := fun _ => Gain m) 0
    (fun i => ContinuousLinearMap.proj i.succ)) + (1 / ((m + 1 : ℕ) : ℝ)) • (1 : Op m)
/-- The closed-loop generator A - e k, with input in the last coordinate. -/
def B (k : Gain m) := A m - k.smulRight (Pi.single (Fin.last m) (1 : ℝ))
/-- The bounds (2.3) in one real norm with additional common decay δ. -/
def Growth (k : Gain m) (c δ : ℝ) : Prop :=
  ∃ size : X m → ℝ, @NormedSpace.Core ℝ (X m) _ _ _ ⟨size⟩ ∧
    ∀ t ≥ (0 : ℝ), ∀ x,
      size (NormedSpace.exp (t • A m) x) ≤ Real.exp ((c - δ) * t) * size x ∧
      size (NormedSpace.exp (t • B k) x) ≤ Real.exp (-δ * t) * size x
/-- The infimum c_(m+1) over feasible rows and norms. -/
def price (m : ℕ) : ℝ := sInf {c | ∃ k : Gain m, Growth k c 0}

/-- Bounded continuous real kernel on the half-line. -/
def Kernel (h : ℝ → ℝ) : Prop := ContinuousOn h (Ici 0) ∧ ∃ M : ℝ, ∀ t ≥ 0, |h t| ≤ M
/-- Volterra solution (3.1) for the lost fraction u on [s,t]. -/
def Response (h u : ℝ → ℝ) (s t : ℝ) (r : ℝ → ℝ) : Prop :=
  ContinuousOn r (Icc s t) ∧ ∀ x ∈ Icc s t,
    r x = h (x - s) + ∫ v in s..x, h (x - v) * u v * r v
/-- (3.2) has arbitrary measurable controls, unbounded elapsed time and total loss at most l. -/
def S (h : ℝ → ℝ) (l : ℝ) : ℝ :=
  sSup {v | ∃ s t u r, 0 ≤ s ∧ s ≤ t ∧ Signal u ∧ (∫ x in s..t, u x) ≤ l ∧
    Response h u s t r ∧ v = |r t|}
/-- Growth per unit of loss (3.3). -/
def cost (h : ℝ → ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∃ M : ℝ, ∀ l ≥ 0, S h l ≤ M * Real.exp (c * l)}
/-- The one-sided Laplace integral. -/
def laplace (h : ℝ → ℝ) (z : ℂ) := ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * (h t : ℂ)

/-- One real singleton (false) or one conjugate pair (true), with repetitions allowed. -/
abbrev Block := ℂ × Bool
/-- Multiplicity of a block. -/
def mult (w : Block) : ℕ := if w.2 then 2 else 1
/-- The factor contributed by a block in the reciprocal variable. -/
def factor (w : Block) (z : ℂ) :=
  (1 + w.1 * z) * (if w.2 then 1 + conj w.1 * z else 1)
/-- Positions of the deletions in (4.4). The conjugate is deleted with each position. -/
def mu (b : ℝ) (j : ℕ) : ℂ := b / (1 - Complex.I * Real.pi * ((j : ℂ) + 1 / 2))
/-- Rational parameters for the family F₀ in Definition 4.2. -/
def RationalData (a b : ℝ) (E : Finset ℕ) (L : List Block) : Prop :=
  1 < a ∧ 0 ≤ b ∧ 2 ≤ a + b ∧ (b = 0 → E = ∅) ∧
  2 * E.card ≤ (L.map mult).sum ∧ a ∈ Set.range Rat.cast ∧ b ∈ Set.range Rat.cast ∧
  ∀ w ∈ L, 0 < w.1.re ∧ (w.2 = false → w.1.im = 0) ∧
    w.1.re ∈ Set.range Rat.cast ∧ w.1.im ∈ Set.range Rat.cast
/-- The entire function in (4.4). The identity is multiplied through by the
deletion factors, so it also applies at their zeros. -/
def IsTrial (a b : ℝ) (E : Finset ℕ) (L : List Block) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ z : ℂ, F z * ∏ j ∈ E, factor (mu b j, true) z =
    Complex.exp (a * z) * (Complex.cosh (1 + b * z) / Complex.cosh 1) *
      (L.map fun w => factor w z).prod
/-- The continuous bounded inverse kernel specified by its Laplace transform. -/
def Inverse (f : ℂ → ℂ) (h : ℝ → ℝ) : Prop :=
  Kernel h ∧ ∀ z : ℂ, 0 < z.re → 1 - laplace h z = (f z⁻¹)⁻¹
/-- The subtracted boundary transform in (4.2). Its value at zero is immaterial. -/
def boundary (F : ℂ → ℂ) (y : ℝ) : ℂ :=
  let z := (y : ℂ) * Complex.I
  1 - (F z⁻¹)⁻¹ - deriv F 0 / (1 + z)
/-- Formula (4.2) for the real kernel on the full nonnegative half-line. -/
def FromFormula (F : ℂ → ℂ) (h : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, (h t : ℂ) =
    deriv F 0 * Complex.exp (-(t : ℂ)) + ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ y : ℝ, Complex.exp (↑(y*t) * Complex.I) * boundary F y
/-- The set of scalar trials in (4.11), using (4.2) directly. -/
def trials : Set ℝ :=
  {x | ∃ a b E L F h, RationalData a b E L ∧ IsTrial a b E L F ∧ FromFormula F h ∧
    ∃ l : ℕ, 1 ≤ l ∧ x = Real.log (1 + (l : ℝ) * S h l) / l}
/-- Independent definition (4.11). -/
def starPrice := sInf trials

/-- Conjugation-invariant finite or countable list satisfying the summability in (4.7).
Zero entries are neutral padding. Strict means that nonzero entries are in the open right half-plane. -/
def Valid (strict : Bool) (L : ℕ → Block) : Prop :=
  (∀ j, (0 ≤ (L j).1.re ∧ (strict = true → (L j).1 ≠ 0 → 0 < (L j).1.re)) ∧
    ((L j).2 = false → (L j).1.im = 0)) ∧
  Summable (fun j => (L j).1.re + ‖(L j).1‖ ^ 2)
/-- The grouped product in (4.7). -/
def product (a : ℝ) (L : ℕ → Block) (z : ℂ) :=
  Complex.exp (a * z) * ∏' j, factor (L j) z
/-- The class H of Definition 4.3, including the full estimate (4.9). -/
def Admissible (f : ℂ → ℂ) (h : ℝ → ℝ) : Prop :=
  (∃ a L, 1 ≤ a ∧ Valid true L ∧ f = product a L) ∧ Inverse f h ∧
    ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖(f z)⁻¹‖ ≤ K * (1 + ‖z‖)^2 * Real.exp (-2 * z.re)

/-- Theorem 4.6. The trial kernels are uniquely determined on the half-line.
The two infima agree with the full price limit. For every threshold sequence
of the original systems, the limit C_* in (1.5) is the reciprocal of (4.11). -/
def Theorem46 : Prop :=
  (∀ a b E L, RationalData a b E L →
    ∃ F h, IsTrial a b E L F ∧ Inverse F h ∧ FromFormula F h ∧
      Integrable (boundary F) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ g, FromFormula F g ↔ Inverse F g) ∧
      ∀ G g, IsTrial a b E L G → Inverse G g → G = F ∧ EqOn g h (Ici 0)) ∧
  (∀ m, IsGLB {c | ∃ k : Gain m, Growth k c 0} (price m)) ∧
  trials.Nonempty ∧ IsGLB trials starPrice ∧ 0 < starPrice ∧ Tendsto price atTop (𝓝 starPrice) ∧
  (∃ f h, Admissible f h) ∧ IsGLB {v | ∃ f h, Admissible f h ∧ v = cost h} starPrice ∧
  starPrice < 1 ∧ 1 < 1 / starPrice ∧ (∃ gamma, Critical gamma) ∧
  ∀ gamma, Critical gamma →
    (∀ m, price m = 1 / (((m+1 : ℕ) : ℝ) * (1 - gamma (m+1)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - gamma n)) atTop (𝓝 (1 / starPrice)) ∧
    ∀ C : ℝ, Tendsto (fun n : ℕ => (n : ℝ) * (1 - gamma n)) atTop (𝓝 C) → C = 1 / starPrice

/-- The quotient F_(m+1) in (9.1), from the actual closed-loop matrix. -/
def quotient (k : Gain m) (z : ℂ) : ℂ :=
  let D : Matrix (Fin (m+1)) (Fin (m+1)) ℂ := Matrix.of fun i j => (B k (Pi.single j 1) i : ℂ)
  (1 - z • D).det / (1 - z / ((m+1 : ℕ) : ℂ)) ^ (m+1)
/-- Normalization at one, used only in dimensions at least two. -/
def normalized (k : Gain m) (z : ℂ) := quotient k z / quotient k 1
/-- Local uniform convergence, including eventual absence of the pole on each compact set. -/
def LocalLimit (d : ℕ → ℕ) (k : ∀ i, Gain (d i)) (f : ℂ → ℂ) : Prop :=
  TendstoLocallyUniformly (fun i => normalized (k i)) f atTop ∧
    ∀ K : Set ℂ, IsCompact K → ∀ᶠ i in atTop, ∀ z ∈ K,
      (1 - z / ((d i + 1 : ℕ) : ℂ)) ^ (d i + 1) ≠ 0
/-- A limit along arbitrary dimensions d(i)+1 tending to infinity and feasible prices tending to c_*. -/
def OptimalLimit (f : ℂ → ℂ) : Prop :=
  ∃ (d : ℕ → ℕ) (k : ∀ i, Gain (d i)) (c : ℕ → ℝ), Tendsto d atTop atTop ∧
    Tendsto c atTop (𝓝 starPrice) ∧
    (∀ i, 0 < d i ∧ Growth (k i) (c i) 0 ∧ quotient (k i) 1 ≠ 0) ∧ LocalLimit d k f
/-- Realization at every sufficiently large integer dimension, with strict margins. -/
def Realized (f : ℂ → ℂ) : Prop :=
  ∃ (k : ∀ m, Gain m) (c : ℕ → ℝ), Tendsto c atTop (𝓝 starPrice) ∧
    (∀ᶠ m in atTop, 0 < m ∧ quotient (k m) 1 ≠ 0 ∧ ∃ δ > 0, Growth (k m) (c m) δ) ∧
    LocalLimit id k f
/-- Equation (9.3), including the possible pole at infinity. -/
def Represents (f : ℂ → ℂ) (p : ℕ) (a : ℝ) (L : ℕ → Block) : Prop :=
  p ≤ 1 ∧ 1 ≤ a ∧ Valid false L ∧ ∀ z, f z = z^p * product a L z / product a L 1
/-- The limit on the positive real axis, read literally as in (9.5). -/
def RealType (f : ℂ → ℂ) (D : ℝ) : Prop :=
  Tendsto (fun x : ℝ => Real.log (f x).re / x) atTop (𝓝 D)
/-- Shifted response (9.6). -/
def Shifted (f : ℂ → ℂ) (s : ℝ) (h : ℝ → ℝ) : Prop :=
  Kernel h ∧ ∀ z : ℂ, 0 < z.re → 1 - laplace h z = f s / f (s + z⁻¹)
/-- Definition 9.2 uses existence for all sufficiently small positive shifts. -/
def Profile (f : ℂ → ℂ) : Prop :=
  (∃ p a L, Represents f p a L) ∧ (∃ D, 2 ≤ D ∧ RealType f D) ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ h, Shifted f s h
/-- Cost of the shifted kernel, unique on the half-line. Only small positive s are used. -/
def shiftedCost (f : ℂ → ℂ) (s : ℝ) := sInf {c | ∃ h, Shifted f s h ∧ c = cost h}
/-- Action in Definition 9.2, allowing an infinite lower limit. -/
def action (f : ℂ → ℂ) : ℝ≥0∞ :=
  liminf (fun s => ENNReal.ofReal (shiftedCost f s)) (𝓝[>] (0 : ℝ))
/-- Minimization over the entire class P. -/
def Minimizer (f : ℂ → ℂ) := Profile f ∧ ∀ g, Profile g → action f ≤ action g
/-- Index sets count entries (including repetitions), not distinct values. -/
def poleIndices (L : ℕ → Block) (r : ℝ) : Set (Σ j, Fin (mult (L j))) :=
  {u | r ≤ ‖(L u.1).1‖}
/-- Complete conclusion of Theorem 9.3, with (9.8) for every product representation. -/
def Theorem93 : Prop :=
  IsLeast (action '' {f | Profile f}) (ENNReal.ofReal starPrice) ∧
  (∀ f, Minimizer f ↔ OptimalLimit f) ∧
  ∀ f, Minimizer f → Realized f ∧
    (∀ s ∈ Ioo (0 : ℝ) (1/4), (∃ h, Shifted f s h) ∧
      ∀ h, Shifted f s h → starPrice ≤ cost h ∧ cost h ≤ starPrice / (1 - s * starPrice)) ∧
    (∀ x : ℝ, 0 < x → 0 < (f x).re ∧ (f x).im = 0) ∧
    (∀ p a L D, Represents f p a L → RealType f D →
      (∀ r > 0, (poleIndices L r).Finite) ∧
      Tendsto (fun r => Real.pi * r / 2 * (poleIndices L r).ncard) (𝓝[>] 0) (𝓝 (D - a)) ∧
      a = max 1 (2 - (D - a))) ∧
    Tendsto (shiftedCost f) (𝓝[>] 0) (𝓝 starPrice) ∧
    ∀ h : ℝ → ℝ → ℝ, (∀ᶠ s in 𝓝[>] (0:ℝ), Shifted f s (h s)) →
      Tendsto (fun s => cost (h s)) (𝓝[>] 0) (𝓝 starPrice)

end Pricing

theorem Pricing.theorem_4_6 : Pricing.Theorem46 := by sorry
theorem Pricing.theorem_9_3 : Pricing.Theorem93 := by sorry
