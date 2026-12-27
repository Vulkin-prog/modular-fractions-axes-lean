module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Nat.Factors
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import ModularFractions

/-! # Proofs of the prime bounds and modular moments

Each proof applies the corresponding result of the separately compiled library.
The intervening lemmas transfer the data and predicates field by field.
-/
open Finset Real Filter MeasureTheory
open scoped Classical Topology SchwartzMap FourierTransform
@[expose] public section
noncomputable section
namespace AxesRecord
/-! ## 1. Prime counts, least prime factors and the exceptional set -/
/-- Integers in (N,2N]. -/ def dyad (N : ℝ) : Finset ℕ := Ioc ⌊N⌋₊ ⌊2*N⌋₊
namespace Bilinear
/-- Reduced representatives from 1 through q−1. -/ def reduced (q : ℕ) := (Ico 1 q).filter fun r ↦ Nat.Coprime r q
/-- Supremum of the saving exponents obtained in §9. -/ def limit (k : ℕ) (σ : ℝ) := σ*((k-1:ℕ):ℝ)/(8*k:ℝ)
end Bilinear
namespace Rosser
/-- Any interval of endpoints u,v in [0,X], with all choices at the endpoints. -/
structure Interval (X u v : ℝ) (I : Set ℝ) : Prop where
  start : 0 ≤ u
  order : u ≤ v
  stop : v ≤ X
  inside : Set.Ioo u v ⊆ I
  outside : I ⊆ Set.Icc u v
/-- Reference mass (v−u)/(φ(q) log X). -/ def mass (X : ℝ) (q : ℕ) (u v : ℝ) : ℝ := (v-u) / (q.totient * log X)
/-- Primes in the interval and the specified residue class. -/ def primes (q r : ℕ) (I : Set ℝ) : Set ℕ :=
  {p | Nat.Prime p ∧ (p:ℝ) ∈ I ∧ p ≡ r [MOD q]}
/-- Integers greater than one in the class with least prime factor at least z. -/
def rough (q r : ℕ) (I : Set ℝ) (z : ℝ) : Set ℕ :=
  {n | 1 < n ∧ (n:ℝ) ∈ I ∧ n ≡ r [MOD q] ∧ z ≤ (n.minFac:ℝ)}
/-- Both inequalities for every reduced class and interval of length at least H. -/
def GoodModulus (X z A B H : ℝ) (q : ℕ) :=
  ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → H ≤ v-u →
    ((primes q r I).ncard:ℝ) ≤ A*mass X q u v ∧
    B*mass X q u v ≤ ((rough q r I z).ncard:ℝ)
/-- At most D exceptional moduli, common to the two inequalities. -/ def AlmostAll (X Q z A B H D : ℝ) :=
  ∃ S : Finset ℕ, S ⊆ dyad Q ∧ (S.card:ℝ) ≤ D ∧
    ∀ q ∈ dyad Q, q ∉ S → GoodModulus X z A B H q
end Rosser
namespace BrunTitchmarsh
open Rosser
variable {k j n q r d : ℕ} {X u v ε ω z b δ : ℝ}
/-- Exponent μ for the first factor. -/ def left (k : ℕ) (ω : ℝ) : ℝ := ((k:ℝ)-(k+1:ℝ)*ω)/(k-1:ℝ)
/-- Exponent ν for the second factor. -/ def right (k : ℕ) (ω : ℝ) : ℝ := ω/k
/-- Limiting level exponent D. -/ def level (k : ℕ) (ω : ℝ) := left k ω + right k ω
/-- Range of ω for the moment of order 2k. -/
structure Branch (k : ℕ) (ω : ℝ) : Prop where
  size : 2 ≤ k
  start : (k:ℝ)/(k+2:ℝ) ≤ ω
  stop : ω ≤ (k+1:ℝ)/(k+3:ℝ)
/-- Lower coefficient for a roughness exponent z. -/ def lower (b z : ℝ) := 2/b * log (b/z - 1)
private theorem transfer_interval :
    Rosser.Interval = Axes.Rosser.Interval := by
  funext X u v I
  apply propext
  constructor <;> rintro ⟨a,b,c,d,e⟩ <;> exact ⟨a,b,c,d,e⟩
private theorem transfer_branch : Branch = Axes.BrunTitchmarsh.Branch := by
  funext k w
  apply propext
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,b,c⟩
private theorem toBranch (h : Branch k ω) : Axes.BrunTitchmarsh.Branch k ω :=
  ⟨h.size,h.start,h.stop⟩
/-- Theorem 1.1. Prime bound for all reduced classes and long intervals. -/
theorem prime_bound (h : Branch k ω) (he : 0 < ε) :
    (2/level k ω ≤ 2/(1-ω)-2/(5*ω-1) ∧ 2/(1-ω)-2/(5*ω-1) < 2/(1-ω)-1/2) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad (X^ω) ∧ (S.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧ ∀ q ∈ dyad (X^ω), q ∉ S →
        ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → X^(1-δ) ≤ v-u →
          ((primes q r I).ncard:ℝ) ≤ (2/level k ω + ε)*mass X q u v := by
  simp only [transfer_interval]
  exact Axes.BrunTitchmarsh.prime_bound (toBranch h) he
/-- Theorem 1.2. The same exceptional set for primes and rough numbers. -/
theorem rough_bound (h : Branch k ω) (hz : level k ω/3 ≤ z) (ht : z < level k ω/2)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad (X^ω) ∧ (S.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧ ∀ q ∈ dyad (X^ω), q ∉ S →
        ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → X^(1-δ) ≤ v-u →
          ((primes q r I).ncard:ℝ) ≤ (2/level k ω + ε)*mass X q u v ∧
          (2/level k ω*log (level k ω/z-1)-ε)*mass X q u v ≤
            ((Rosser.rough q r I (X^z)).ncard:ℝ) := by
  simp only [transfer_interval]
  exact Axes.BrunTitchmarsh.rough_bound (toBranch h) hz ht he
/-- Extension of 1.2. One exceptional set for every cutoff D/4 ≤ z ≤ D/2. -/
theorem uniform (h : Branch k ω) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      E ⊆ dyad (X^ω) ∧ (E.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧ ∀ q ∈ dyad (X^ω), q ∉ E →
        ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → X^(1-δ) ≤ v-u →
          ((primes q r I).ncard:ℝ) ≤ (2/level k ω + ε)*mass X q u v ∧
          ∀ z ∈ Set.Icc (level k ω/4) (level k ω/2),
            (lower (level k ω) z - ε)*mass X q u v ≤ ((Rosser.rough q r I (X^z)).ncard:ℝ) := by
  simp only [transfer_interval]
  exact Axes.BrunTitchmarsh.uniform (toBranch h) he
/-- Upper endpoint for the saving δ at fixed sieve exponent b. -/ def budget (k : ℕ) (ω b : ℝ) :=
  Bilinear.limit k (min (left k ω) (level k ω-b)) / 2
/-- Explicit range of δ in terms of b. -/
theorem tradeoff (h : Branch k ω) (hb : 0 < b) (hz : b/4 ≤ z) (ht : z ≤ b/2)
    (hd : 0 < δ) (hu : δ < budget k ω b) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, AlmostAll X (X^ω) (X^z) (2/b + ε) (lower b z - ε)
      (X^(1-δ)) (8*X^ω*X^(-δ)) := by
  have hh := Axes.BrunTitchmarsh.tradeoff (toBranch h) hb hz ht hd hu he
  unfold Rosser.AlmostAll Rosser.GoodModulus
  simp only [transfer_interval]
  exact hh
/-- Existence of a moment order throughout the claimed range. -/
theorem branches (hw : 1/2 ≤ ω) (hu : ω < 1) : ∃ k, Branch k ω := by
  simp only [transfer_branch]
  exact Axes.BrunTitchmarsh.branches hw hu
/-- Agreement of the levels at the common endpoint. -/
theorem common_endpoint (hk : 2 ≤ k) (hw : ω = (k+1:ℝ)/(k+3:ℝ)) :
    level k ω = level (k+1) ω := by
  exact Axes.BrunTitchmarsh.common_endpoint hk hw
/-- The selected moment maximizes the level exponent. -/
theorem Branch.optimal (h : Branch k ω) (hj : 2 ≤ j) : level j ω ≤ level k ω := by
  exact Axes.BrunTitchmarsh.Branch.optimal (toBranch h) hj
/-- Smooth lower bound on D used for the coefficient comparison. -/
def chord (ω : ℝ) : ℝ := 1-ω+(1-ω)^2/(4-6*(1-ω))
/-- Equality in the smooth comparison precisely at the endpoints. -/
theorem Branch.chord_iff (h : Branch k ω) : level k ω = chord ω ↔
    ω = (k:ℝ)/(k+2:ℝ) ∨ ω = (k+1:ℝ)/(k+3:ℝ) := by
  exact Axes.BrunTitchmarsh.Branch.chord_iff (toBranch h)
/-- Supremum of the positive excess over all intervals including short ones. -/ def excess (X A : ℝ) (q r : ℕ) :=
  sSup {t : ℝ | t = 0 ∨ ∃ u v I, Interval X u v I ∧
    t = max (((primes q r I).ncard:ℝ) - A*mass X q u v) 0}
/-- Maximum over reduced classes, with value zero for an empty set. -/ def maxExcess (X A : ℝ) (q : ℕ) :=
  if h : (Bilinear.reduced q).Nonempty then
    (Bilinear.reduced q).sup' h (excess X A q)
  else 0
/-- The estimate following Theorem 1.1. -/
theorem total_excess (h : Branch k ω) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      (∑ q ∈ dyad (X^ω), maxExcess X (2/level k ω + ε) q) ≤ 8*X^(1-c) := by
  have hm : maxExcess = Axes.BrunTitchmarsh.maxExcess := by
    funext X A q
    unfold maxExcess excess
    simp only [transfer_interval]
    rfl
  rw [hm]
  exact Axes.BrunTitchmarsh.total_excess (toBranch h) he
/-- Prime moduli in the dyadic block. -/ def primeBlock (Q : ℝ) := (dyad Q).filter Nat.Prime
/-- The exceptional proportion among prime moduli tends to zero. -/
theorem prime_fraction (h : Branch k ω) (hd : 0 < δ) {E : ℝ → Finset ℕ}
    (he : ∀ᶠ X : ℝ in atTop, ((E X).card:ℝ) ≤ 8*X^ω*X^(-δ)) :
    Tendsto (fun X ↦ (((E X) ∩ primeBlock (X^ω)).card:ℝ) / (primeBlock (X^ω)).card)
      atTop (𝓝 0) := by
  exact Axes.BrunTitchmarsh.prime_fraction (toBranch h) hd he
/-- A general form of the endpoint observation after Theorem 1.2. -/
theorem few_factors (hd : 0 < d) (hn : 1 < n) (hv : (n:ℝ) ≤ X)
    (hc : X^(1/(d:ℝ)) ≤ n.minFac) :
    n.primeFactorsList.length < d ∨ (n:ℝ) = X ∧ n = n.minFac^d ∧ n.primeFactorsList.length = d := by
  exact Axes.BrunTitchmarsh.few_factors hd hn hv hc
/-- The only possible exception to the two-factor conclusion. -/
theorem possible_cube {I : Set ℝ} (hi : Rosser.Interval X u v I)
    (hn : n ∈ Rosser.rough q r I (X^(1/(3:ℝ)))) :
    n.primeFactorsList.length ≤ 2 ∨ (n:ℝ) = X ∧ n = n.minFac^3 := by
  exact Axes.BrunTitchmarsh.possible_cube (transfer_interval ▸ hi) hn
/-- Parameters and both coefficients in a row of Table 1. -/ def Row (ω : ℝ) (k : ℕ) (μ ν D C A : ℝ) : Prop :=
  Branch k ω ∧ left k ω = μ ∧ right k ω = ν ∧ level k ω = D ∧ 2/D = C ∧ 2/(1-ω) = A
/-- All eight rows of Table 1. -/
theorem table :
    Row (1/2) 2 (1/2) (1/4) (3/4) (8/3) 4 ∧
    Row (51/100) 2 (47/100) (51/200) (29/40) (80/29) (200/49) ∧
    Row (8/15) 2 (2/5) (4/15) (2/3) 3 (30/7) ∧
    Row (3/5) 3 (3/10) (1/5) (1/2) 4 5 ∧
    Row (2/3) 4 (2/9) (1/6) (7/18) (36/7) 6 ∧
    Row (7/10) 4 (1/6) (7/40) (41/120) (240/41) (20/3) ∧
    Row (3/4) 6 (3/20) (1/8) (11/40) (80/11) 8 ∧
    Row (9/10) 18 (9/170) (1/20) (7/68) (136/7) 20 := by
  unfold Row
  simp only [transfer_branch]
  exact Axes.BrunTitchmarsh.table
/-- Strict decimal inequalities at the two sample exponents. -/
theorem examples :
    (0.595:ℝ) < lower (level 2 (1/2)) (1/3) ∧ (0.4448:ℝ) < lower (level 2 (51/100)) (1/3) :=
  Axes.BrunTitchmarsh.examples
/-- Admissibility of the cube-root threshold for ω below 8/15. -/
theorem cube_range (hw : 1/2 ≤ ω) (ht : ω < 8/15) :
    Branch 2 ω ∧ level 2 ω/3 ≤ 1/3 ∧ (1:ℝ)/3 < level 2 ω/2 := by
  simp only [transfer_branch]
  exact Axes.BrunTitchmarsh.cube_range hw ht
end BrunTitchmarsh
/-! ## 2 and 8. The nonzero modular moment and both interval maxima -/
/-- A complex weight for every denominator and signed numerator. -/ abbrev ArrayRows := ℕ → ℤ → ℂ
/-- The supremum norm plus total variation is at most C, tested on every finite edge set. -/
def Variation (b : ℤ → ℂ) (C : ℝ) : Prop :=
  ∀ (m : ℤ) (S : Finset ℤ), ‖b m‖ + ∑ j ∈ S, ‖b (j+1) - b j‖ ≤ C
/-- All integers between any two members belong to the set. -/ def Consecutive (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x, i ≤ x → x ≤ j → x ∈ S
/-- A consecutive set of diameter at most Z. -/
structure Window (Z : ℝ) (S : Finset ℤ) : Prop where
  between : ∀ i ∈ S, ∀ j ∈ S, ∀ k : ℤ, i ≤ k → k ≤ j → k ∈ S
  width : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) - j ≤ Z
/-- Indicator of an integer window. -/ def pulse (S : Finset ℤ) (i : ℤ) : ℂ := if i ∈ S then 1 else 0
/-- Integer numerators in [−H,H]. -/ def box (H : ℝ) : Finset ℤ := Icc ⌈-H⌉ ⌊H⌋
/-- Nonzero residues represented from 1 to q−1. -/ def residues (q : ℕ) := Ico (1:ℤ) (q:ℤ)
/-- Representative of xf/r modulo q when r is invertible. -/
def changeX (q r f : ℕ) (x : ℤ) := x * f * r.gcdA q % q
/-- The standard additive phase exp(2πix). -/
def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))
namespace Tree
/-- Positive integers at most Y. -/ def base (Y : ℝ) := Ioc 0 ⌊Y⌋₊
/-- An interval inside the positive integers up to Y. -/
structure Segment (Y : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ base Y
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I
end Tree
namespace Maxima
open AxesRecord.Tree
variable {k : ℕ} {ε : ℝ}
/-- Row variation at most one with 0 < |h| ≤ H on the support. -/
structure Panel (N H : ℝ) (a : ArrayRows) : Prop where
  variation : ∀ n ∈ dyad N, Variation (a n) 1
  support : ∀ n ∈ dyad N, ∀ h, a n h ≠ 0 → h ≠ 0 ∧ |(h:ℝ)| ≤ H
/-- A numerator interval and a denominator interval. -/ abbrev Pair := Finset ℤ × Finset ℕ
/-- Admissible pairs, fixing the numerator interval when k is one. -/ def ranges (N H : ℝ) (k : ℕ) :=
  ((box H).powerset ×ˢ (base (2*N)).powerset).filter (fun w : Pair ↦
    Consecutive w.1 ∧ Segment (2*N) w.2 ∧ (2 ≤ k ∨ w.1 = box H))
private theorem transfer_panel : Panel = Axes.Maxima.Panel := by
  funext N H a
  apply propext
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,b⟩
private theorem transfer_segment : Segment = Axes.Tree.Segment := by
  funext Y I
  apply propext
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,b⟩
private theorem transfer_ranges : ranges = Axes.Maxima.ranges := by
  funext N H k
  ext w
  simp only [ranges,Axes.Maxima.ranges,mem_filter,transfer_segment]
  rfl
/-- The set for the maximum is nonempty. -/
theorem ranges_nonempty (N H : ℝ) (k : ℕ) : (ranges N H k).Nonempty := by
  rw [transfer_ranges]
  exact Axes.Maxima.ranges_nonempty N H k
/-- Largest norm over the two interval choices. -/ def peak (N H : ℝ) (k : ℕ) (g : Pair → ℂ) :=
  (ranges N H k).sup' (ranges_nonempty N H k) fun w ↦ ‖g w‖
/-- Real-valued data indexed by a modulus and a residue. -/ abbrev Field := ℕ → ℤ → ℝ
/-- Complex-valued data indexed by a modulus and a residue. -/ abbrev Signal := ℕ → ℤ → ℂ
/-- Sum over q of the nonzero-residue sum divided by q. -/
def total (Q : ℝ) (f : Field) := ∑ q ∈ dyad Q, (∑ x ∈ residues q, f q x) / q
/-- Absolute moment of a signal. -/ def moment (Q : ℝ) (m : ℕ) (f : Signal) := total Q (fun q x ↦ ‖f q x‖^m)
/-- Moment after taking both maxima at each residue. -/ def peakSum (N H Q : ℝ) (k : ℕ) (g : ℕ → ℤ → Pair → ℂ) :=
  total Q (fun q x ↦ peak N H k (g q x)^(2*k))
/-- One term with the dyadic and invertibility restrictions. -/
def raw (N : ℝ) (a : ArrayRows) (h : ℤ) (n q : ℕ) (x : ℤ) :=
  if n ∈ dyad N ∧ n.Coprime q then
    a n h * phase (h*((x:ℝ) * n.gcdA q/q))
  else 0
/-- Sum over a pair of finite index sets. -/ def rectangle (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
    (S : Finset ℤ) (J : Finset ℕ) :=
  ∑ n ∈ J, ∑ h ∈ S, raw N a h n q x
/-- The sum in Theorem 2.1. -/ def both (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ) (w : Pair) :=
  rectangle N a q x w.1 w.2
/-- A single denominator row. -/ def rowSum (a : ArrayRows) (n q : ℕ) (x : ℤ) (S : Finset ℤ) :=
  ∑ h ∈ S, a n h * phase (h*((x:ℝ)*n.gcdA q/q))
/-- The version including the left endpoint N. -/ def closed (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ) (w : Pair) :=
  ∑ n ∈ w.2 with N ≤ (↑(n:ℕ):ℝ) ∧ (n:ℝ) ≤ 2*N ∧ n.Coprime q, rowSum a n q x w.1
/-- Reference moment (HN)^k (Q + N^(2k)/Q). -/ def price (N H Q : ℝ) (k : ℕ) := (H*N)^k * (Q + N^(2*k)/Q)
/-- Scale used in the loss when the lengths are not restricted by Q. -/ def size (N H Q : ℝ) := 2+Q+H+N+1
private theorem transfer_peak : peak = Axes.Maxima.peak := by
  funext N H k g
  unfold peak Axes.Maxima.peak
  simp only [transfer_ranges]
private theorem transfer_sum : peakSum = Axes.Maxima.peakSum := by
  unfold peakSum
  rw [transfer_peak]
  rfl
/-- Theorem 2.1, including the second moment. -/
theorem modular_moment (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → N ≤ Q → 2 ≤ Q →
      Panel N H a → peakSum N H Q k (both N a) ≤ B * Q^ε * price N H Q k := by
  rw [transfer_sum,transfer_panel]
  exact Axes.Maxima.modular_moment hk he
/-- Theorem 2.1 with the optional left endpoint. -/
theorem modular_moment_closed (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → N ≤ Q → 2 ≤ Q →
      Panel N H a → (∀ n : ℕ, N = (n:ℝ) → Variation (a n) 1) →
      peakSum N H Q k (closed N a) ≤ B * Q^ε * price N H Q k := by
  rw [transfer_sum,transfer_panel]
  exact Axes.Maxima.modular_moment_closed hk he
/-- Extension to arbitrary N with loss in the joint scale. -/
theorem both_maxima (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      peakSum N H Q k (both N a) ≤ B * size N H Q^ε * price N H Q k := by
  rw [transfer_sum,transfer_panel]
  exact Axes.Maxima.both_maxima hk he
/-- The extension including the left endpoint. -/
theorem closed_maxima (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      (∀ n : ℕ, N = (n:ℝ) → Variation (a n) 1) →
      peakSum N H Q k (closed N a) ≤ B * size N H Q^ε * price N H Q k := by
  rw [transfer_sum,transfer_panel]
  exact Axes.Maxima.closed_maxima hk he
/-- Restore the selected numerator sign. -/ def signed (d : Bool) (u : ℕ) : ℤ := if d then u else -(u:ℤ)
/-- Single term with an optional primitivity requirement. -/
def atom (e d : Bool) (N : ℝ) (a : ArrayRows) (u n q : ℕ) (x : ℤ) :=
  if e = true → u.Coprime n then raw N a (signed d u) n q x else 0
/-- Sum over the selected denominators for one numerator. -/
def column (e d : Bool) (N : ℝ) (a : ArrayRows) (V : ℕ → ℤ → Finset ℕ) (u : ℕ) : Signal :=
  fun q x ↦ ∑ n ∈ V q x, atom e d N a u n q x
/-- Sum on one side of zero. -/ def side (e d : Bool) (N : ℝ) (a : ArrayRows) (U V : ℕ → ℤ → Finset ℕ) : Signal :=
  fun q x ↦ ∑ u ∈ U q x, column e d N a V u q x
/-- An interval may be chosen at each modulus and residue. -/
def Intervals (Q Y : ℝ) (U : ℕ → ℤ → Finset ℕ) : Prop :=
  ∀ q ∈ dyad Q, ∀ x ∈ residues q, Segment Y (U q x)
/-- Numerator intervals are fixed throughout for the second moment. -/
def Admissible (Q H : ℝ) (k : ℕ) (U : ℕ → ℤ → Finset ℕ) : Prop :=
  Intervals Q H U ∧ (2 ≤ k ∨ ∃ S, Segment H S ∧ U = fun _ _ ↦ S)
/-- Independent numerator and denominator choices on the two sides of zero. -/
theorem pair_max (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows} {U V : Bool → ℕ → ℤ → Finset ℕ},
      1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      (∀ d, Intervals Q (2*N) (V d)) → (∀ d, Admissible Q H k (U d)) →
      moment Q (2*k) (fun q x ↦ side false true N a (U true) (V true) q x +
        side false false N a (U false) (V false) q x) ≤ B * size N H Q^ε * price N H Q k := by
  unfold Admissible Intervals
  rw [transfer_segment,transfer_panel]
  exact Axes.Maxima.pair_max hk he
end Maxima
namespace Bilinear
open Maxima AxesRecord.Tree
variable {k : ℕ} {Q M N X ε : ℝ}
/-- Representative of r/m modulo q. -/ def label (q r m : ℕ) := changeX q m 1 r
/-- Sum of the maxima at r/m for m prime to q. -/
def sampledClass (M N H : ℝ) (k : ℕ) (g : ArrayRows) (q r : ℕ) :=
  ∑ m ∈ base M with m.Coprime q, peak N H k (both N g q (label q r m))
/-- Maximum of this sum over reduced classes. -/ def sampleMax (M N H : ℝ) (k : ℕ) (g : ArrayRows) (q : ℕ) :=
  if h : (reduced q).Nonempty then
    (reduced q).sup' h (sampledClass M N H k g q)
  else 0
/-- Dyadic sum of the class maxima. -/ def sampleTotal (Q M N H : ℝ) (k : ℕ) (g : ArrayRows) :=
  ∑ q ∈ dyad Q, sampleMax M N H k g q
/-- The sampling inequality of §2 in power form. -/
theorem intro_bound (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {Q M N H : ℝ} {g : ArrayRows},
      1 ≤ H → H ≤ N → 1 ≤ M → M ≤ Q → N^k ≤ Q → Panel N H g →
      sampleTotal Q M N H k g ^ (2*k) ≤ B*Q^ε*(Q*M)^(2*k-1)*Q^2*(H*N)^k := by
  unfold sampleTotal sampleMax sampledClass
  rw [Maxima.transfer_peak,Maxima.transfer_panel]
  exact Axes.Bilinear.intro_bound hk he
/-- Identity giving the constraint on the first sieve length. -/
theorem intro_ratio (hk : 2 ≤ k) (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N) (hx : 0 < X) :
    (Q*M)^(2*k-1)*Q^2*((M*N*Q/X)*N)^k / (Q*M*N)^(2*k) =
      M^(k-1)*Q^(k+1)/X^k := by
  exact Axes.Bilinear.intro_ratio hk hq hm hn hx
end Bilinear
namespace Examples
open Maxima BrunTitchmarsh
variable {k : ℕ} {H : ℝ} {β : ℕ → ℂ}
/-- Rows with separate fixed intervals and coefficients β/3. -/
def bands (F : ℕ → Finset ℤ) (β : ℕ → ℂ) : ArrayRows :=
  fun n h ↦ β n / 3 * pulse (F n) h
/-- Verification of the independent interval example. -/
theorem bands_panel {F : ℕ → Finset ℤ} (hw : ∀ n, AxesRecord.Window H (F n))
    (hf : ∀ n, ∀ h : ℤ, h ∈ F n → 1 ≤ (h:ℝ) ∧ (h:ℝ) ≤ H) (hb : ∀ n, ‖β n‖ ≤ 1) (N : ℝ) :
    Panel N H (bands F β) := by
  rw [Maxima.transfer_panel]
  exact Axes.Examples.bands_panel (fun n ↦ ⟨(hw n).between,(hw n).width⟩) hf hb N
/-- Positive integer numerators up to H. -/ def front (H : ℝ) := Ioc (0:ℤ) (⌊H⌋₊:ℤ)
/-- Constant weight 1/3 on the positive part. -/ def flat (H : ℝ) := bands (fun _ ↦ front H) (fun _ ↦ 1)
/-- Moment over prime moduli at the omitted residue. -/ def zeroPart (Q N : ℝ) (k : ℕ) :=
  ∑ q ∈ primeBlock Q, ‖rectangle N (flat N) q 0 (front N) (dyad N)‖^(2*k) / (q:ℝ)
/-- Size of the extra contribution of the zero residue at equal lengths. -/
theorem large_zero (hk : 2 ≤ k) :
    ∀ᶠ Q : ℝ in atTop,
      let N := Q^((1:ℝ)/k)
      Panel N N (flat N) ∧ Q^4/(8*12^(2*k)*log Q) ≤ zeroPart Q N k ∧
        price N N Q k = 2*Q^3 := by
  rw [Maxima.transfer_panel]
  exact Axes.Examples.large_zero hk
/-- The numerical complementary-divisor example. -/
theorem complementary_example :
    (3:ℚ)/5+3/7-3/8-4/9 = 527/2520 ∧ (527:ℕ) = 31*17 ∧
    (2520:ℕ) = 5*7*8*9 ∧ (2520:ℕ).Coprime 31 ∧ (2520:ℕ).Coprime 17 ∧
    (5:ℕ).Coprime 7 ∧ (5:ℕ).Coprime 8 ∧ (5:ℕ).Coprime 9 ∧
    (7:ℕ).Coprime 8 ∧ (7:ℕ).Coprime 9 ∧ (8:ℕ).Coprime 9 :=
  Axes.Examples.complementary_example
end Examples
/-! ## 4 and 5. Real frequency, variation and proximity -/
section
open scoped ContDiff
/-- N bounds the length scale, H the height and Z the row diameter. -/
structure Shape where
  N : ℝ
  H : ℝ
  Z : ℝ
  one : 1 ≤ Z
  length : Z ≤ N
  height : Z ≤ H
/-- The support is contained in an interval of length at most Z. -/ def Diameter (b : ℤ → ℂ) (Z : ℝ) : Prop :=
  ∀ i j, b i ≠ 0 → b j ≠ 0 → (i : ℝ) - j ≤ Z
/-- Variation, diameter and support of one row in the hybrid moment. -/
structure Row (H Z : ℝ) (b : ℤ → ℂ) : Prop where
  variation : Variation b 1
  diameter : Diameter b Z
  support : ∀ i, b i ≠ 0 → i ≠ 0 ∧ |(i : ℝ)| ≤ H
/-- Frequency x n⁻¹/q + θ/n. -/ def frequency (q : ℕ) (x : ℤ) (θ : ℝ) (n : ℕ) : ℝ :=
  (x : ℝ) * n.gcdA q / q + θ / n
/-- Additive sum with the given weight and frequency. -/
def wave (S : Finset ℤ) (b : ℤ → ℂ) (α : ℝ) := ∑ i ∈ S, b i * phase (i * α)
/-- Positive integers up to twice the scale. -/ def smallRange (Y : ℝ) := Icc 1 ⌊2*Y⌋₊
/-- Number of positive divisors as a real number. -/ def tau (n : ℕ) : ℝ := n.divisors.card
/-- Integer points in the indicated set restricted to [−H,H]. -/
def integerPoints (H : ℝ) (I : Set ℝ) := (box H).filter fun i ↦ (↑(i:ℤ):ℝ) ∈ I
/-- Domain of the two pointwise estimates. -/
structure Point (s : Shape) (Y A : ℝ) (q : ℕ) (x : ℤ) (t : ℝ) : Prop where
  scale : 2 ≤ Y
  exponent : 1 ≤ A
  size : s.N ≤ Y
  positive : 0 < q
  modulus : (q : ℝ) ≤ Y^A
  residue : ¬ (q : ℤ) ∣ x
  time : |t| ≤ Y^A
/-- Differentiable weight supported between the reciprocal and direct scale cutoffs. -/
structure Cutoff (C : ℝ) (W : ℝ → ℝ) : Prop where
  size : 1 ≤ C
  smooth : ContDiff ℝ 1 W
  support : ∀ x, W x ≠ 0 → C⁻¹ < x ∧ x < C
namespace Shape
variable (s : Shape)
/-- Row conditions on all dyadic denominators. -/
def Rows (a : ArrayRows) : Prop := ∀ n ∈ dyad s.N, Row s.H s.Z (a n)
/-- Real shift tN/H. -/ def theta (t : ℝ) := t*s.N/s.H
/-- Numerators in the box coprime to n. -/ def primitive (n : ℕ) := (box s.H).filter fun h ↦ h.natAbs.Coprime n
/-- The shifted frequency for denominator n. -/ def freq (q : ℕ) (x : ℤ) (t : ℝ) := frequency q x (s.theta t)
/-- Row sum over primitive numerators. -/ def term (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) :=
  wave (s.primitive n) (a n) (s.freq q x t n)
/-- The row sum, zero when q and n share a factor. -/ def Arow (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) :=
  if n.Coprime q then s.term a q x t n else 0
/-- Dyadic denominators divisible by r and coprime to q. -/ def denominators (q r : ℕ) :=
  (dyad s.N).filter fun n ↦ r ∣ n ∧ n.Coprime q
/-- Hybrid sum restricted to multiples of r. -/ def F (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :=
  ∑ n ∈ s.denominators q r, s.term a q x t n
end Shape
namespace Shape
variable {k : ℕ}
/-- Denominator-numerator choices from prescribed windows. -/
def choices (s : Shape) (I : ℕ → Finset ℤ) : Finset (ℕ × ℤ) :=
  (dyad s.N).biUnion fun n ↦ (I n).image (Prod.mk n)
/-- Ordered lists with repetition. -/ def lists (s : Shape) (I : Fin k → ℕ → Finset ℤ) : Finset (Fin k → ℕ × ℤ) :=
  Fintype.piFinset (fun i ↦ s.choices (I i))
/-- Scaled rational value Nh/(Hn). -/ def value (s : Shape) (p : ℕ × ℤ) := s.N * p.2 / (s.H * p.1)
/-- Sum of the scaled fractions. -/ def y (s : Shape) (p : Fin k → ℕ × ℤ) := ∑ i, s.value (p i)
/-- Lists whose scaled sum is within 1/L of zero. -/
def nearLists (s : Shape) (I : Fin k → ℕ → Finset ℤ) (L : ℝ) :=
  (s.lists I).filter fun p ↦ |s.y p| ≤ 1/L
/-- Combined size in the small power loss. -/ def scale (s : Shape) (Q T : ℝ) := 2+Q+s.H+s.N+T
/-- Reference bound for the hybrid moment. -/ def budget (s : Shape) (Q T : ℝ) (k : ℕ) :=
  if k = 0 then Q else
    (s.Z*s.N)^k * (Q + s.N^k + s.H*s.N^(2*k)/(s.Z*Q*T))
/-- Real jth root for nonnegative arguments and positive j. -/ def root (x : ℝ) (j : ℕ) := x ^ (j:ℝ)⁻¹
/-- Normalized cost used in the induction on the denominator scale. -/ def cost (s : Shape) (Q T η : ℝ) (k : ℕ) :=
  (s.scale Q T * s.N)^η * root (s.budget Q T k) (2*k)
end Shape
private def forward (s : Shape) : Axes.Shape :=
  ⟨s.N,s.H,s.Z,s.one,s.length,s.height⟩
private def backward (s : Axes.Shape) : Shape :=
  ⟨s.N,s.H,s.Z,s.one,s.length,s.height⟩
private theorem rows_forward {s : Shape} {a : ArrayRows} (h : s.Rows a) : (forward s).Rows a := by
  intro n hn
  obtain ⟨v,d,e⟩ := h n hn
  exact ⟨v,d,e⟩
private theorem rows_backward {s : Axes.Shape} {a : ArrayRows} (h : s.Rows a) : (backward s).Rows a := by
  intro n hn
  obtain ⟨v,d,e⟩ := h n hn
  exact ⟨v,d,e⟩
private theorem point_forward {s : Shape} {Y A t : ℝ} {q : ℕ} {x : ℤ} (h : Point s Y A q x t) :
    Axes.Point (forward s) Y A q x t := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨a,b,c,d,e,f,g⟩
private theorem cutoff_forward {C : ℝ} {W : ℝ → ℝ} (h : Cutoff C W) : Axes.Cutoff C W :=
  ⟨h.size,h.smooth,h.support⟩
/-- Lemma 5.1, the estimate on multiples of a prescribed divisor. -/
theorem point_estimate {A ε : ℝ} (hA : 1 ≤ A) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
      (t : ℝ), Point s Y A q x t → s.Rows a → ∀ r : ℕ, 0 < r →
        ∑ n ∈ dyad s.N with r ∣ n, ‖s.Arow a q x t n‖ ≤
          C * Y^ε * (s.Z + s.N/r) := by
  obtain ⟨C,hC,h⟩ := Axes.point_estimate hA he
  refine ⟨C,hC,?_⟩
  intro s Y a q x t hp ha
  exact h (forward s) Y a q x t (point_forward hp) (rows_forward ha)
/-- Lemma 5.1, the two divisor-weighted estimates. -/
theorem weighted_estimates {A α ε : ℝ} (hA : 1 ≤ A) (hα : 0 ≤ α) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
      (t : ℝ), Point s Y A q x t → s.Rows a →
        (∑ r ∈ smallRange s.N, tau r ^ α * ‖s.F a q x t r‖ ≤ C * Y^ε * s.N) ∧
        ∑ r ∈ smallRange s.N with s.N/s.Z < (↑(r:ℕ):ℝ), tau r ^ α * ‖s.F a q x t r‖^2 ≤
          C * Y^ε * (s.Z*s.N) := by
  obtain ⟨C,hC,h⟩ := Axes.weighted_estimates hA hα he
  refine ⟨C,hC,?_⟩
  intro s Y a q x t hp ha
  exact h (forward s) Y a q x t (point_forward hp) (rows_forward ha)
/-- Lemma 5.2, with a different real interval for every index and denominator. -/
theorem count_near {A ε : ℝ} (hA : 1 ≤ A) (he : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y L : ℝ), 2 ≤ Y → s.N ≤ Y →
      1 ≤ L → L ≤ Y^A → ∀ I : Fin k → ℕ → Set ℝ,
        (∀ i, ∀ n ∈ dyad s.N, (I i n).OrdConnected ∧ I i n ⊆ Set.Icc (-s.H) s.H ∧
          ∀ x ∈ I i n, ∀ y ∈ I i n, x-y ≤ s.Z) →
        ((s.nearLists (fun i n ↦ integerPoints s.H (I i n)) L).card : ℝ) ≤
          C * Y^ε * ((s.Z*s.N)^k * s.H / (s.Z*L) + s.N^k) := by
  obtain ⟨C,hC,h⟩ := Axes.count_near hA he hk
  exact ⟨C,hC,fun s ↦ h (forward s)⟩
/-- Nonnegative weights on finitely many moduli and a finite time measure. -/
structure Average where
  moduli : Finset ℕ
  positive : ∀ q ∈ moduli, 0 < q
  weight : ℕ → ℝ
  nonneg : ∀ q ∈ moduli, 0 ≤ weight q
  ν : Measure ℝ
  finite : IsFiniteMeasure ν
/-- Every prime factor is greater than the threshold. -/
def rough (p₀ n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p₀ < p
namespace Shape
/-- Only rough denominators contribute. -/ def RoughRows (s : Shape) (p₀ : ℕ) (a : ArrayRows) : Prop :=
  ∀ n ∈ dyad s.N, ¬ rough p₀ n → a n = 0
/-- Sum of the jth powers of the norms over the nonzero residues. -/
def residueSum (s : Shape) (a : ArrayRows) (r j q : ℕ) (t : ℝ) :=
  ∑ x ∈ residues q, ‖s.F a q x t r‖^j
/-- Moment for the given modulus and time weights. -/
def moment (s : Shape) (M : Average) (a : ArrayRows) (r j : ℕ) :=
  ∑ q ∈ M.moduli, M.weight q * ∫ t : ℝ, s.residueSum a r j q t ∂M.ν
/-- The corresponding jth root. -/ def momentNorm (s : Shape) (M : Average) (a : ArrayRows) (r j : ℕ) :=
  Shape.root (s.moment M a r j) j
end Shape
namespace Signals
/-- Closed interval [−C,C]. -/ def slab (C : ℝ) := Set.Icc (-C) C
end Signals
/-- Positive integers up to CB. -/ def segment (C B : ℝ) : Finset ℕ := Icc 1 ⌊C*B⌋₊
section
variable {ι : Type*} [Fintype ι]
/-- Product of all denominators. -/ def denProduct (p : ι → ℕ × ℤ) := ∏ i, (p i).1
/-- Sum of the numerators times the Bézout inverses modulo q. -/
def inverseSum (p : ι → ℕ × ℤ) (q : ℕ) := ∑ i, (p i).2 * (p i).1.gcdA q
/-- Additive character mean with the zero residue removed. -/
def nonzeroMean {ι : Type*} [Fintype ι] (p : ι → ℕ × ℤ) (q : ℕ) :=
  (∑ x ∈ residues q, phase (x * (inverseSum p q / (q:ℝ)))) / (q:ℂ)
/-- Smooth sum of these means over moduli coprime to the denominator product. -/
def switchSum (C : ℝ) (W : ℝ → ℝ) (Q : ℝ) (p : ι → ℕ × ℤ) :=
  ∑ q ∈ segment C Q, (W (q/Q):ℂ) *
    (if (denProduct p).Coprime q then nonzeroMean p q else 0)
/-- Pairwise coprimality at distinct indices. -/
def PairwiseUnit (n : ι → ℕ) := ∀ i j, i ≠ j → (n i).Coprime (n j)
end
namespace Shape
open Signals
variable {k : ℕ} {C ε : ℝ} {W : ℝ → ℝ} {φ : 𝓢(ℝ,ℝ)}
/-- Weighted nonzero-residue moment at time t. -/
def packet (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) (t : ℝ) :=
  ∑ q ∈ L, s.residueSum a 1 (2*k) q t / q
/-- Smooth modulus-weighted moment at time t. -/
def testPacket (s : Shape) (a : ArrayRows) (C Q : ℝ) (W : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ q ∈ segment C Q, W (q/Q)/q * s.residueSum a 1 (2*k) q t
/-- Moment integrated over normalized time in [−1,1]. -/
def onBox (s : Shape) (a : ArrayRows) (Q T : ℝ) (k : ℕ) :=
  ∫ u in slab 1, s.packet a (dyad Q) k (T*u)
/-- Induction statement for the box integral at order 2k. -/ def Hybrid (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      s.onBox a Q T k ≤ C * s.scale Q T^ε * s.budget Q T k
/-- Fourier transform with the additive character convention of Mathlib. -/
def testTransform (φ : 𝓢(ℝ,ℝ)) : ℝ → ℂ := 𝓕 (fun u ↦ (φ u:ℂ))
/-- Integral against φ(t/T) with normalization 1/T. -/ def windowValue (φ : 𝓢(ℝ,ℝ)) (T : ℝ) (g : ℝ → ℝ) :=
  1/T * ∫ t : ℝ, φ (t/T) * g t
/-- Proposition 4.1 on a dyadic block of moduli. -/
theorem hybrid_dyadic (hφ : ∀ u, 0 ≤ φ u) (hs : HasCompactSupport (testTransform φ))
    (hk : 0 < k) (he : 0 < ε) :
    ∃ D, 0 < D ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      windowValue φ T (s.packet a (dyad Q) k) ≤ D * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨D,hD,h⟩ := Axes.Shape.hybrid_dyadic hφ hs hk he
  refine ⟨D,hD,?_⟩
  intro s a Q T hQ hT ha
  exact h (forward s) a Q T hQ hT (rows_forward ha)
/-- Proposition 4.1 for smooth modulus weights. -/
theorem hybrid_smooth (hφ : ∀ u, 0 ≤ φ u) (hs : HasCompactSupport (testTransform φ))
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hk : 0 < k) (he : 0 < ε) :
    ∃ D, 0 < D ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      windowValue φ T (s.testPacket a C Q W k) ≤ D * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨D,hD,h⟩ := Axes.Shape.hybrid_smooth hφ hs hw (cutoff_forward hc) hW hk he
  refine ⟨D,hD,?_⟩
  intro s a Q T hQ hT ha
  exact h (forward s) a Q T hQ hT (rows_forward ha)
end Shape
/-! ## 6 and 7. Complementary modulus and denominators with a common prime -/
namespace Shape
variable {k : ℕ} {M C c ε : ℝ} {Φ : ℝ → ℂ} {W : ℝ → ℝ}
/-- Supremum bound M and support in [−c,c]. -/
structure Profile (Φ : ℝ → ℂ) (M c : ℝ) : Prop where
  size : 1 ≤ c
  upper : ∀ t, ‖Φ t‖ ≤ M
  reach : ∀ t, Φ t ≠ 0 → |t| ≤ c
/-- Primitive row weight. -/
def active (a : ArrayRows) (p : ℕ × ℤ) := if p.2.natAbs.Coprime p.1 then a p.1 p.2 else 0
/-- Integer hull of a row support inside the numerator box. -/ def hull (s : Shape) (a : ArrayRows) (n : ℕ) :=
  (box s.H).filter fun h ↦ ∃ i j, a n i ≠ 0 ∧ a n j ≠ 0 ∧ i ≤ h ∧ h ≤ j
/-- Hulls of the rows in a product. -/ def hulls (s : Shape) (b : Fin k → ArrayRows) := fun i ↦ s.hull (b i)
/-- Product of primitive weights. -/
def rowsWeight (b : Fin k → ArrayRows) (p : Fin k → ℕ × ℤ) := ∏ i, active (b i) (p i)
/-- Test weight restricted to pairwise coprime denominators. -/
def pairWeight (s : Shape) (b : Fin (2*k) → ArrayRows) (Φ : ℝ → ℂ) (T : ℝ)
    (p : Fin (2*k) → ℕ × ℤ) :=
  if PairwiseUnit (fun i ↦ (p i).1) then rowsWeight b p * Φ (-T*s.y p) else 0
/-- The pairwise coprime contribution before changing modulus. -/
def coprimePart (s : Shape) (b : Fin (2*k) → ArrayRows) (Φ : ℝ → ℂ)
    (T C : ℝ) (W : ℝ → ℝ) (Q : ℝ) :=
  ∑ p ∈ s.lists (s.hulls b), s.pairWeight b Φ T p * switchSum C W Q p
/-- Proposition 6.1 under its stated lower-order moment hypothesis. -/
theorem Profile.coprime (h : Profile Φ M c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hk : 0 < k) (ih : Hybrid (k-1))
    (he : 0 < ε) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (b : Fin (2*k) → ArrayRows), (∀ i, s.Rows (b i)) →
      ∀ Q T, 1/2 ≤ Q → 1 ≤ T →
        ‖s.coprimePart b Φ T C W Q‖ ≤ B * s.scale Q T^ε * s.budget Q T k := by
  have ih' : Axes.Shape.Hybrid (k-1) := by
    intro η hη
    obtain ⟨D,hD,hh⟩ := ih η hη
    exact ⟨D,hD,fun s a Q T hQ hT ha ↦ hh (backward s) a Q T hQ hT (rows_backward ha)⟩
  have hh : Axes.Shape.Profile Φ M c := ⟨h.size,h.upper,h.reach⟩
  obtain ⟨B,hB,hb⟩ := hh.coprime hp hw (cutoff_forward hc) hk ih' he
  exact ⟨B,hB,fun s b ha ↦ hb (forward s) b (fun i ↦ rows_forward (ha i))⟩
end Shape
/-- Same-order norm assumption for the shortening lemma. -/
def NormBound (M : Average) (Q T Y₀ K η : ℝ) (p₀ k : ℕ) : Prop :=
  ∀ (s : Shape) (a : ArrayRows), s.scale Q T ≤ Y₀ → s.Rows a → s.RoughRows p₀ a →
    s.momentNorm M a 1 (2*k) ≤ K * s.cost Q T η k
/-- Divisor loss times r to the power −1/2−η. -/ def shrinkWeight (η : ℝ) (r : ℕ) := (r:ℝ)^(-(1/2:ℝ) - η) * tau r
variable {s : Shape} {r k p₀ : ℕ} {a : ArrayRows} {M : Average} {Q T Y₀ K η : ℝ}
private def meanForward (D : Average) : Axes.Average :=
  ⟨D.moduli,D.positive,D.weight,D.nonneg,D.ν,D.finite⟩
private theorem normForward (h : NormBound M Q T Y₀ K η p₀ k) :
    Axes.NormBound (meanForward M) Q T Y₀ K η p₀ k := by
  intro S b hy hb hr
  exact h (backward S) b hy (rows_backward hb) hr
/-- Lemma 7.1, shortening to denominators divisible by r. -/
theorem shrink (hk : 0 < k) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) (hk₀ : 1 ≤ K) (he : 0 < η)
    (hK : NormBound M Q T Y₀ K η p₀ k) (hy : s.scale Q T ≤ Y₀) (ha : s.Rows a)
    (hrough : s.RoughRows p₀ a) (hr : 0 < r) (hr' : (r:ℝ) ≤ s.N/s.Z) :
    s.momentNorm M a r (2*k) ≤ K * (s.scale Q T * s.N)^η *
      (s.budget Q T k)^((↑(2*k:ℕ):ℝ)⁻¹) * shrinkWeight η r := by
  exact Axes.shrink (s := forward s) (M := meanForward M) (a := a)
    (r := r) (Y₀ := Y₀) (p₀ := p₀) hk hq ht hk₀ he (normForward hK)
    hy (rows_forward ha) hrough hr hr'
end
/-! ## 9. Bilinear progression remainders -/
namespace Bilinear
open AxesRecord.Tree
variable {k : ℕ} {σ c : ℝ}
/-- Positive multipliers i up to y/d with di congruent to r. -/ def progression (q d r : ℕ) (y : ℝ) :=
  (base (y/d)).filter fun i ↦ d*i ≡ r [MOD q]
/-- Exact discrepancy with main term y/(qd), set to zero when d and q share a divisor. -/
def remainder (q d r : ℕ) (y : ℝ) : ℝ :=
  if d.Coprime q then (progression q d r y).card - y/(q*(d:ℝ)) else 0
/-- Weighted discrepancy sum for a fixed first factor m. -/
def remSum (q m r : ℕ) (y : ℝ) (J : Finset ℕ) (β : ℕ → ℂ) :=
  ∑ n ∈ J, β n * (remainder q (m*n) r y:ℂ)
/-- Supremum over real endpoints and intervals satisfying P. -/
def spread (X : ℝ) (P : Finset ℕ → Prop) (β : ℕ → ℂ) (q m r : ℕ) :=
  sSup {v : ℝ | ∃ y : ℝ, 0 ≤ y ∧ y ≤ X ∧ ∃ J, P J ∧ v = ‖remSum q m r y J β‖}
/-- Maximum over reduced classes outside the first-factor sum. -/ def classMax (X M N : ℝ) (β : ℕ → ℂ) (q : ℕ) :=
  if h : (reduced q).Nonempty then
    (reduced q).sup' h fun r ↦ ∑ m ∈ base M, spread X (Segment N) β q m r
  else 0
/-- Dyadic sum of the maximal bilinear errors. -/
def bilinear (X M N Q : ℝ) (β : ℕ → ℂ) := ∑ q ∈ dyad Q, classMax X M N β q
/-- Theorem 9.1 with the published exponent. -/
theorem bilinear_progressions (hk : 2 ≤ k) (hs : 0 < σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      √X ≤ Q → 1 ≤ M → M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) →
      1 ≤ N → N ≤ Q^((1:ℝ)/k) → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-σ/200) := by
  unfold bilinear classMax
  rw [Maxima.transfer_segment]
  exact Axes.Bilinear.bilinear_progressions hk hs
/-- The full open range of exponents obtained by the finite-grid proof. -/
theorem bilinear_saving (hk : 2 ≤ k) (hs : 0 < σ) (hc : 0 < c) (hu : c < limit k σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      √X ≤ Q → 1 ≤ M → M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) →
      1 ≤ N → N ≤ Q^((1:ℝ)/k) → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-c) := by
  unfold bilinear classMax
  rw [Maxima.transfer_segment]
  exact Axes.Bilinear.bilinear_saving hk hs hc hu
/-- A single improved choice for every moment order. -/
theorem seventeenth (hk : 2 ≤ k) (hs : 0 < σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      √X ≤ Q → 1 ≤ M → M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) →
      1 ≤ N → N ≤ Q^((1:ℝ)/k) → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-σ/17) := by
  unfold bilinear classMax
  rw [Maxima.transfer_segment]
  exact Axes.Bilinear.seventeenth hk hs
end Bilinear
end AxesRecord
end
end
