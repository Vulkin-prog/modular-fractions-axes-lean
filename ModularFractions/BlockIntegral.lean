module

public import ModularFractions.ProductWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Keeping both nonzero residues and divisors inside the integral -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q c B : ℝ}
    {f : Fin k → ℕ → ℂ}
    {q : ℕ} {x : ℤ} {j : ℕ} {L : Finset ℕ} {d' : ℕ → ℝ}

def insideSum (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q d : ℝ) (q : ℕ) (x : ℤ) (S w : ℝ) :=
  ∫ u, s.factors b f q x (S*u) w * Signals.coeff Φ W (k*log 2) T S
    (s.switchScale k Q) d u w

theorem single_integral (hb : ∀ i, s.Rows (b i)) (hk : 0 < k)
    (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ M) (hs : 0 < S) (hr : parameters T S (s.switchScale k Q) d ∈ ranges M)
    (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ) :
    s.singleSum b f Φ T W Q d q x = ∫ w, s.insideSum b f Φ T W Q d q x S w :=
  separated_sum hb hk hp hw hc ha hs hr f q x

theorem insideSum_int (hb : ∀ i, s.Rows (b i))
    (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ M) (hr : parameters T S (s.switchScale k Q) d ∈ ranges M)
    (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ) :
    Integrable (s.insideSum b f Φ T W Q d q x S) := by
  unfold insideSum
  simp_rw [factors_eq hb]
  exact (weighted_family hp hw hc ha (k*log 2)).finite_integrable hr _
    (fun p ↦ S*s.y p) s.logProduct (combined b f q x)

def blockNorm (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (L : Finset ℕ) (S w : ℝ) (j : ℕ) :=
  ∑ q ∈ L, (∑ x ∈ residues q, s.sliceNorm b f q x S w j) / q

def halfBlock (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (d' : ℕ → ℝ) (L : Finset ℕ) :=
  ∑ q ∈ L, (∑ x ∈ residues q, s.singleSum b f Φ T W Q (d' q) q x) / q

def fixed (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (d' : ℕ → ℝ) (L : Finset ℕ) (S w : ℝ) :=
  ∑ q ∈ L, (∑ x ∈ residues q, s.insideSum b f Φ T W Q (d' q) q x S w) / q

theorem halfBlock_eq (hb : ∀ i, s.Rows (b i)) (hk : 0 < k)
    (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ M) (hs : 0 < S)
    (hr : ∀ q ∈ L, parameters T S (s.switchScale k Q) (d' q) ∈ ranges M)
    (f : Fin k → ℕ → ℂ) :
    s.halfBlock b f Φ T W Q d' L = ∫ w, s.fixed b f Φ T W Q d' L S w := by
  have hh (q : ℕ) (hq : q ∈ L) :=
    integrable_finsetSum (residues q) (fun x _ ↦ insideSum_int hb hp hw hc ha (hr q hq) f q x)
  unfold halfBlock fixed
  rw [integral_finsetSum _ (fun q hq ↦ (hh q hq).div_const (q:ℂ))]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [integral_div,integral_finsetSum _ (fun x _ ↦ insideSum_int hb hp hw hc ha (hr q hq) f q x)]
  exact congrArg (· / (q:ℂ))
    (sum_congr rfl fun x _ ↦ single_integral hb hk hp hw hc ha hs (hr q hq) f q x)

theorem fixed_bound (hj : 2 ≤ j) (s : Shape)
    (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (h : ∀ q ∈ L, ∀ u, ‖Signals.coeff Φ W (k*log 2) T S (s.switchScale k Q) (d' q) u d‖ ≤
      B * decay j u) :
    ‖s.fixed b f Φ T W Q d' L S d‖ ≤ B * s.blockNorm b f L S d j := by
  rw [fixed,blockNorm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq ↦ ?_)
  rw [norm_div,Complex.norm_natCast,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦
    scale_integral hj s b f q x S d _ _ (h q hq))

theorem single_sign (hb : ∀ i, s.Rows (b i)) (hk : 0 < k)
    (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ M) (hs : 0 < S)
    (hr : ∀ q ∈ L, parameters T S (s.switchScale k Q) (d' q) ∈ ranges M)
    (hj : 2 ≤ j) (hB : 0 ≤ B)
    (hg : ∀ q ∈ L, ∀ u w, ‖Signals.coeff Φ W (k*log 2) T S
      (s.switchScale k Q) (d' q) u w‖ ≤ B * decay j w * decay j u)
    {R : ℝ} (htop : ∀ w, s.blockNorm b f L S w j ≤ R) :
    ‖s.halfBlock b f Φ T W Q d' L‖ ≤ B * decayMass j * R := by
  rw [halfBlock_eq hb hk hp hw hc ha hs hr,decayMass,← integral_const_mul,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (((decay_int hj).const_mul B).mul_const R) ?_)
  filter_upwards with w
  exact (fixed_bound hj s b f (fun q hq u ↦ hg q hq u w)).trans
    (mul_le_mul_of_nonneg_left (htop w) (mul_nonneg hB (decay_pos j w).le))

theorem both_eq (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (L : Finset ℕ) :
    ∑ q ∈ L, s.signedSum b f Φ T W Q q =
      s.halfBlock b f Φ T W Q (fun q ↦ q) L +
        s.halfBlock b f Φ T W Q (fun q ↦ -q) L := by
  simp only [signedSum,halfBlock, sum_add_distrib, add_div]

end Shape

end
end
end Axes
