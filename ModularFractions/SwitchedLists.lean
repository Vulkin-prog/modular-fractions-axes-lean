module

public import ModularFractions.FourierLists
public import ModularFractions.ListPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The switched weight, now integrated against the product of the rows -/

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
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q : ℝ}

theorem DenRange.evaluate (h : s.DenRange p) (hk : 0 < k)
    (Φ : ℝ → ℂ) (W : ℝ → ℝ) (T Q d : ℝ) (hs : 0 < S) :
    switched Φ W (k*log 2) (parameters T S (s.switchScale k Q) d)
      (S * s.y p) (s.logProduct p) =
      Φ (-T*s.y p) * W ((topSum p:ℝ)/Q/d) := by
  rw [switched,window_one h.log_range,Complex.ofReal_one,one_mul, parameters,
    h.coordinate hk]
  congr 2
  · simp only [← mul_assoc,div_mul_cancel₀ _ hs.ne']
  · rw [mul_left_comm _ S, ← mul_assoc, div_mul_eq_mul_div, mul_comm d S,
      ← mul_div_assoc, mul_div_mul_left _ _ hs.ne']
    congr 1
    ring

def combined (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (p : Fin k → ℕ × ℤ) :=
  (∏ i, f i (p i).1) * (rowsWeight b p * modular q x p)

def factors (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (t w : ℝ) :=
  ∏ i, s.F (twist (b i) (s.twisted (f i) w)) q x t 1

theorem factors_eq (hb : ∀ i, s.Rows (b i)) (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ)
    (S u w : ℝ) :
    s.factors b f q x (S*u) w =
      ∑ p ∈ s.lists (s.hulls b), combined b f q x p *
        (phase (w*s.logProduct p) * phase (u*(S*s.y p))) := by
  simpa only [factors,combined, mul_comm S u, mul_assoc u] using
    log_expansion hb f q x (S*u) w

theorem separated_sum (hb : ∀ i, s.Rows (b i)) (hk : 0 < k)
    (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ M) (hs : 0 < S) (hr : parameters T S (s.switchScale k Q) d ∈ ranges M)
    (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ) :
    (∑ p ∈ s.lists (s.hulls b), combined b f q x p *
      (Φ (-T*s.y p) * W ((topSum p:ℝ)/Q/d))) =
      ∫ w, ∫ u, s.factors b f q x (S*u) w * Signals.coeff Φ W (k*log 2) T S
        (s.switchScale k Q) d u w := by
  simp_rw [factors_eq hb,Signals.coeff]
  rw [← (weighted_family hp hw hc ha (k*log 2)).finite_inverse hr _
    (fun p ↦ S*s.y p) s.logProduct (combined b f q x)]
  refine sum_congr rfl fun p hh ↦ ?_
  rw [(range_of_list hh).evaluate hk _ _ _ _ _ hs]

end Shape

end
end
end Axes
