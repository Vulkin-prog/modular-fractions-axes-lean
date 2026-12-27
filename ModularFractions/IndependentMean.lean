module

public import ModularFractions.PairTail
public import ModularFractions.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identity of the coprime contribution and its separate-frequency average -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open Graph

variable {k j n r p₀ : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {a : ArrayRows} {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q t : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℕ} {x : ℤ}

theorem int_independent (ν : Measure ℝ) [IsFiniteMeasure ν] (s : Shape)
    (b : Fin k → ArrayRows) (q : ℕ) (x : ℤ) :
    Integrable (s.independentSum b q x) ν := by
  unfold independentSum
  simp only [← sum_filter]
  exact integrable_finsetSum _ fun p _ ↦
    ((int_unit ν (s.y p)).const_mul (modular q x p)).const_mul (rowsWeight b p)

theorem Characters.pair_sum (h : Characters ν Φ T)
    (s : Shape) (b : Fin (2*k) → ArrayRows) (q : ℕ) (x : ℤ) :
    (∫ t, s.independentSum b q x t ∂ν) =
      ∑ p ∈ s.lists (s.hulls b), s.pairWeight b Φ T p * modular q x p := by
  simp only [independentSum,pairWeight,ite_mul,zero_mul,← sum_filter]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,h _]
    exact sum_congr rfl fun _ _ ↦ by ring
  exact fun p _ ↦ ((int_unit ν (s.y p)).const_mul _).const_mul _

theorem Characters.independent (h : Characters ν Φ T)
    (s : Shape) (b : Fin (2*k) → ArrayRows) (hC : 0 ≤ C) (hQ : 0 < Q)
    (hW : ∀ t, 0 ≤ W t) :
    (smoothAverage ν hC hQ hW).complexMean (s.independentSum b) =
      s.coprimePart b Φ T C W Q := by
  simp only [Average.complexMean,smoothAverage,h.pair_sum,coprimePart,switchSum,
    Complex.ofReal_div,Complex.ofReal_natCast,mul_sum]
  rw [sum_comm (s := s.lists _)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_comm (s := residues q)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← mul_sum,← mul_sum,← modular_sum]
  ring

theorem Characters.gap (h : Characters ν Φ T) (s : Shape) (a : ArrayRows) (k : ℕ)
    (hC : 0 ≤ C) (hQ : 0 < Q) (hW : ∀ t, 0 ≤ W t)
    {g : ℕ → ℤ → ℝ → ℝ} (hg : (smoothAverage ν hC hQ hW).Fits g)
    (he : ∀ q ∈ segment C Q, ∀ x ∈ residues q, ∀ t,
      ‖s.discrepancy a q x t k‖ ≤ g q x t) :
    s.moment (smoothAverage ν hC hQ hW) a 1 (2*k) ≤
      ‖s.coprimePart (doubled a k) Φ T C W Q‖ + (smoothAverage ν hC hQ hW).mean g := by
  rw [Average.moment,← h.independent s _ hC hQ hW]
  exact Average.gap (Average.Fits.power _ s a 1 (2*k))
    (fun q _ x _ ↦ int_independent ν s _ q x) hg he

end Shape

end
end
end Axes
