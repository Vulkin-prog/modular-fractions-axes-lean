module

public import ModularFractions.TailChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption at the full exponent with no interpolation at the preceding order -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}

structure Choice (k p₀ : ℕ) (η ε B : ℝ) : Prop where
  low : 0 < ε
  high : 0 < B
  all : ∀ I : Finset ℕ, ε * (∑ r ∈ I, seriesTerm (2*k) η r)^k ≤ 1/8
  marked : ∀ I : Finset ℕ, (∀ r ∈ I, p₀ < r) → B*(∑ r ∈ I, seriesTerm (2*k) η r)^k ≤ 1/8
  gap : ∀ (s : Shape) (a : ArrayRows), s.Rows a → s.RoughRows p₀ a →
    ∀ q x t, ‖s.discrepancy a q x t k‖ ≤
      ε*(s.squareSum a (2*k) s.shortLabels q x t)^k +
      B*(s.squareSum a (2*k) (s.markedLabels p₀) q x t)^k +
      (ε+B)*(s.squareSum a (2*k) s.longLabels q x t)^k

theorem choose (hk : 0 < k) (he : 0 < η) :
    ∃ (p₀ : ℕ) (ε B : ℝ), Choice k p₀ η ε B := by
  obtain ⟨ε,hε,h⟩ := small_coefficient k he
  obtain ⟨B,hB,hb⟩ := discrepancy_power hk hε
  obtain ⟨p,hp⟩ := tiny_coefficient (2*k) hk he hB
  exact ⟨p,ε,B,hε,hB,h,hp,fun s a ↦ hb s a p⟩

theorem Choice.short (h : Choice k p₀ η ε B) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T)
    (hK : NormBound M Q T Y₀ K η p₀ k) (hb : 0 ≤ K) (he : 0 < η)
    (hy : s.scale Q T ≤ Y₀) (ha : s.Rows a) (hr : s.RoughRows p₀ a) :
    ε*s.squareMoment M a k s.shortLabels + B*s.squareMoment M a k (s.markedLabels p₀)
      ≤ (1/4) * (K * s.cost Q T η k)^(2*k) := by
  have hc := s.cost_pos hq ht η k
  have hu := mul_le_mul_of_nonneg_left (short_moment hk hq ht hK hb he hy ha hr
    (Subset.refl _)) h.low.le
  have hv := mul_le_mul_of_nonneg_left (short_moment hk hq ht hK hb he hy ha hr
    (s.markedLabels_sub p₀)) h.high.le
  refine (add_le_add hu hv).trans ?_
  rw [← mul_assoc,← mul_assoc B,← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add (h.all _)
    (h.marked _ (fun r hg ↦ (mem_filter.mp hg).2))).trans_eq (by norm_num)) (by positivity)

theorem Choice.integrate (h : Choice k p₀ η ε B) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {Φ : ℝ → ℂ} {W : ℝ → ℝ}
    (hν : Characters ν Φ T) (hC : 0 ≤ C) (hW : ∀ x, 0 ≤ W x)
    (hK : NormBound (smoothAverage ν hC hq hW) Q T Y₀ K η p₀ k)
    (hb : 0 ≤ K) (he : 0 < η) (hy : s.scale Q T ≤ Y₀) (ha : s.Rows a)
    (hr : s.RoughRows p₀ a) :
    s.moment (smoothAverage ν hC hq hW) a 1 (2*k) ≤
      ‖s.coprimePart (doubled a k) Φ T C W Q‖ + ((1/4) * (K * s.cost Q T η k)^(2*k) +
        (ε+B)*s.squareMoment (smoothAverage ν hC hq hW) a k s.longLabels) := by
  let A := smoothAverage ν hC hq hW
  have hu := (s.fits_square A a (2*k) s.shortLabels k).times ε
  have hv := (s.fits_square A a (2*k) (s.markedLabels p₀) k).times B
  have hd := (s.fits_square A a (2*k) s.longLabels k).times (ε+B)
  refine (hν.gap s a k hC hq hW ((hu.plus hv).plus hd)
    (fun q _ x _ ↦ h.gap s a ha hr q x)).trans ?_
  rw [Average.plus (hu.plus hv) hd,Average.plus hu hv,Average.times,Average.times,Average.times]
  exact add_le_add_right (add_le_add_left (h.short hk hq ht hK hb he hy ha hr) _) _

end Shape

end
end
end Axes
