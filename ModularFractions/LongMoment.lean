module

public import ModularFractions.PowerCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Long divisors on the full real line -/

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
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

theorem long_moment (hk : 0 < k) (hc : 1 ≤ C) (he : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Average) (Q T B : ℝ), 0 < Q → 0 < T → 0 ≤ B →
      Moderate M Q T C B (2*k) → ∀ (s : Shape) (a : ArrayRows), s.Rows a →
        s.squareMoment M a k s.longLabels ≤ D * B * s.cost Q T η k^(2*k) := by
  let δ := min η 1
  obtain ⟨A,hA,h⟩ := weighted_estimates (le_refl (1:ℝ))
    (Nat.cast_nonneg (2*k-1)) (lt_min he zero_lt_one)
  have hc' := zero_lt_one.trans_le hc
  refine ⟨(A*C)^k,by positivity,?_⟩
  intro M Q T B hq ht hb hm s a ha
  have hn := s.Npos
  have hz := s.Zpos
  have hy := s.scale_pos hq ht
  let L := A*C * s.scale Q T^δ * (s.Z*s.N)
  have hl : 0 < L := by unfold L; positivity
  have hx : ∀ q ∈ M.moduli, ∀ x ∈ residues q, ∀ t,
      s.squareSum a (2*k) s.longLabels q x t ^ k ≤ L^k * growth T (2*k) t := by
    intro q hu x hx t
    have hh := (h s _ a q x t (hm.at_scale s hq ht hu hx t) ha).2
    simp only [Real.rpow_natCast] at hh
    have hl' : s.squareSum a (2*k) s.longLabels q x t ≤ L * (1+|t|/T) := by
      refine le_trans hh ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (loss_factor hc hy ht t (min_le_right η 1)) hA.le) (by positivity)).trans_eq ?_
      unfold L δ
      ring
    rw [growth]
    refine (pow_le_pow_left₀ (s.squareSum_nn _ _ _ _ _ _) hl' k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) (by omega)) (by positivity)
  refine (hm.compare (s.fits_square M a (2*k) s.longLabels k) (by positivity) hx).trans ?_
  refine le_trans (b := (A*C)^k * B * ((s.scale Q T^δ)^k * ((s.Z*s.N)^k * Q))) ?_
    (mul_le_mul_of_nonneg_left (s.base_power hk hq ht he (min_le_left η 1)) (by positivity))
  unfold L
  simp only [mul_pow]
  exact le_of_eq (by ring)

end Shape

end
end
end Axes
