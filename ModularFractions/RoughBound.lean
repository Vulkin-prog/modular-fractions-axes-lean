module

public import ModularFractions.LongMoment
public import ModularFractions.OneLabel
public import ModularFractions.Coprime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform rough moment by finite descent, with a fixed averaging measure -/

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

theorem Profile.rough_bound (h : Profile Φ A c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hk : 0 < k) (ih : Hybrid (k-1)) (he : 0 < η) (hB : 0 ≤ B) :
    ∃ (p₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (Q T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν],
      1/2 ≤ Q → 1 ≤ T → Characters ν Φ T → ∀ (hC : 0 ≤ C) (hq : 0 < Q),
      Moderate (smoothAverage ν hC hq hW) Q T C B (2*k) →
      ∀ Y₀, NormBound (smoothAverage ν hC hq hW) Q T Y₀ K η p₀ k := by
  obtain ⟨p₀,ε,R,hR⟩ := choose hk he
  obtain ⟨F,hF,hf⟩ := h.coprime hp hw hc hk ih he
  obtain ⟨G,hG,hg⟩ := long_moment hk hc.size he
  let D := F+(ε+R)*(G*B)
  have hD : 0 ≤ D := add_nonneg hF (mul_nonneg (add_pos hR.low hR.high).le (by positivity))
  refine ⟨p₀,root (2*D+2) (2*k),Real.rpow_nonneg (by positivity) _,?_⟩
  intro Q T ν _ hq' ht' hν hC hq hm Y₀
  let M := smoothAverage ν hC hq hW
  have ht : 0 < T := by linarith
  apply PowerBound.norm _ hk hq ht (by positivity)
  refine power_descend hD ?_ (power_start hk hq ht he hB hm Y₀ p₀)
  intro L hL hK s a hy ha hr
  have ht₀ := hR.integrate hk hq ht hν hC hW (hK.norm hk hq ht hL)
    (Real.rpow_nonneg hL _) he hy ha hr
  have ht₁ := hf s (doubled a k) (ha.doubled k) Q T hq' ht'
  rw [mul_assoc] at ht₁
  have ht₂ := ht₁.trans (mul_le_mul_of_nonneg_left (s.linear_cost hk hq ht he) hF)
  have ht₃ := hg M Q T B hq ht hB hm s a ha
  refine ht₀.trans ((add_le_add ht₂ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ht₃ (add_pos hR.low hR.high).le))).trans_eq ?_)
  rw [mul_pow,root,Real.rpow_inv_natCast_pow hL (by omega)]
  unfold D
  ring

end Shape

end
end
end Axes
