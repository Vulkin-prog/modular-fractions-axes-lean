module

public import ModularFractions.WindowMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A band-limited nonnegative Schwartz weight by Plancherel -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open scoped SchwartzMap InnerProductSpace
variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

variable {φ : 𝓢(ℝ,ℝ)} {ψ : 𝓢(ℝ,ℂ)}

def squareTransform (ψ : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℝ) :=
  SchwartzMap.pairing (innerSL ℝ) (𝓕 ψ) (𝓕 ψ)

theorem square_value (ψ : 𝓢(ℝ,ℂ)) (u : ℝ) : squareTransform ψ u = ‖𝓕 ψ u‖^2 := by
  rw [squareTransform,SchwartzMap.pairing_apply_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]

theorem translate_transform (g : ℝ → ℂ) (z u : ℝ) :
    𝓕 (fun x ↦ g (x-z)) u = phase (u*(-z)) * 𝓕 g u := by
  rw [transform,transform,← integral_const_mul,
    ← integral_sub_right_eq_self (fun x ↦ phase (u*(-z)) * (phase (x*(-u)) * g x)) z]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc,← phase_add,show u * -z + (x-z) * -u = x * -u by ring]

theorem correlation (h : HasCompactSupport (ψ : ℝ → ℂ)) (z : ℝ) :
    testTransform (squareTransform ψ) z = ∫ x, ⟪ψ x,ψ (x-z)⟫_ℂ := by
  have hh : HasCompactSupport (fun x ↦ ψ (x-z)) := h.comp_homeomorph (Homeomorph.subRight z)
  have hc : ContDiff ℝ ∞ (fun x ↦ ψ (x-z)) := (ψ.smooth ⊤).comp
    (contDiff_id.sub contDiff_const)
  let g := hh.toSchwartzMap hc
  change _ = ∫ x, ⟪ψ x,g x⟫_ℂ
  rw [← SchwartzMap.integral_inner_fourier_fourier ψ g,testTransform,transform]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have h₁ : 𝓕 g u = phase (u*(-z)) • (𝓕 ψ u) := translate_transform ψ z u
  rw [h₁,inner_smul_right,inner_self_eq_norm_sq_to_K,square_value,Complex.ofReal_pow]
  rfl

theorem square_compact (hh : ∀ t, ψ t ≠ 0 → |t| ≤ R) :
    HasCompactSupport (testTransform (squareTransform ψ)) := by
  have h : HasCompactSupport (ψ : ℝ → ℂ) := by
    refine HasCompactSupport.intro (slab_compact R) (fun t ht ↦ by_contra ?_)
    exact fun he ↦ ht (abs_le.mp (hh t he))
  refine HasCompactSupport.intro (slab_compact (2*R)) (fun z hz ↦ ?_)
  rw [correlation h z]
  have hv : ∀ x, ⟪ψ x,ψ (x-z)⟫_ℂ = 0 := by
    intro x
    by_cases h₁ : ψ x = 0
    · rw [h₁,inner_zero_left]
    by_cases h₂ : ψ (x-z) = 0
    · rw [h₂,inner_zero_right]
    obtain ⟨hl,hu⟩ := abs_le.mp (hh x h₁)
    obtain ⟨hl',hu'⟩ := abs_le.mp (hh (x-z) h₂)
    exact (hz ⟨by linarith, by linarith⟩).elim
  simp only [hv,integral_zero]

end Shape

end
end
end Axes
