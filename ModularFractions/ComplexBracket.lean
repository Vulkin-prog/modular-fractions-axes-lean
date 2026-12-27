module

public import ModularFractions.FiniteEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided real estimates under complex weights -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}


def modulus (β : ℕ → ℂ) (i : ℕ) : ℂ := ‖β i‖

theorem modulus_bound (hβ : ∀ i, ‖β i‖ ≤ 1) : ∀ i, ‖modulus β i‖ ≤ 1 := by
  intro i
  simpa only [modulus,Complex.norm_real,norm_norm] using hβ i

theorem compare_one (h : v-D ≤ x ∧ x ≤ u+D) (hD : 0 ≤ D)
    (b : ℂ) (hb : ‖b‖ ≤ 1) :
    ‖b * (x:ℂ) - b * (u:ℂ)‖ ≤ ‖b‖*u - ‖b‖*v + 3*D := by
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hr : |x-u| ≤ u-v+3*D := by rw [abs_le]; constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left hr (norm_nonneg b)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hb hD]

theorem real_weight (J : Finset ℕ) (u : ℕ → ℝ) (β : ℕ → ℂ) :
    |∑ n ∈ J, ‖β n‖*u n| = ‖∑ n ∈ J, modulus β n * (u n:ℂ)‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,modulus]

theorem weighted_bracket (hβ : ∀ i, ‖β i‖ ≤ 1) {f g h : ℕ → ℝ}
    (hD : 0 ≤ D) (he : ∀ i ∈ J, h i-D ≤ f i ∧ f i ≤ g i+D) :
    ‖∑ i ∈ J, β i * (f i:ℂ)‖ ≤
      ‖∑ i ∈ J, β i * (g i:ℂ)‖ +
      ‖∑ i ∈ J, modulus β i * (g i:ℂ)‖ +
      ‖∑ i ∈ J, modulus β i * (h i:ℂ)‖ + J.card*(3*D) := by
  have hh : ‖(∑ i ∈ J, β i * (f i:ℂ)) - ∑ i ∈ J, β i * (g i:ℂ)‖ ≤
      ∑ i ∈ J, (‖β i‖*g i - ‖β i‖*h i + 3*D) := by
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ compare_one (he i hi) hD _ (hβ i))
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
  rw [← real_weight,← real_weight]
  have hb := norm_sub_norm_le (∑ i ∈ J, β i * (f i:ℂ)) (∑ i ∈ J, β i * (g i:ℂ))
  linarith only [hb,hh,le_abs_self (∑ i ∈ J, ‖β i‖*g i),
    neg_le_abs (∑ i ∈ J, ‖β i‖*h i)]

end Bilinear

end
end
end Axes
