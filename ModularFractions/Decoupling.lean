module

public import ModularFractions.EdgeFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the pairwise restrictions without a probabilistic hypothesis -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {M : ℕ}

variable {X : Type*} {S : Finset X} {n : X → ι → ℕ} {a : X → ℂ} {B : ℝ}

theorem split_pairs (a : X → ℂ) (hn : ∀ x ∈ S, ∀ i, 0 < n x i)
    (hu : ∀ x ∈ S, ∀ i, n x i < M) :
    ((colors ι M).card:ℂ) * ∑ x ∈ S with PairwiseUnit (n x), a x =
      ∑ u ∈ colors ι M, ∑ x ∈ S, (∏ i, rowFactor M u i (n x i)) * a x := by
  rw [sum_comm, sum_filter,mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← sum_mul, pair_average (hn x hx) (hu x hx)]
  split <;> simp

/-- It suffices to treat the sum without pairwise restrictions and
with one multiplier per row, bounded by the stated power of τ. -/
theorem remove_pairs (hM : 0 < M) (hn : ∀ x ∈ S, ∀ i, 0 < n x i)
    (hu : ∀ x ∈ S, ∀ i, n x i < M)
    (hb : ∀ u : ι → ℕ → ℂ, (∀ i m, 0 < m → ‖u i m‖ ≤ tau m ^ (Fintype.card ι - 1)) →
      ‖∑ x ∈ S, (∏ i, u i (n x i)) * a x‖ ≤ B) :
    ‖∑ x ∈ S with PairwiseUnit (n x), a x‖ ≤ B := by
  have hc : 0 < ((colors ι M).card:ℝ) := by rw [colors_card]; positivity
  apply le_of_mul_le_mul_left _ hc
  rw [← Complex.norm_natCast (colors ι M).card, ← norm_mul, split_pairs a hn hu, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := colors ι M) fun u _ ↦ hb (rowFactor M u) (rowFactor_bound M u)

end
end
end Axes
