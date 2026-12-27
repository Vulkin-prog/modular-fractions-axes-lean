module

public import ModularFractions.TailPower
public import ModularFractions.StarSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three positive sums for the whole shared contribution -/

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

def shortLabels (s : Shape) := s.labels.filter fun r : ℕ ↦ (r:ℝ) ≤ s.N/s.Z
def longLabels (s : Shape) := s.labels.filter fun r : ℕ ↦ s.N/s.Z < (r:ℝ)
def markedLabels (s : Shape) (p₀ : ℕ) := s.shortLabels.filter fun r ↦ p₀ < r

theorem shortLabels_sub (s : Shape) : s.shortLabels ⊆ s.labels := filter_subset _ _
theorem markedLabels_sub (s : Shape) (p₀ : ℕ) : s.markedLabels p₀ ⊆ s.shortLabels :=
  filter_subset _ _

theorem square_split (s : Shape) (a : ArrayRows) (m : ℕ) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.squareSum a m s.labels q x t = s.squareSum a m s.shortLabels q x t +
      s.squareSum a m s.longLabels q x t := by
  simp only [squareSum,shortLabels,longLabels,← not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem square_tail (s : Shape) (a : ArrayRows) (m p₀ : ℕ) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.squareSum a m (s.labels.filter (fun r ↦ p₀ < r)) q x t ≤
      s.squareSum a m (s.markedLabels p₀) q x t + s.squareSum a m s.longLabels q x t := by
  unfold squareSum
  rw [← sum_filter_add_sum_filter_not (s.labels.filter (fun r ↦ p₀ < r))
    (fun r : ℕ ↦ (r:ℝ) ≤ s.N/s.Z)]
  have he : (s.labels.filter fun r ↦ p₀ < r).filter (fun r : ℕ ↦ (r:ℝ) ≤ s.N/s.Z) =
      s.markedLabels p₀ := by
    ext r
    simp [markedLabels,shortLabels,and_comm,and_left_comm]
  rw [he]
  refine add_le_add_right (sum_le_sum_of_subset_of_nonneg ?_ ?_) _
  · intro r hr
    simp only [mem_filter,not_le] at hr
    exact mem_filter.mpr ⟨hr.1.1,hr.2⟩
  exact fun r _ _ ↦ mul_nonneg (pow_nonneg (tau_nonneg r) _) (sq_nonneg _)

theorem discrepancy_power (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (a : ArrayRows) (p₀ : ℕ), s.Rows a → s.RoughRows p₀ a →
      ∀ q x t, ‖s.discrepancy a q x t k‖ ≤
        ε*(s.squareSum a (2*k) s.shortLabels q x t)^k +
        B*(s.squareSum a (2*k) (s.markedLabels p₀) q x t)^k +
        (ε+B)*(s.squareSum a (2*k) s.longLabels q x t)^k := by
  obtain ⟨B,hB,h⟩ := three_cost hk he
  refine ⟨B,hB,?_⟩
  intro s a p₀ ha hr q x t
  refine (discrepancy_tail ha hr q x t k).trans ?_
  rw [square_split]
  refine le_trans ?_ (h _ _ _ (s.squareSum_nn _ _ _ _ _ _) (s.squareSum_nn _ _ _ _ _ _)
    (s.squareSum_nn _ _ _ _ _ _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (s.square_tail _ _ _ _ _ _)) (by positivity)) (by positivity)

end Shape

end
end
end Axes
