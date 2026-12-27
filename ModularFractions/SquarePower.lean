module

public import ModularFractions.Jensen
public import ModularFractions.IndependentMean
public import ModularFractions.Shrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power moments of positive divisor square sums -/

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

theorem squareSum_cont (s : Shape) (a : ArrayRows) (m : ℕ) (I : Finset ℕ)
    (q : ℕ) (x : ℤ) :
    Continuous (s.squareSum a m I q x) := by
  unfold squareSum
  exact continuous_finsetSum _ fun r _ ↦
    continuous_const.mul ((s.continuous_F a r q x).norm.pow _)

theorem fits_square (s : Shape) (M : Average) (a : ArrayRows) (m : ℕ) (I : Finset ℕ)
    (k : ℕ) :
    M.Fits (fun q x t ↦ s.squareSum a m I q x t ^ k) := by
  intro q _ x _
  refine Integrable.of_bound ((s.squareSum_cont a m I q x).pow k).aestronglyMeasurable
    ((∑ r ∈ I, tau r^(m-1) *
      (∑ n ∈ s.denominators q r, ∑ u ∈ s.primitive n, ‖a n u‖)^2)^k)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (s.squareSum_nn a m I q x t) _)]
  refine pow_le_pow_left₀ (s.squareSum_nn _ _ _ _ _ _) (sum_le_sum fun r _ ↦ ?_) _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (s.F_bound a r q x t) _) (pow_nonneg (tau_nonneg r) _)

theorem square_mean (m : ℕ) {c : ℕ → ℝ} (hk : 0 < k)
    (hi : ∀ r ∈ I, 0 < r) (hc : ∀ r ∈ I, 0 < c r)
    (hb : ∀ r ∈ I, s.moment M a r (2*k) ≤ H * c r^k) :
    M.mean (fun q x t ↦ s.squareSum a m I q x t ^ k) ≤
      (∑ r ∈ I, tau r^(m-1) * c r)^k * H := by
  refine Average.weighted (f := fun r q x t ↦ ‖s.F a q x t r‖^2)
    hk (fun r hr ↦ pow_pos (zero_lt_one.trans_le (one_le_tau (hi r hr))) _)
    hc (fun _ _ _ _ _ ↦ sq_nonneg _) ?_ (s.fits_square M a m I k) ?_
  · intro r _
    simp only [← pow_mul]
    exact Average.Fits.power M s a r (2*k)
  · intro r hr
    simp only [← pow_mul]
    rw [← Average.moment]
    exact hb r hr

theorem shrink_pos (η : ℝ) (hr : 0 < r) : 0 < shrinkWeight η r := by
  have ht := zero_lt_one.trans_le (one_le_tau hr)
  unfold shrinkWeight
  positivity

def seriesTerm (m : ℕ) (η : ℝ) (r : ℕ) := tau r^(m-1) * shrinkWeight η r ^ 2

theorem seriesTerm_pos (m : ℕ) (η : ℝ) (hr : 0 < r) : 0 < seriesTerm m η r :=
  mul_pos (pow_pos (zero_lt_one.trans_le (one_le_tau hr)) _)
    (pow_pos (shrink_pos η hr) _)

theorem square_of_norm (m : ℕ) (hk : 0 < k) (hi : ∀ r ∈ I, 0 < r)
    (hb : ∀ r ∈ I, s.momentNorm M a r (2*k) ≤ B * shrinkWeight η r) :
    M.mean (fun q x t ↦ s.squareSum a m I q x t ^ k) ≤
      (∑ r ∈ I, seriesTerm m η r)^k * B^(2*k) := by
  refine square_mean m (c := fun r ↦ shrinkWeight η r ^ 2) hk hi
    (fun r hr ↦ pow_pos (shrink_pos η (hi r hr)) _) ?_
  intro r hr
  rw [← s.momentNorm_pow M a r (by omega : 0 < 2*k),← pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (s.momentNorm_nonneg _ _ _ _) (hb r hr) _

end Shape

end
end
end Axes
