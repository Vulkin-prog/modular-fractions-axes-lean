module

public import ModularFractions.SquarePower
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A summable upper bound for the marked graph and its tails -/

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

theorem seriesTerm_nn (m : ℕ) (η : ℝ) (r : ℕ) : 0 ≤ seriesTerm m η r :=
  mul_nonneg (pow_nonneg (tau_nonneg _) _) (sq_nonneg _)

theorem seriesTerm_as (m : ℕ) (η : ℝ) (r : ℕ) :
    seriesTerm m η r = tau r^((m-1)+2) * (r:ℝ)^(-(1:ℝ)-2*η) := by
  rw [seriesTerm,shrinkWeight,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    pow_add,show (-(1/2:ℝ)-η) * ((2:ℕ):ℝ) = -1-2*η by norm_num;ring]
  ring

theorem series_summable (m : ℕ) (he : 0 < η) : Summable (seriesTerm m η) := by
  let j := m-1+2
  have hj : 0 < (j:ℝ) := by unfold j; positivity
  obtain ⟨B,hB,h⟩ := PrimeVariance.divisor_bound (div_pos he hj)
  have hs := Real.summable_nat_rpow.mpr (show -1 - η < -1 by linarith)
  refine Summable.of_norm_bounded_eventually (hs.mul_left (B^j)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr' : 0 < (r:ℝ) := by positivity
  rw [Real.norm_of_nonneg (seriesTerm_nn _ _ _),seriesTerm_as]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (tau_nonneg _) (h r hr.ne') j) (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hr'.le,div_mul_cancel₀ _ hj.ne',mul_assoc,
    ← Real.rpow_add hr']
  congr 2
  ring

theorem series_total (m : ℕ) (he : 0 < η) :
    ∃ B, 1 ≤ B ∧ ∀ I : Finset ℕ, (∑ r ∈ I, seriesTerm m η r) ≤ B :=
  ⟨max 1 (∑' r, seriesTerm m η r), le_max_left _ _, fun I ↦
    ((series_summable m he).sum_le_tsum I (fun _ _ ↦ seriesTerm_nn _ _ _)).trans
      (le_max_right _ _)⟩

theorem series_tail (m : ℕ) (he : 0 < η) (hd : 0 < δ) :
    ∃ p₀ : ℕ, ∀ I : Finset ℕ, (∀ r ∈ I, p₀ < r) → (∑ r ∈ I, seriesTerm m η r) ≤ δ := by
  obtain ⟨F,hF⟩ := summable_iff_vanishing.mp (series_summable m he)
    (Set.Iio δ) (Iio_mem_nhds hd)
  refine ⟨F.sup id,fun I hi ↦ le_of_lt (hF I ?_)⟩
  exact disjoint_left.mpr fun r hr hf ↦ not_le.mpr (hi r hr) (le_sup (f := id) hf)

end Shape

end
end
end Axes
