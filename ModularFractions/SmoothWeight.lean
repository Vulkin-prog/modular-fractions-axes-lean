module

public import ModularFractions.SmoothSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometric summability of the restoration weights for all divisors -/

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

theorem smooth_total (p₀ : ℕ) (he : 0 < η) :
    ∃ B, 0 ≤ B ∧ ∀ s : Shape, (∑ r ∈ s.smoothLabels p₀, (r:ℝ)^(-η)) ≤ B := by
  let f : ℕ →* ℝ := {
    toFun := fun n ↦ (n:ℝ)^(-η)
    map_one' := by simp
    map_mul' := by
      intro i j
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] }
  have hf (n : ℕ) : ‖f n‖ = (n:ℝ)^(-η) := Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    rw [hf]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr he)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp (p₀+1)).1
  refine ⟨∑' r : Nat.smoothNumbers (p₀+1), ‖f r‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun s ↦ ?_⟩
  have hh := h.sum_le_tsum (s.labels.subtype (· ∈ Nat.smoothNumbers (p₀+1))) (fun _ _ ↦ norm_nonneg _)
  rw [sum_subtype_eq_sum_filter (fun n ↦ ‖f n‖)] at hh
  simpa only [smoothLabels,hf] using hh

theorem shrink_sum_factor (η : ℝ) :
    ∃ B, 0 < B ∧ ∀ r : ℕ, 0 < r → shrinkWeight η r ≤ B * (r:ℝ)^(-η) := by
  obtain ⟨B,hB,h⟩ := divisor_bound (by norm_num : (0:ℝ)<1/2)
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro r hr
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold shrinkWeight tau
  refine (mul_le_mul_of_nonneg_left (h r hr.ne') (by positivity)).trans_eq ?_
  rw [← mul_assoc,mul_comm _ B,mul_assoc,← Real.rpow_add hr']
  ring_nf

end Shape

end
end
end Axes
