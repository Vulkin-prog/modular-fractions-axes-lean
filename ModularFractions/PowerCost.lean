module

public import ModularFractions.Moderate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing the basic measure and the complementary errors with the target cost -/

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

theorem scale_one (s : Shape) (hq : 0 < Q) (ht : 0 < T) : 1 ≤ s.scale Q T :=
  one_le_two.trans (s.scale_two hq ht)

theorem basic_cost (s : Shape) (k : ℕ) (hq : 0 < Q) (ht : 0 < T) :
    (s.Z*s.N)^k * Q ≤ s.budget Q T k := by
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  rw [budget]
  split
  next h => simp [h]
  exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)

theorem cost_power (s : Shape) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (η : ℝ) :
    s.cost Q T η k ^ (2*k) = ((s.scale Q T*s.N)^η)^(2*k) * s.budget Q T k := by
  rw [cost,mul_pow,root,Real.rpow_inv_natCast_pow (s.budget_pos hq ht k).le (by omega)]

theorem cost_factor (s : Shape) (hq : 0 < Q) (ht : 0 < T) (he : 0 < η) :
    1 ≤ (s.scale Q T*s.N)^η :=
  Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (s.scale_one hq ht) s.None) he.le

theorem cost_lower (s : Shape) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (he : 0 < η)
    (hj : j ≤ 2*k) (hd : δ ≤ η) :
    (s.scale Q T ^ δ)^j * s.budget Q T k ≤ s.cost Q T η k ^ (2*k) := by
  have hy := s.scale_pos hq ht
  have hy' := s.scale_one hq ht
  rw [s.cost_power hk hq ht]
  apply mul_le_mul_of_nonneg_right _ (s.budget_pos hq ht _).le
  refine (pow_le_pow_left₀ (by positivity) ?_ j).trans (pow_le_pow_right₀
    (s.cost_factor hq ht he) hj)
  exact (Real.rpow_le_rpow_of_exponent_le hy' hd).trans
    (Real.rpow_le_rpow hy.le (le_mul_of_one_le_right hy.le s.None) he.le)

theorem base_power (s : Shape) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (he : 0 < η)
    (hd : δ ≤ η) :
    (s.scale Q T^δ)^k * ((s.Z*s.N)^k * Q) ≤ s.cost Q T η k ^ (2*k) :=
  (mul_le_mul_of_nonneg_left (s.basic_cost k hq ht) (pow_nonneg
    (Real.rpow_nonneg (s.scale_pos hq ht).le _) _)).trans (s.cost_lower hk hq ht he (by omega) hd)

theorem linear_cost (s : Shape) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (he : 0 < η) :
    s.scale Q T ^ η * s.budget Q T k ≤ s.cost Q T η k ^ (2*k) := by
  simpa only [pow_one] using s.cost_lower hk hq ht he (by omega : 1 ≤ 2*k) (le_refl η)

end Shape

end
end
end Axes
