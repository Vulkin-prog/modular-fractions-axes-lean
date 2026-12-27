module

public import ModularFractions.SquarePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the two square sums without a lower moment for the shared terms -/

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

theorem power_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u+v)^k ≤ 2^k * (u^k + v^k) := by
  rcases le_total u v with h|h
  · refine (pow_le_pow_left₀ (add_nonneg hu hv) (show u+v ≤ 2*v by linarith) k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hu _)) (by positivity)
  refine (pow_le_pow_left₀ (add_nonneg hu hv) (show u+v ≤ 2*u by linarith) k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hv _)) (by positivity)

theorem marked_young (hk : 0 < k) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (2*k:ℕ) * (√v * √u ^ (2*k-1)) ≤ ε * u^k + B * v^k := by
  let m := ((2*k:ℕ):ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hh (u : ℝ) (hu : 0 ≤ u) : √u * √u^(2*k-1) = u^k := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*k),pow_mul,Real.sq_sqrt hu]
  refine ⟨m * (m/ε)^(2*k-1),by positivity,?_⟩
  intro u v hu hv
  change m * _ ≤ _
  rw [← mul_assoc]
  rcases le_total (m * √v) (ε * √u) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ √u^(2*k-1))).trans_eq
      (by rw [mul_assoc,hh u hu])
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hd : √u ≤ m/ε*√v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
    exact h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg u) hd (2*k-1))
    (by positivity : 0 ≤ m*√v)).trans_eq ?_
  rw [mul_pow,← hh v hv]
  ring

theorem three_cost (hk : 0 < k) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v d : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ d →
      (2*k:ℕ) * (√(v+d) * √(u+d) ^ (2*k-1)) ≤
        ε*u^k + B*v^k + (ε+B)*d^k := by
  obtain ⟨B,hB,h⟩ := marked_young hk (by positivity : 0 < ε/2^k)
  refine ⟨B*2^k,by positivity,?_⟩
  intro u v d hu hv hd
  refine (h _ _ (by positivity) (by positivity)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (power_add hu hd k) (by positivity))
    (mul_le_mul_of_nonneg_left (power_add hv hd k) hB.le)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  ring

end Shape

end
end
end Axes
