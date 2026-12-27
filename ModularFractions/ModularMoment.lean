module

public import ModularFractions.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 2.1, with the maximum taken separately at each pair (q,x) -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

open Axes.Tree

variable {d e : Bool} {U V : ℕ → ℤ → Finset ℕ}

variable {S : Finset ℤ}

variable {F : ℕ → ℤ → Finset ℤ}

theorem compare_size (he : 0 < ε) (hH : 1 ≤ H) (hN : H ≤ N) (hn : N ≤ Q) (hq : 2 ≤ Q) :
    size N H Q ^ ε ≤ 5^ε * Q^ε := by
  rw [← Real.mul_rpow (by norm_num) (by linarith)]
  unfold size
  exact Real.rpow_le_rpow (by linarith) (by linarith) he.le

/-- Theorem 2.1, including the case k = 1. In that case the numerator interval
is the whole available support, as specified by the finite set of ranges. -/
theorem modular_moment (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → N ≤ Q → 2 ≤ Q →
      Panel N H a → peakSum N H Q k (both N a) ≤ B * Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := both_maxima hk he
  refine ⟨B*5^ε,by positivity,?_⟩
  intro N H Q a hH hN hn hq ha
  have hh := zero_lt_one.trans_le hH
  have hp := price_pos (hh.trans_le hN) hh (zero_lt_two.trans_le hq) k
  refine (h hH hN (by linarith) ha).trans ?_
  rw [mul_assoc B (5^ε)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (compare_size he hH hN hn hq) hB.le) hp.le

/-- The alternative in §2 in which n = N is included whenever N is an integer. -/
theorem modular_moment_closed (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → N ≤ Q → 2 ≤ Q →
      Panel N H a → (∀ n : ℕ, N = (n:ℝ) → Variation (a n) 1) →
      peakSum N H Q k (closed N a) ≤ B * Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := closed_maxima hk he
  refine ⟨B*5^ε,by positivity,?_⟩
  intro N H Q a hH hN hn hq ha ha'
  have hh := zero_lt_one.trans_le hH
  have hp := price_pos (hh.trans_le hN) hh (zero_lt_two.trans_le hq) k
  refine (h hH hN (by linarith) ha ha').trans ?_
  rw [mul_assoc B (5^ε)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (compare_size he hH hN hn hq) hB.le) hp.le

end Maxima

end
end
end Axes
