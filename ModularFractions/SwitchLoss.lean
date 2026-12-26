module

public import ModularFractions.SwitchScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two summed errors (errd) and (errq) -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin (2*k) → ℕ × ℤ} {Q Y L T c C K M : ℝ}
  {W : ℝ → ℝ} {w : (Fin (2*k) → ℕ × ℤ) → ℂ}
  {I : Fin (2*k) → ℕ → Finset ℤ}

theorem coeff_pos (k : ℕ) (hl : 0 < L) : 0 < coeff k L := by
  unfold coeff
  positivity

theorem errd (hi : s.Windows I) (h : Allowance Y 4 L) (hs : s.LargeScale (2*k) Q T Y)
    (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) :
    ∑ p ∈ s.lists I, divisorLoss Q (topSum p) ≤
      4 * L * coeff (2*k) L * s.budget Q T k := by
  have := h.pos
  have := coeff_pos (2*k) h.pos
  exact (hi.loss_sum h hs.size (by omega) hq hs.shift).trans
    (mul_le_mul_of_nonneg_left (s.big_radius hk hq ht) (by positivity))

theorem errq (hi : s.Windows I) (h : Allowance Y 4 L) (hs : s.LargeScale (2*k) Q T Y)
    (hk : 0 < k) (hq : 1/2 ≤ Q) (ht : 0 < T) (hc : 1 ≤ c) :
    (({p ∈ s.lists I | |s.y p| ≤ c/T}).card:ℝ) / Q ≤
      2 * c * coeff (2*k) L * s.budget Q T k := by
  have := coeff_pos (2*k) h.pos
  refine (div_le_div_of_nonneg_right (hi.at_radius h hs.size (by omega) hc ht hs.time)
    (by linarith : 0 ≤ Q)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (s.small_radius hk hq ht hc) (coeff_pos (2*k) h.pos).le).trans_eq ?_)
  all_goals ring

def switchCost (s : Shape) (Q T c : ℝ) (p : Fin (2*k) → ℕ × ℤ) :=
  (if |s.y p| ≤ c/T then 1/Q else 0) + divisorLoss Q (topSum p)

theorem switchCost_sum (hi : s.Windows I) (h : Allowance Y 4 L)
    (hs : s.LargeScale (2*k) Q T Y) (hk : 0 < k)
    (hq : 1/2 ≤ Q) (ht : 0 < T) (hc : 1 ≤ c) :
    ∑ p ∈ s.lists I, s.switchCost Q T c p ≤
      (2*c + 4) * L * coeff (2*k) L * s.budget Q T k := by
  simp only [switchCost, sum_add_distrib, ← sum_filter, sum_const,nsmul_eq_mul,mul_one_div]
  have hq' : 0 < Q := by linarith
  have hh := add_le_add (errq hi h hs hk hq ht hc) (errd hi h hs hk hq' ht)
  refine hh.trans ?_
  have := coeff_pos (2*k) h.pos
  have := s.budget_pos hq' ht k
  have hc' : 0 < c := by linarith
  linarith only [mul_le_mul_of_nonneg_right h.one
    (show 0 ≤ c * coeff (2*k) L * s.budget Q T k by positivity)]

theorem LargeScale.tau (h : Allowance Y 4 L) (hs : s.LargeScale (2*k) Q T Y)
    (hp : p ∈ s.lists I) (hr : Reduced p) :
    ((denProduct p).divisors.card:ℝ) ≤ L := by
  have hd : s.DenRange p := fun i ↦ (mem_lists.mp hp i).1
  exact h.divisors _ hr.den_pos.ne' (hd.product.2.trans
    (hs.product.trans ((by linarith [h.scale] : Y ≤ 2*Y).trans h.size)))

end Shape

end
end
end Axes
