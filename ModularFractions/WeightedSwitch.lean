module

public import ModularFractions.SwitchLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted switch from (firstzero) to (secondzero) -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin (2*k) → ℕ × ℤ} {Q Y L T c C K M : ℝ}
  {W : ℝ → ℝ} {w : (Fin (2*k) → ℕ × ℤ) → ℂ}
  {I : Fin (2*k) → ℕ → Finset ℤ}

structure Restricted (s : Shape) (I : Fin (2*k) → ℕ → Finset ℤ)
    (w : (Fin (2*k) → ℕ × ℤ) → ℂ) (M c T : ℝ) : Prop where
  bound : ∀ p ∈ s.lists I, ‖w p‖ ≤ M
  reduced : ∀ p ∈ s.lists I, w p ≠ 0 → Reduced p
  support : ∀ p ∈ s.lists I, w p ≠ 0 → |s.y p| ≤ c/T

theorem Restricted.error (hw : s.Restricted I w M c T)
    (hm : 0 ≤ M) (hq : 0 < Q) (h : Allowance Y 4 L) (hs : s.LargeScale (2*k) Q T Y)
    (hK : 0 ≤ K) (he : ∀ p : Fin (2*k) → ℕ × ℤ, Reduced p →
      ‖switchSum C W Q p - shiftedSum C W Q p‖ ≤
        (denProduct p).divisors.card * K * (1/Q + divisorLoss Q (topSum p))) (hp : p ∈ s.lists I) :
    ‖w p * switchSum C W Q p - w p * shiftedSum C W Q p‖ ≤
      M * (L*K) * s.switchCost Q T c p := by
  have hd := divisorLoss_nonneg hq (topSum p)
  have := h.pos
  by_cases hn : w p = 0
  · rw [hn,zero_mul,zero_mul,sub_self,norm_zero,switchCost]
    split <;> positivity
  have hr := hw.reduced p hp hn
  rw [← mul_sub, norm_mul, switchCost, ite_eq_left (hw.support p hp hn), mul_assoc]
  exact mul_le_mul (hw.bound p hp) ((he p hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (LargeScale.tau h hs hp hr) hK) (by positivity))) (norm_nonneg _) hm

theorem Restricted.comparison (hi : s.Windows I) (hw : s.Restricted I w M c T)
    (hk : 0 < k) (hm : 0 ≤ M) (hc : 1 ≤ c) (hq : 1/2 ≤ Q) (ht : 0 < T)
    (h : Allowance Y 4 L) (hs : s.LargeScale (2*k) Q T Y)
    (hK : 0 ≤ K) (he : ∀ p : Fin (2*k) → ℕ × ℤ, Reduced p →
      ‖switchSum C W Q p - shiftedSum C W Q p‖ ≤
        (denProduct p).divisors.card * K * (1/Q + divisorLoss Q (topSum p))) :
    ‖(∑ p ∈ s.lists I, w p * switchSum C W Q p) -
        ∑ p ∈ s.lists I, w p * shiftedSum C W Q p‖ ≤
      M * (K * (2*c+4) * 16 * 32^(2*k)) * L^(2*(2*k)+4) * s.budget Q T k := by
  have := h.pos
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p hp ↦
    hw.error hm (by linarith : 0 < Q) h hs hK he hp)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (switchCost_sum hi h hs hk hq ht hc)
    (by positivity : 0 ≤ M*(L*K))).trans_eq ?_
  unfold coeff
  rw [show 2*(2*k)+4 = (2*(2*k)+2)+2 by omega, pow_add L _ 2]
  ring

/-- Uniform in all bounded weights on reduced lists supported on the
indicated interval. This includes the weighted Fourier cutoff of §6. -/
theorem weighted_switch (hW : Cutoff C W) (hk : 0 < k) (hc : 1 ≤ c) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Shape) (Q T M : ℝ), 1/2 ≤ Q → 1 ≤ T → 0 ≤ M →
      ∀ I : Fin (2*k) → ℕ → Finset ℤ, s.Windows I →
        ∀ w, s.Restricted I w M c T →
          ‖(∑ p ∈ s.lists I, w p * switchSum C W Q p) -
              ∑ p ∈ s.lists I, w p * shiftedSum C W Q p‖ ≤
            M * B * s.scale Q T ^ ε * s.budget Q T k := by
  obtain ⟨K,hK,hs⟩ := hW.divisor_error
  obtain ⟨A,hA,h⟩ := at_scale (2*k) he
  have hc' := zero_lt_one.trans_le hc
  have ha := zero_lt_one.trans_le hA
  refine ⟨K * (2*c+4) * 16 * 32^(2*k) * A,by positivity,?_⟩
  intro s Q T M hq ht hm I hi w hw
  obtain ⟨Y,L,hy,hl,hb⟩ := h s Q T hq ht
  have hq' : 0 < Q := by linarith
  have ht' := zero_lt_one.trans_le ht
  refine (hw.comparison hi hk hm hc hq ht' hl hy hK
    (fun p hr ↦ hs _ (by omega) p hr Q hq')).trans ?_
  apply mul_le_mul_of_nonneg_right _ (s.budget_pos hq' ht' k).le
  exact (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ M * (K * (2*c+4) * 16 * 32^(2*k)))).trans_eq (by ring)

end Shape

end
end
end Axes
