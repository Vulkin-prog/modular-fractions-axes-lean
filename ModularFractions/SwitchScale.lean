module

public import ModularFractions.SwitchBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One polynomial scale for all denominator lists -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {Q Y L T c : ℝ}
  {I : Fin k → ℕ → Finset ℤ}

structure LargeScale (s : Shape) (k : ℕ) (Q T Y : ℝ) : Prop where
  size : s.N ≤ Y
  time : T ≤ Y
  shift : s.switchScale k Q ≤ Y
  product : (2*s.N)^k ≤ Y

theorem LargeScale.of_domain (s : Shape) (k : ℕ) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) :
    s.LargeScale k Q T (s.scale Q T ^ (2*k+2)) := by
  let X := s.scale Q T
  have hp : 0 < Q := by linarith
  have hn := s.Npos
  have hh := s.Hpos
  have hx : 2 ≤ X := s.scale_two hp (by linarith)
  have hx1 : 1 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have hn' : s.N ≤ X := by unfold X scale; linarith
  have hh' : s.H ≤ X := by unfold X scale; linarith
  have ht' : T ≤ X := by unfold X scale; linarith
  have hl : X ≤ X^(2*k+2) := le_self_pow₀ hx1 (by omega)
  refine ⟨hn'.trans hl,ht'.trans hl,?_,?_⟩
  · rw [switchScale, div_eq_mul_inv]
    have hq' : Q⁻¹ ≤ X := (inv_le_comm₀ hp hx').mpr (by
      simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hx).trans hq)
    refine (mul_le_mul (mul_le_mul hh' (pow_le_pow_left₀ hn.le hn' (k-1))
      (by positivity) hx'.le) hq' (by positivity) (by positivity)).trans ?_
    rw [mul_comm X (X^_),← pow_succ,← pow_succ]
    exact pow_le_pow_right₀ hx1 (by omega)
  · refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hx hn' hn.le hx'.le) k).trans ?_
    rw [← sq,← pow_mul]
    exact pow_le_pow_right₀ hx1 (by omega)

theorem at_scale (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Shape) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → ∃ Y L : ℝ,
      s.LargeScale k Q T Y ∧ Allowance Y 4 L ∧ L^(2*k+4) ≤ C * s.scale Q T ^ ε := by
  have he' : (0:ℝ) < ((2*k+2:ℕ):ℝ) := by positivity
  obtain ⟨C,hc,h⟩ := Allowance.absorb (by norm_num : (2:ℝ) ≤ 4)
    (show (0:ℝ) < ((2*k+4:ℕ):ℝ) by positivity) (div_pos he he')
  refine ⟨C,hc,fun s Q T hq ht ↦ ?_⟩
  have hx := s.scale_two (show 0 < Q by linarith) (show 0 < T by linarith)
  obtain ⟨L,hl,hb⟩ := h (s.scale Q T^(2*k+2))
    (hx.trans (le_self_pow₀ (by linarith) (by omega)))
  refine ⟨_,L,LargeScale.of_domain s k hq ht,hl,?_⟩
  rw [rpow_natCast,← Real.rpow_natCast_mul (by linarith : 0 ≤ s.scale Q T), mul_div_cancel₀ _ he'.ne'] at hb
  exact hb

end Shape

end
end
end Axes
