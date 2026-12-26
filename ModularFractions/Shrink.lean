module

public import ModularFractions.Budget
public import ModularFractions.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short-divisor norm inequality of Lemma 7.1 -/

namespace Axes
open Finset Real

@[expose] public section
noncomputable section

/-- The nonnegative j-th root of the j-th moment, used only for positive j. -/
def Shape.momentNorm (s : Shape) (M : Average) (a : ArrayRows) (r j : ℕ) :=
  Shape.root (s.moment M a r j) j

theorem Shape.momentNorm_nonneg (s : Shape) (M : Average) (a : ArrayRows) (r j : ℕ) :
    0 ≤ s.momentNorm M a r j := rpow_nonneg (s.moment_nonneg a r M j) _

theorem Shape.momentNorm_pow (s : Shape) (M : Average) (a : ArrayRows) (r : ℕ)
    {j : ℕ} (hj : 0 < j) : s.momentNorm M a r j ^ j = s.moment M a r j :=
  rpow_inv_natCast_pow (s.moment_nonneg a r M j) hj.ne'

/-- The fixed-scale version of (K). The same Q,T and averaging data occur
in every application to a divisor. No minimality of K is required. -/
def NormBound (M : Average) (Q T Y₀ K η : ℝ) (p₀ k : ℕ) : Prop :=
  ∀ (s : Shape) (a : ArrayRows), s.scale Q T ≤ Y₀ → s.Rows a → s.RoughRows p₀ a →
    s.momentNorm M a 1 (2*k) ≤ K * s.cost Q T η k

def shrinkWeight (η : ℝ) (r : ℕ) := (r:ℝ)^(-(1/2:ℝ) - η) * tau r

variable {s : Shape} {r j k p₀ : ℕ} {a : ArrayRows}
    {M : Average} {Q T Y₀ K η B : ℝ}

/-- The norm step also applies when only the shortened rows are rough. -/
theorem Short.transfer (h : Short s r) (ha : s.Rows a) (hj : 0 < j)
    (hb : 0 ≤ B)
    (hf : ∀ f ∈ r.divisors, (h.shape f).momentNorm M (restrictRows r f a) 1 j ≤ B) :
    s.momentNorm M a r j ≤ B * tau r := by
  apply (pow_le_pow_iff_left₀ (s.momentNorm_nonneg M a r _)
    (mul_nonneg hb (tau_nonneg r)) hj.ne').mp
  rw [s.momentNorm_pow M a r hj]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  refine (h.moment_step ha M i).trans ?_
  have hu (f) (hg : f ∈ r.divisors) :
      (h.shape f).moment M (restrictRows r f a) 1 (i+1) ≤ B^(i+1) := by
    rw [← Shape.momentNorm_pow _ _ _ _ hj]
    exact pow_le_pow_left₀ (Shape.momentNorm_nonneg _ _ _ _ _) (hf f hg) _
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hu) (pow_nonneg (tau_nonneg r) i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← show tau r = (r.divisors.card : ℝ) from rfl, mul_pow, pow_succ (tau r)]
  simp only [pow_succ]
  ring

theorem Short.shrink_of_rough (h : Short s r) (hk : 0 < k)
    (hq : 0 < Q) (ht : 0 < T) (hk₀ : 0 ≤ K) (he : 0 ≤ η)
    (hK : NormBound M Q T Y₀ K η p₀ k) (hy : s.scale Q T ≤ Y₀) (ha : s.Rows a)
    (hrough : ∀ f ∈ r.divisors, (h.shape f).RoughRows p₀ (restrictRows r f a)) :
    s.momentNorm M a r (2*k) ≤ K * s.cost Q T η k * shrinkWeight η r := by
  have hr := h.positive
  have hc := s.cost_pos hq ht η k
  rw [shrinkWeight, ← mul_assoc]
  refine h.transfer ha (by omega) (by positivity) ?_
  intro f hf
  have hp := Nat.pos_of_mem_divisors hf
  have hu := hK (h.shape f) (restrictRows r f a) ((h.scale_le hp _ _).trans hy)
    (h.new_rows ha hp) (hrough f hf)
  exact hu.trans ((mul_le_mul_of_nonneg_left (h.cost_le hp hk hq ht he) hk₀).trans_eq
    (mul_assoc _ _ _).symm)

/-- Lemma 7.1. The input bound is precisely the uniform norm estimate
at this same order. No coprimality assumption is made on r and q. -/
theorem shrink (hk : 0 < k) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) (hk₀ : 1 ≤ K) (he : 0 < η)
    (hK : NormBound M Q T Y₀ K η p₀ k) (hy : s.scale Q T ≤ Y₀) (ha : s.Rows a)
    (hrough : s.RoughRows p₀ a) (hr : 0 < r) (hr' : (r:ℝ) ≤ s.N/s.Z) :
    s.momentNorm M a r (2*k) ≤ K * (s.scale Q T * s.N)^η *
      (s.budget Q T k)^((↑(2*k:ℕ):ℝ)⁻¹) * shrinkWeight η r := by
  have h : Short s r := ⟨hr,hr'⟩
  rw [mul_assoc K]
  exact h.shrink_of_rough hk (by linarith) (by linarith) (zero_le_one.trans hk₀) he.le
    hK hy ha (fun _ _ ↦ h.new_rough hrough _)

end
end
end Axes
