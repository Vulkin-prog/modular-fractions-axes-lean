module

public import ModularFractions.NonzeroOrthogonality
public import ModularFractions.Primitive
public import ModularFractions.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite additive characters in place of random signs in (signpair) -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {M d f x m n : ℕ}

def divisorPhase (M x d : ℕ) := phase (x * (d / (M:ℝ)))

theorem divisorPhase_norm (M x d : ℕ) : ‖divisorPhase M x d‖ = 1 := phase_norm _

theorem divisor_orthogonality (hd : d < M) (hf : f < M) :
    (∑ x ∈ range M, divisorPhase M x d * star (divisorPhase M x f)) =
      if d = f then (M:ℂ) else 0 := by
  have hm : 0 < M := by omega
  have he (x : ℕ) : divisorPhase M x d * star (divisorPhase M x f) =
      phase (x * (((d:ℤ)-f:ℤ) / (M:ℝ))) := by
    rw [divisorPhase, divisorPhase, Complex.star_def, ← phase_sub]
    congr 1
    push_cast
    ring
  simp only [he]
  rw [phase_sum (N := M) (x := ((d:ℤ)-f:ℤ) / (M:ℝ))
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩]
  simp only [phase_dvd hm]
  have hi : (M:ℤ) ∣ (d:ℤ)-f ↔ d=f := by
    constructor
    · intro h
      have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
      omega
    · rintro rfl
      simp
  simp only [hi]

def leftFactor (M x n : ℕ) := ∑ d ∈ n.divisors, mob d * divisorPhase M x d

def rightFactor (M x n : ℕ) := ∑ d ∈ n.divisors, star (divisorPhase M x d)

theorem leftFactor_bound (M x n : ℕ) : ‖leftFactor M x n‖ ≤ tau n := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, divisorPhase_norm, mul_one]
  simpa only [sum_const,nsmul_eq_mul,mul_one,tau] using
    sum_le_sum (s := n.divisors) fun d _ ↦ mob_bound d

theorem rightFactor_bound (M x n : ℕ) : ‖rightFactor M x n‖ ≤ tau n := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_star, divisorPhase_norm, sum_const,nsmul_eq_mul,mul_one,tau,le_refl]

theorem pair_character (hn : 0 < n) (hm : 0 < m) (hn' : n < M) (hm' : m < M) :
    (∑ x ∈ range M, leftFactor M x n * rightFactor M x m) =
      (M:ℂ) * (if n.Coprime m then 1 else 0) := by
  have ht (d : ℕ) (hd : d ∈ n.divisors) :
      ∑ x ∈ range M, divisorPhase M x d * rightFactor M x m =
        if d ∣ m then (M:ℂ) else 0 := by
    simp only [rightFactor, mul_sum]
    rw [sum_comm]
    have hi := sum_congr (s₁ := m.divisors) (s₂ := m.divisors) rfl fun f hf ↦
      divisor_orthogonality ((Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)).trans_lt hn')
        ((Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hf)).trans_lt hm')
    rw [hi]
    simp [Nat.mem_divisors, hm.ne']
  simp only [leftFactor, sum_mul, mul_assoc]
  rw [sum_comm]
  have he := mob_sum hn (m:ℤ)
  simp only [Int.natCast_dvd_natCast, Int.natAbs_natCast, Nat.coprime_comm (n := m)] at he
  rw [← he, sum_filter,mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [← mul_sum, ht d hd]
  split <;> ring

end
end
end Axes
