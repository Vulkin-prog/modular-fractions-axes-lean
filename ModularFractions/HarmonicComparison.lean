module

public import ModularFractions.CompactWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two zero-frequency terms before and after the switch -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

open intervalIntegral Filter
open scoped Topology

variable {W : ℝ → ℝ} {C B K : ℝ} {P : ℕ}

def harmonicGrid (C : ℝ) (W : ℝ → ℝ) (B : ℝ) (P : ℕ) :=
  ∑ n ∈ segment C B with P.Coprime n, W (n/B) / n

def harmonicInverse (C : ℝ) (W : ℝ → ℝ) (B : ℝ) (P : ℕ) :=
  ∑ n ∈ segment C B with P.Coprime n, W (B/n) / n

theorem harmonic_grid_eq (h : Cutoff C W) (hb : 0 < B) (P : ℕ) :
    harmonicGrid C W B P = sampleUnit C B P (density W) := by
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' := ((mem_segment h.pos.le hb).mp (mem_filter.mp hn).1).1
  unfold density
  field_simp

theorem harmonic_inverse_eq (C : ℝ) (W : ℝ → ℝ) (B : ℝ) (P : ℕ) :
    harmonicInverse C W B P = harmonicGrid C (turned W) B P := by
  simp only [harmonicInverse,harmonicGrid,turned,inv_div]

def harmonicLoss (B : ℝ) := min 1 (1/B)

theorem loss_nonneg (hb : 0 < B) : 0 ≤ harmonicLoss B := by unfold harmonicLoss; positivity

theorem loss_le_one (B : ℝ) : harmonicLoss B ≤ 1 := min_le_left _ _
theorem loss_le_inv (B : ℝ) : harmonicLoss B ≤ 1/B := min_le_right _ _

def mainHarmonic (C : ℝ) (W : ℝ → ℝ) (P : ℕ) :=
  P.totient / (P:ℝ) * logIntegral C W

def GridControl (C : ℝ) (W : ℝ → ℝ) (K : ℝ) :=
  ∀ (P : ℕ), 0 < P → ∀ B : ℝ, 0 < B →
    |harmonicGrid C W B P - mainHarmonic C W P| ≤ P.divisors.card * (K * harmonicLoss B)

theorem Cutoff.control (h : Cutoff C W) : ∃ K : ℝ, 0 ≤ K ∧ GridControl C W K := by
  obtain ⟨K,M,hg⟩ := h.grid
  refine ⟨_, gridError_nonneg hg, ?_⟩
  intro P hp B hb
  rw [harmonic_grid_eq h hb]
  exact sampleUnit_error hg hb hp

/-- Both estimates (harm), including both small-scale regimes, with one constant. -/
theorem Cutoff.harmonic (h : Cutoff C W) : ∃ K : ℝ, 0 ≤ K ∧ GridControl C W K ∧
    ∀ (P : ℕ), 0 < P → ∀ B : ℝ, 0 < B →
      |harmonicInverse C W B P - mainHarmonic C W P| ≤ P.divisors.card * (K * harmonicLoss B) := by
  obtain ⟨A,ha,ha'⟩ := h.control
  obtain ⟨D,hd,hd'⟩ := h.reciprocal.control
  refine ⟨A+D,by positivity,?_,?_⟩
  · intro P hp B hb
    exact (ha' P hp B hb).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (loss_nonneg hb)) (by positivity))
  · intro P hp B hb
    rw [harmonic_inverse_eq,mainHarmonic,← h.integral_turned]
    exact (hd' P hp B hb).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (loss_nonneg hb)) (by positivity))

theorem Cutoff.switch_loss (h : Cutoff C W) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (P : ℕ), 0 < P → ∀ Q B : ℝ, 0 < Q → 0 < B →
      |harmonicGrid C W Q P - harmonicInverse C W B P| ≤
        P.divisors.card * K * (1/Q + harmonicLoss B) := by
  obtain ⟨K,hk,ha,hb⟩ := h.harmonic
  refine ⟨K,hk,?_⟩
  intro P hp Q B hq ht
  have he := (abs_sub_le (harmonicGrid C W Q P) (mainHarmonic C W P)
    (harmonicInverse C W B P))
  rw [abs_sub_comm (mainHarmonic C W P)] at he
  refine (he.trans (add_le_add (ha P hp Q hq) (hb P hp B ht))).trans ?_
  rw [← mul_add, ← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (loss_le_inv Q) le_rfl) hk) (by positivity)

end
end
end Axes
