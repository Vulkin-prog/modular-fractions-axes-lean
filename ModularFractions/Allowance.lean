module

public import PrimeVariance.Divisors
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform losses for the estimates of §5

An allowance simultaneously bounds the logarithm and the divisor
counts for all integers of a prescribed polynomial size. Any fixed
power of the allowance can be absorbed in an arbitrarily small
positive power of the scale, with a uniform constant.
-/

namespace Axes
open Finset Real

@[expose] public section
noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem one_le_tau {n : ℕ} (h : 0 < n) : 1 ≤ tau n :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne'⟩)

structure Allowance (Y P L : ℝ) : Prop where
  scale : 2 ≤ Y
  degree : 2 ≤ P
  logarithm : 1 + log (2*Y) ≤ L
  divisors : ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ Y^P → tau n ≤ L

namespace Allowance

variable {Y P L : ℝ}

theorem one (h : Allowance Y P L) : 1 ≤ L :=
  (le_add_of_nonneg_right (log_nonneg (show 1 ≤ 2*Y by linarith [h.scale]))).trans h.logarithm

theorem pos (h : Allowance Y P L) : 0 < L := zero_lt_one.trans_le h.one

theorem size (h : Allowance Y P L) : 2*Y ≤ Y^P := by
  have h1 := h.scale
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) h.degree)
  rw [rpow_two]
  nlinarith

theorem small (h : Allowance Y P L) {n : ℕ} (hn : (n : ℝ) ≤ 2*Y) : tau n ≤ L := by
  by_cases h0 : n = 0
  · simpa [tau,h0] using h.pos.le
  exact h.divisors n h0 (hn.trans h.size)

theorem harm (h : Allowance Y P L) :
    ∑ i ∈ Icc 1 ⌊2*Y⌋₊, (i : ℝ)⁻¹ ≤ L := by
  have he := (harmonic_floor_le_one_add_log (2*Y) (by linarith [h.scale])).trans h.logarithm
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using he

theorem exists_basic (hp : 2 ≤ P) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y → Allowance Y P (C * Y^δ) := by
  have hp0 : 0 < P := by linarith
  obtain ⟨B,hb,ht⟩ := PrimeVariance.divisor_bound (div_pos hd hp0)
  have hb0 := zero_lt_one.trans_le hb
  refine ⟨B + 2^δ / δ, le_add_of_le_of_nonneg hb (by positivity), fun Y hy ↦ ?_⟩
  have hy1 : 1 ≤ Y := by linarith
  have hy0 := zero_lt_one.trans_le hy1
  refine ⟨hy,hp,?_,?_⟩
  · rw [add_mul]
    refine add_le_add (one_le_mul_of_one_le_of_one_le hb (one_le_rpow hy1 hd.le)) ?_
    refine (log_le_rpow_div (by positivity : 0 ≤ 2*Y) hd).trans_eq ?_
    rw [mul_rpow (by norm_num) hy0.le, div_mul_eq_mul_div]
  · intro n hn he
    rw [add_mul]
    refine (ht n hn).trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left ?_ hb0.le) (by positivity))
    refine (rpow_le_rpow (Nat.cast_nonneg _) he (div_pos hd hp0).le).trans_eq ?_
    rw [← rpow_mul hy0.le, mul_div_cancel₀ _ hp0.ne']

/-- The order of quantifiers in the notation `≲`, allowing arbitrary fixed powers. -/
theorem absorb (hp : 2 ≤ P) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 2 ≤ Y → ∃ L : ℝ, Allowance Y P L ∧ L^a ≤ C * Y^ε := by
  obtain ⟨B,hb,ht⟩ := exists_basic hp (div_pos he ha)
  refine ⟨B^a, one_le_rpow hb ha.le, fun Y hy ↦ ⟨_, ht Y hy, le_of_eq ?_⟩⟩
  have hy0 : 0 ≤ Y := by linarith
  rw [mul_rpow (zero_le_one.trans hb) (rpow_nonneg hy0 _), ← rpow_mul hy0,
    div_mul_cancel₀ _ ha.ne']

end Allowance

end
end
end Axes
