module

public import ModularFractions.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite positive majorant for proximity to zero

On |y| ≤ 1/L all the terms of a short exponential sum have real part
at least one half. Its squared modulus is a nonnegative majorant
after normalization. The frequencies of the square are differences
of sample indices, without any condition on y away from zero.
-/

namespace Axes
open Finset PrimeVariance
open scoped ComplexConjugate

@[expose] public section
noncomputable section

def sampleRange (L : ℝ) := range (⌊L⌋₊+1)

def sample (L y : ℝ) := ∑ j ∈ sampleRange L, phase (j/6*y)

theorem sample_le {L : ℝ} (h : 0 ≤ L) {j : ℕ} (hj : j ∈ sampleRange L) :
    (j : ℝ) ≤ L :=
  (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans (Nat.floor_le h)

theorem sample_size (L : ℝ) : L ≤ ((sampleRange L).card : ℝ) := by
  rw [sampleRange,card_range,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one L).le

theorem phase_half_abs {x : ℝ} (h : 6*|x| ≤ 1) : 1/2 ≤ (phase x).re := by
  have he := phase_re_half (abs_nonneg x) h
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx] at he
  · rwa [abs_of_nonpos hx, phase_neg, Complex.conj_re] at he

theorem sample_lower {L y : ℝ} (hl : 1 ≤ L) (hy : |y| ≤ 1/L) :
    ((sampleRange L).card : ℝ)^2 ≤ 4 * ‖sample L y‖^2 := by
  have hp := zero_lt_one.trans_le hl
  have he : ((sampleRange L).card : ℝ) * (1/2) ≤ (sample L y).re := by
    rw [sample, Complex.re_sum,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun j hj ↦ phase_half_abs ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)/6)]
    have hb := mul_le_mul (sample_le hp.le hj) hy (abs_nonneg _) hp.le
    rw [mul_one_div_cancel hp.ne'] at hb
    linarith only [hb]
  have hb : ((sampleRange L).card : ℝ) ≤ 2 * ‖sample L y‖ := by
    linarith only [he,Complex.re_le_norm (sample L y)]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq ?_
  ring

theorem sample_square (L y : ℝ) :
    ((‖sample L y‖^2 : ℝ) : ℂ) =
      ∑ j ∈ sampleRange L, ∑ k ∈ sampleRange L, phase (((j:ℝ)-k)/6*y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj',sample,map_sum,sum_mul_sum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [← phase_sub]
  congr 1
  ring

variable {ι : Type*}

theorem sample_energy (S : Finset ι) (y : ι → ℝ) (L : ℝ) :
    ∑ i ∈ S, ‖sample L (y i)‖^2 ≤
      ∑ j ∈ sampleRange L, ∑ k ∈ sampleRange L, ‖∑ i ∈ S, phase (((j:ℝ)-k)/6*y i)‖ := by
  have he : ((∑ i ∈ S, ‖sample L (y i)‖^2 : ℝ) : ℂ) =
      ∑ j ∈ sampleRange L, ∑ k ∈ sampleRange L, ∑ i ∈ S, phase (((j:ℝ)-k)/6*y i) := by
    simp only [Complex.ofReal_sum, sample_square]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have h0 : 0 ≤ ∑ i ∈ S, ‖sample L (y i)‖^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Complex.norm_of_nonneg h0,he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)

/-- Finite majorant valid with repetitions in the list of real numbers. -/
theorem count_sample (S : Finset ι) (y : ι → ℝ) {L : ℝ} (hl : 1 ≤ L) :
    ((S.filter (fun i ↦ |y i| ≤ 1/L)).card : ℝ) * ((sampleRange L).card : ℝ)^2 ≤
      4 * ∑ j ∈ sampleRange L, ∑ k ∈ sampleRange L, ‖∑ i ∈ S, phase (((j:ℝ)-k)/6*y i)‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_energy S y L) (by norm_num))
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i ↦ |y i| ≤ 1/L) S)
    (fun _ _ _ ↦ by positivity))
  exact sum_le_sum fun _ hi ↦ sample_lower hl (mem_filter.mp hi).2

end
end
end Axes
