module

public import ModularFractions.SampleWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real frequency estimate used for the count of lists -/

namespace Axes.Shape
open Finset

@[expose] public section
noncomputable section

def central (s : Shape) (t : ℝ) := min s.Z (s.H * sampleWeight t)

def profile (s : Shape) (B t : ℝ) := 8*B^2*s.N + 24*s.N*s.central t

theorem central_pos (s : Shape) (t : ℝ) : 0 < s.central t :=
  lt_min s.Zpos (mul_pos s.Hpos (sampleWeight_pos _))

theorem profile_nn (s : Shape) (B t : ℝ) : 0 ≤ s.profile B t := by
  have hn := s.Npos
  have hc := s.central_pos t
  unfold profile
  positivity

theorem time_small {s : Shape} {Y t : ℝ} (hs : s.N ≤ Y) (ht : |t| ≤ Y) :
    |s.theta (t/6)| ≤ Y^2 := by
  rw [theta, abs_div, abs_of_pos s.Hpos, abs_mul,abs_of_pos s.Npos, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 6)]
  refine (div_le_self (by have := s.Npos; positivity) s.Hone).trans ?_
  rw [sq]
  exact mul_le_mul ((div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 6)).trans ht)
    hs s.Npos.le (s.Npos.le.trans hs)

variable {s : Shape} {Y B t : ℝ} {I : ℕ → Finset ℤ}

private theorem central_estimate (hi : ∀ i ∈ dyad s.N, Window s.Z (I i))
    {n : ℕ} (hn : n ∈ dyad s.N) (he : nearestProd (s.theta (t/6)) n = 0) :
    ‖intervalSum (I n) (s.theta (t/6) / n)‖ ≤ 12 * s.central t := by
  have hg := sum_gap_product hi hn (s.theta (t/6))
  rw [deviation, he, Int.cast_zero,sub_zero] at hg
  have hu := (hi _ hn).sum_cap s.one (s.theta (t/6) / n)
  have ht : |s.theta (t/6)| = |t| * s.N / (6*s.H) := by
    rw [theta,abs_div,abs_of_pos s.Hpos,abs_mul,abs_of_pos s.Npos,
      abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    ring
  rw [ht, ← mul_div_assoc,div_le_iff₀ (by have := s.Hpos; positivity)] at hg
  have hz := s.Zpos
  rw [central,mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min (by linarith only [hu,hz]) ?_
  rw [sampleWeight, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀
    (zero_lt_one.trans_le (le_max_left 1 |t|)), mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine max_le (by rw [mul_one]; linarith [s.height]) ?_
  apply le_of_mul_le_mul_right _ s.Npos
  linarith only [hg]

/-- Row family bound. The intervals may vary with the denominator. -/
theorem sum_intervals (h : Allowance Y 4 B) (hs : s.N ≤ Y) (ht : |t| ≤ Y)
    (hi : ∀ i ∈ dyad s.N, Window s.Z (I i)) :
    ∑ n ∈ dyad s.N, ‖intervalSum (I n) (s.theta (t/6) / n)‖ ≤ s.profile B t := by
  have he := s.noncentral h hs (time_small hs ht) hi
  rw [← sum_filter_add_sum_filter_not (dyad s.N)
    (fun n ↦ nearestProd (s.theta (t/6)) n ≠ 0),profile]
  refine add_le_add he ?_
  refine (sum_le_sum (g := fun _ ↦ 12 * s.central t) fun i hi' ↦
    central_estimate hi (mem_filter.mp hi').1 (not_not.mp (mem_filter.mp hi').2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := s.central_pos t
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card
    (filter_subset _ _))).trans s.dyad_count) (by positivity)).trans_eq (by ring)

/-- Only one factor of the central profile needs decay in the sample
difference. All other central factors can be bounded by Z. -/
theorem profile_pow (s : Shape) (t : ℝ) (hb : 1 ≤ B) {k : ℕ} (hk : 0 < k) :
    s.profile B t ^ k ≤ (32*B^2)^k * (s.Z*s.N)^k * s.H / s.Z * sampleWeight t +
      (32*B^2)^k * s.N^k := by
  have hn := s.Npos
  have hz := s.Zpos
  have hh := s.Hpos
  have hc := s.central_pos t
  have hw := sampleWeight_pos t
  rcases le_total (s.central t) (B^2) with h | h
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (s.profile_nn B t)
    unfold profile
    linarith only [mul_le_mul_of_nonneg_left h hn.le]
  apply le_add_of_le_of_nonneg _ (by positivity)
  have h1 : s.profile B t ≤ (32*B^2) * (s.central t*s.N) := by
    have hu := le_mul_of_one_le_left hc.le (one_le_pow₀ (n := 2) hb)
    unfold profile
    linarith only [mul_le_mul_of_nonneg_right h hn.le, mul_le_mul_of_nonneg_right hu hn.le]
  refine (pow_le_pow_left₀ (s.profile_nn B t) h1 k).trans ?_
  rw [mul_pow,mul_pow (s.central t) s.N, mul_pow s.Z]
  have h2 : s.central t^k * s.Z ≤ s.Z^k * (s.H * sampleWeight t) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ,pow_succ]
    have h3 := mul_le_mul (pow_le_pow_left₀ hc.le (show s.central t ≤ s.Z from min_le_left _ _) j)
      (show s.central t ≤ s.H*sampleWeight t from min_le_right _ _) hc.le (pow_nonneg hz.le _)
    exact (mul_le_mul_of_nonneg_right h3 hz.le).trans_eq (by ring)
  rw [div_mul_eq_mul_div, le_div_iff₀ hz]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (32*B^2)^k*s.N^k by positivity)]

end
end
end Axes.Shape
