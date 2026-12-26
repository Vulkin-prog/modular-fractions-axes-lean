module

public import ModularFractions.SampleKernel
public import ModularFractions.RealProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The loss from the differences of sample indices -/

namespace Axes
open Finset

@[expose] public section
noncomputable section

def sampleWeight (t : ℝ) := (max 1 |t|)⁻¹

theorem sampleWeight_pos (t : ℝ) : 0 < sampleWeight t :=
  inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))

theorem sampleWeight_le (t : ℝ) : sampleWeight t ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_left _ _)

theorem sampleWeight_mul (t : ℝ) : sampleWeight t * |t| ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (le_max_right 1 |t|) (sampleWeight_pos _).le).trans_eq ?_
  exact inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left _ _)).ne'

variable {Y B L : ℝ} {j k : ℕ}

theorem sample_diff (hl : 1 ≤ L) (hj : j ∈ sampleRange L) (hk : k ∈ sampleRange L) :
    |(j:ℝ) - k| ≤ L := by
  have hp := zero_le_one.trans hl
  have he := sample_le hp hj
  have he' := sample_le hp hk
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j],
    by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

theorem weight_row (h : Allowance Y 4 B) (hl : 1 ≤ L) (hu : L ≤ Y)
    (hj : j ∈ sampleRange L) :
    ∑ k ∈ sampleRange L, sampleWeight ((j:ℝ)-k) ≤ 4 * B^2 := by
  have hh : 2*B*(1+1*B) ≤ 4 * B^2 := by nlinarith [h.one]
  refine le_trans ?_ hh
  apply separated_strips (d := fun k : ℕ ↦ (j:ℝ) - k) h zero_le_one zero_le_one
  · intro k hk
    exact (sample_diff hl hj hk).trans (by linarith)
  · exact fun _ _ ↦ ⟨(sampleWeight_pos _).le, sampleWeight_le _, sampleWeight_mul _⟩
  · exact fun a _ b _ ↦ ⟨(b:ℤ)-a,by push_cast; ring⟩
  · intro k _
    apply le_trans _ h.one
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro a ha b hb
    exact Nat.cast_injective (R := ℝ)
      (sub_right_injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

theorem weighted_sample_bound (h : Allowance Y 4 B) (hl : 1 ≤ L) (hu : L ≤ Y)
    {C D : ℝ} (hc : 0 ≤ C) :
    ∑ j ∈ sampleRange L, ∑ k ∈ sampleRange L, (C * sampleWeight ((j:ℝ)-k) + D) ≤
      ((sampleRange L).card : ℝ)^2 * (C * (4*B^2) / L + D) := by
  let M := ((sampleRange L).card : ℝ)
  have he (j) (hj : j ∈ sampleRange L) :
      ∑ k ∈ sampleRange L, (C * sampleWeight ((j:ℝ)-k) + D) ≤ C * (4*B^2) + M * D := by
    rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (weight_row h hl hu hj) hc) le_rfl
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  change M * _ ≤ M^2 * _
  have hp := zero_lt_one.trans_le hl
  have hm : L ≤ M := sample_size L
  have hs : C * (4*B^2) ≤ M * (C * (4*B^2) / L) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm _ L]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add hs (le_refl (M*D))) (hp.le.trans hm)).trans_eq
    (by ring)

end
end
end Axes
