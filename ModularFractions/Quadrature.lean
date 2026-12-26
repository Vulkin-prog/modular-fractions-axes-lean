module

public import ModularFractions.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform positive-mesh quadrature on a fixed compact interval -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory intervalIntegral

variable {f : ℝ → ℝ} {M C K B : ℝ}

def segment (C B : ℝ) : Finset ℕ := Icc 1 ⌊C*B⌋₊

def gridSample (C B : ℝ) (f : ℝ → ℝ) := ∑ m ∈ segment C B, f (m/B) / B

structure GridTest (C K M : ℝ) (f : ℝ → ℝ) : Prop where
  length : 0 < C
  slope : 0 ≤ K
  height : 0 ≤ M
  cont : Continuous f
  bound : ∀ x ∈ Set.Icc 0 C, |f x| ≤ M
  lip : ∀ x ∈ Set.Icc 0 C, ∀ y ∈ Set.Icc 0 C, |f x - f y| ≤ K * |x-y|

theorem mem_segment (hc : 0 ≤ C) (hb : 0 < B) {m : ℕ} :
    m ∈ segment C B ↔ 0 < m ∧ (m:ℝ) ≤ C*B := by
  rw [segment, mem_Icc, Nat.le_floor_iff (by positivity)]
  rfl

theorem segment_card (C B : ℝ) : (segment C B).card = ⌊C*B⌋₊ := by
  simp [segment,Nat.card_Icc]

theorem sum_segment {G : Type*} [AddCommMonoid G] (C B : ℝ) (g : ℕ → G) :
    ∑ n ∈ segment C B, g n = ∑ n ∈ range ⌊C*B⌋₊, g (n+1) := by
  refine sum_bij' (fun n _ ↦ n-1) (fun n _ ↦ n+1) ?_ ?_ ?_ ?_ ?_
  all_goals
    intro n hn
    simp only [segment,mem_Icc,mem_range] at *
  all_goals first | omega | congr 1; omega

namespace GridTest

theorem slice (hf : GridTest C K M f) (hb : 0 < B) (i : ℕ) (hi : i < ⌊C*B⌋₊) :
    |f ((i+1:ℕ)/B) / B - ∫ x in i/B..(i+1:ℕ)/B, f x| ≤ K/B^2 := by
  let a := (i:ℝ)/B
  let b := ((i+1:ℕ):ℝ)/B
  have he : b-a = 1/B := by unfold a b; push_cast; ring
  have ha : 0 ≤ a := by unfold a; positivity
  have hab : a ≤ b := sub_nonneg.mp ((show 0 ≤ 1/B by positivity).trans_eq he.symm)
  have hc := hf.length
  have hu : b ≤ C := (div_le_iff₀ hb).mpr ((Nat.cast_le.mpr hi).trans
    (Nat.floor_le (by positivity)))
  have ht (x : ℝ) (hx : x ∈ Set.uIoc a b) : ‖f b - f x‖ ≤ K * (1/B) := by
    rw [Set.uIoc_of_le hab] at hx
    rw [Real.norm_eq_abs]
    refine (hf.lip b ⟨ha.trans hab,hu⟩ x ⟨ha.trans hx.1.le, hx.2.trans hu⟩).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_left hx.1.le b).trans_eq he) hf.slope
  have h := norm_integral_le_of_norm_le_const (f := fun x ↦ f b - f x) ht
  rw [integral_sub intervalIntegrable_const (hf.cont.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul,he,abs_of_pos (by positivity : 0 < 1/B), Real.norm_eq_abs,
    one_div, inv_mul_eq_div] at h
  exact h.trans_eq (by ring)
end GridTest

theorem GridTest.last (hf : GridTest C K M f) (hb : 0 < B) :
    |∫ x in ⌊C*B⌋₊/B..C, f x| ≤ M/B := by
  have hc := hf.length
  have hh : (⌊C*B⌋₊:ℝ)/B ≤ C := (div_le_iff₀ hb).mpr (Nat.floor_le (by positivity))
  have hl (x : ℝ) (hx : x ∈ Set.uIoc (⌊C*B⌋₊/B) C) : ‖f x‖ ≤ M := by
    rw [Set.uIoc_of_le hh] at hx
    rw [Real.norm_eq_abs]
    exact hf.bound _ ⟨le_trans (by positivity) hx.1.le, hx.2⟩
  have h := norm_integral_le_of_norm_le_const hl
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh)] at h
  refine h.trans ?_
  nth_rw 1 [← mul_one_div M B]
  refine mul_le_mul_of_nonneg_left ?_ hf.height
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hb]
  linarith [Nat.lt_floor_add_one (C*B)]

theorem GridTest.error (hf : GridTest C K M f) (hb : 0 < B) :
    |gridSample C B f - ∫ x in 0..C, f x| ≤ (C*K+M)/B := by
  let a (i : ℕ) := (i:ℝ)/B
  let N := ⌊C*B⌋₊
  let v (i : ℕ) := ∫ x in a i..a (i+1), f x
  have hc := hf.length
  have he : ∑ i ∈ range N, v i = ∫ x in (0:ℝ)..a N, f x := by
    unfold v
    rw [sum_integral_adjacent_intervals (fun _ _ ↦ hf.cont.intervalIntegrable _ _)]
    simp [a]
  have hi : |gridSample C B f - ∫ x in (0:ℝ)..a N, f x| ≤ C*K/B := by
    rw [gridSample, sum_segment, ← he, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun i h ↦ hf.slice hb i (mem_range.mp h))).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    have hk := hf.slope
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ C*B))
      (show 0 ≤ K/B^2 by positivity)).trans_eq (by field_simp)
  rw [← integral_add_adjacent_intervals (hf.cont.intervalIntegrable 0 (a N))
    (hf.cont.intervalIntegrable (a N) C), ← sub_sub, add_div]
  exact (abs_sub _ _).trans (add_le_add hi (hf.last hb))

theorem GridTest.uniform (hf : GridTest C K M f) (hb : 0 < B) :
    |gridSample C B f| ≤ C*M := by
  have hc := hf.length
  have hm := hf.height
  have he (m : ℕ) (h : m ∈ segment C B) : |f (m/B) / B| ≤ M / B := by
    have hu := (mem_segment hc.le hb).mp h
    rw [abs_div,abs_of_pos hb]
    exact div_le_div_of_nonneg_right (hf.bound _ ⟨by positivity, (div_le_iff₀ hb).mpr hu.2⟩) hb.le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,segment_card,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ C*B))
    (show 0 ≤ M/B by positivity)).trans_eq (by field_simp)

def gridError (C K M : ℝ) := C*K + M + 2*C*M

theorem GridTest.full (hf : GridTest C K M f) (hb : 0 < B) :
    |gridSample C B f - ∫ x in 0..C, f x| ≤ gridError C K M * min 1 (1/B) := by
  have hc := hf.length
  have hm := hf.height
  have hk := hf.slope
  by_cases h : 1/B ≤ 1
  · rw [min_eq_right h, mul_one_div]
    exact (hf.error hb).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hb.le)
  · have hh := norm_integral_le_of_norm_le_const (a := 0) (b := C) (C := M) (f := f)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_le hc.le] at hx
        exact hf.bound _ ⟨hx.1.le,hx.2⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hc] at hh
    rw [min_eq_left (le_of_not_ge h),mul_one]
    refine (abs_sub _ _).trans ((add_le_add (hf.uniform hb) hh).trans ?_)
    unfold gridError
    nlinarith

end
end
end Axes
