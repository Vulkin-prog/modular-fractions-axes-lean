module

public import PrimeVariance.Phase
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row variation on the integers

Testing all finite subsets of the differences gives exactly the
variation bound for a finitely supported sequence. The subsequence
argument does not require the support to be an interval.
-/

namespace Axes
open Finset PrimeVariance

@[expose] public section
noncomputable section

def Variation (b : ℤ → ℂ) (C : ℝ) : Prop :=
  ∀ (m : ℤ) (S : Finset ℤ), ‖b m‖ + ∑ j ∈ S, ‖b (j+1) - b j‖ ≤ C

def Diameter (b : ℤ → ℂ) (Z : ℝ) : Prop :=
  ∀ i j, b i ≠ 0 → b j ≠ 0 → (i : ℝ) - j ≤ Z

structure Row (H Z : ℝ) (b : ℤ → ℂ) : Prop where
  variation : Variation b 1
  diameter : Diameter b Z
  support : ∀ i, b i ≠ 0 → i ≠ 0 ∧ |(i : ℝ)| ≤ H

def stride (f : ℕ) (b : ℤ → ℂ) (i : ℤ) := b (f * i)

variable {b : ℤ → ℂ} {f : ℕ} {H Z C : ℝ}

theorem Variation.at_point (h : Variation b C) (i : ℤ) : ‖b i‖ ≤ C := by
  simpa using h i ∅

theorem Variation.edge_sum (h : Variation b C) (S : Finset ℤ) :
    ∑ j ∈ S, ‖b (j+1) - b j‖ ≤ C :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (h 0 S)

private def segment (f : ℕ) (i : ℤ) :=
  (range f).image fun t : ℕ ↦ (f : ℤ)*i + t

private theorem segment_mem {i x : ℤ} (h : x ∈ segment f i) :
    (f : ℤ) * i ≤ x ∧ x < (f : ℤ) * (i+1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have he : (j : ℤ) < f := by exact_mod_cast mem_range.mp hj
  rw [mul_add,mul_one]
  exact ⟨le_add_of_nonneg_right (by positivity), add_lt_add_right he _⟩

private theorem segment_disjoint (f : ℕ) (S : Finset ℤ) :
    Set.PairwiseDisjoint ↑S (segment f) := by
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨ha,hb⟩ := segment_mem hx
  obtain ⟨hc,hd⟩ := segment_mem hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt.mpr hc) (hb.trans_le (mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h)
      (by positivity)))
  · exact (not_lt.mpr ha) (hd.trans_le (mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h)
      (by positivity)))

theorem Variation.stride (h : Variation b C) (f : ℕ) :
    Variation (Axes.stride f b) C := by
  intro i S
  refine le_trans (add_le_add le_rfl ?_) (h (f*i) (S.biUnion (segment f)))
  rw [sum_biUnion (segment_disjoint _ _)]
  refine sum_le_sum fun j _ ↦ ?_
  have hi : Function.Injective (fun t : ℕ ↦ (f:ℤ)*j+t) :=
    fun _ _ he ↦ Int.ofNat_injective (add_left_cancel he)
  rw [segment, sum_image hi.injOn]
  let g (t : ℕ) := b ((f:ℤ)*j+t)
  have he : ∑ t ∈ range f, (g (t+1) - g t) = Axes.stride f b (j+1) - Axes.stride f b j := by
    rw [sum_range_sub]
    simp [g, Axes.stride, mul_add]
  rw [← he]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun t _ ↦ by simp [g,add_assoc]

theorem Diameter.stride (h : Diameter b Z) (hf : 0 < f) :
    Diameter (Axes.stride f b) (Z/f) := by
  intro i j hi hj
  have he := h (f*i) (f*j) hi hj
  push_cast at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

theorem Row.stride (h : Row H Z b) (hf : 0 < f) :
    Row (H/f) (max 1 (Z/f)) (Axes.stride f b) := by
  refine ⟨h.variation.stride _, fun i j hi hj ↦
    (h.diameter.stride hf i j hi hj).trans (le_max_right _ _), ?_⟩
  intro i hi
  obtain ⟨h0,hh⟩ := h.support (f*i) hi
  refine ⟨right_ne_zero_of_mul h0, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact (le_div_iff₀ (by positivity : 0 < (f:ℝ))).mpr ((mul_comm _ _).le.trans hh)

theorem row_zero (H Z : ℝ) : Row H Z (fun _ ↦ 0) := by
  refine ⟨fun _ _ ↦ by simp, fun _ _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim⟩

end
end
end Axes
