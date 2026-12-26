module

public import ModularFractions.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Counting products in one arithmetic progression -/

namespace Axes
open Finset

@[expose] public section
noncomputable section

variable {ι : Type*} {S : Finset ι} {Y P L B R : ℝ} {w d : ι → ℝ}

theorem separated_strips (h : Allowance Y P L) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hd : ∀ i ∈ S, |d i| ≤ 2*Y)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ B ∧ w i * |d i| ≤ R)
    (hs : ∀ i ∈ S, ∀ j ∈ S, ∃ k : ℤ, d i - d j = k)
    (hc : ∀ i ∈ S, ((S.filter (fun j ↦ d j = d i)).card : ℝ) ≤ L) :
    ∑ i ∈ S, w i ≤ 2 * L * (B + R*L) := by
  have side (U : Finset ι) (hu : U ⊆ S)
      (hq : ∀ i ∈ U, ∀ j ∈ U, ∃ k : ℤ, |d i| - |d j| = k)
      (signed : ∀ i ∈ U, ∀ j ∈ U, |d i| = |d j| → d i = d j) :
      ∑ i ∈ U, w i ≤ L * (B + R*L) := by
    refine strip_sum (d := fun i ↦ |d i|) h hb hr
      (fun i hi ↦ ⟨abs_nonneg _,hd i (hu hi)⟩) (fun i hi ↦ hw i (hu hi)) ?_
    intro a
    let T := U.filter (fun i ↦ ⌊|d i|⌋₊ = a)
    obtain he | ⟨i,hi⟩ := T.eq_empty_or_nonempty
    · change (T.card : ℝ) ≤ L
      rw [he,card_empty,Nat.cast_zero]
      exact h.pos.le
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hc i (hu hi'))
    intro j hj
    obtain ⟨hj',he'⟩ := mem_filter.mp hj
    have hh := eq_of_strip (abs_nonneg _) (abs_nonneg _) (he'.trans he.symm)
      (hq j hj' i hi')
    refine mem_filter.mpr ⟨hu hj',?_⟩
    exact signed j hj' i hi' hh
  rw [← sum_filter_add_sum_filter_not S (fun i ↦ 0 ≤ d i), two_mul, add_mul]
  apply add_le_add
  · apply side _ (filter_subset _ _)
    · intro i hi j hj
      obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
      obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
      rw [abs_of_nonneg hi2,abs_of_nonneg hj2]
      exact hs i hi1 j hj1
    · intro i hi j hj
      rw [abs_of_nonneg (mem_filter.mp hi).2,abs_of_nonneg (mem_filter.mp hj).2]
      exact id
  · apply side _ (filter_subset _ _)
    · intro i hi j hj
      obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
      obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
      rw [abs_of_neg (not_le.mp hi2), abs_of_neg (not_le.mp hj2), neg_sub_neg]
      exact hs j hj1 i hi1
    · intro i hi j hj
      rw [abs_of_neg (not_le.mp (mem_filter.mp hi).2),
        abs_of_neg (not_le.mp (mem_filter.mp hj).2)]
      exact fun he ↦ neg_injective he

/-- An integer product identifies a divisor from the family, and fixing
the distance with its sign determines the product. -/
theorem product_grid (h : Allowance Y P L) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hd : ∀ i ∈ S, |d i| ≤ 2*Y)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ B ∧ w i * |d i| ≤ R)
    (hs : ∀ i ∈ S, ∀ j ∈ S, ∃ k : ℤ, d i - d j = k)
    (x : ι → ℤ) (m : ι → ℕ) (hinj : Set.InjOn m ↑S)
    (hdiv : ∀ i ∈ S, (m i : ℤ) ∣ x i)
    (hx : ∀ i ∈ S, x i ≠ 0 ∧ |(x i : ℝ)| ≤ Y^P)
    (he : ∀ i ∈ S, ∀ j ∈ S, d i = d j → x i = x j) :
    ∑ i ∈ S, w i ≤ 2 * L * (B + R*L) := by
  refine separated_strips h hb hr hd hw hs ?_
  intro i hi
  obtain ⟨h0,hsize⟩ := hx i hi
  have ht := h.divisors (x i).natAbs (Int.natAbs_ne_zero.mpr h0)
    (by simpa only [Nat.cast_natAbs,Int.cast_abs] using hsize)
  refine le_trans (Nat.cast_le.mpr ?_) ht
  apply card_le_card_of_injOn m
  · intro j hj
    obtain ⟨hj',he'⟩ := mem_filter.mp hj
    refine Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr h0⟩
    have hz := hdiv j hj'
    rw [he j hj' i hi he'] at hz
    simpa using Int.natAbs_dvd_natAbs.mpr hz
  · exact hinj.mono (filter_subset _ _)

end
end
end Axes
