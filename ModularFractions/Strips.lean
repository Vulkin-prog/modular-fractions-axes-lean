module

public import ModularFractions.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Harmonic summation of unit strips

The central strip uses the trivial estimate. Elsewhere a reciprocal
bound suffices. The cardinality hypothesis is separate from the
analytic envelope so that real and modular frequencies use one argument.
-/

namespace Axes
open Finset

@[expose] public section
noncomputable section

def envelope (B R : ℝ) (i : ℕ) := if i = 0 then B else R * (i : ℝ)⁻¹

variable {Y P L B R : ℝ} {ι : Type*} {S : Finset ι} {d w : ι → ℝ}

theorem envelope_bound (h : Allowance Y P L) (hr : 0 ≤ R) (B : ℝ) :
    ∑ i ∈ insert 0 (Icc 1 ⌊2*Y⌋₊), envelope B R i ≤ B + R*L := by
  rw [sum_insert (by simp), show envelope B R 0 = B by simp [envelope]]
  apply add_le_add le_rfl
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.harm hr)
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hi).1)

theorem weight_of_strip {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hb : u ≤ B)
    (he : u*x ≤ R) : u ≤ envelope B R ⌊x⌋₊ := by
  unfold envelope
  split_ifs with h
  · exact hb
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (Nat.floor_le hx) hu).trans he)

theorem strip_sum (h : Allowance Y P L) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 2*Y)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ B ∧ w i * d i ≤ R)
    (hc : ∀ j : ℕ, ((S.filter (fun i ↦ ⌊d i⌋₊ = j)).card : ℝ) ≤ L) :
    ∑ i ∈ S, w i ≤ L * (B + R*L) := by
  have hm : ∀ i ∈ S, ⌊d i⌋₊ ∈ insert 0 (Icc 1 ⌊2*Y⌋₊) := by
    intro i hi
    rcases Nat.eq_zero_or_pos ⌊d i⌋₊ with he | hp
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_Icc.mpr ⟨hp,Nat.floor_mono (hd i hi).2⟩))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_bound h hr B) h.pos.le)
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hn : 0 ≤ envelope B R j := by unfold envelope; split <;> positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc j) hn)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  obtain ⟨hu,hb',hr'⟩ := hw i hi'
  rw [← he]
  exact weight_of_strip (hd i hi').1 hu hb' hr'

/-- Values in a translate of the integers cannot repeat inside a unit
strip unless they are equal. -/
theorem eq_of_strip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ⌊x⌋₊ = ⌊y⌋₊) (he : ∃ k : ℤ, x-y = k) : x = y := by
  obtain ⟨k,hk⟩ := he
  have h1 := Nat.lt_floor_add_one x
  have h2 := Nat.floor_le hx
  rw [hs] at h1 h2
  have ha : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by
    linarith only [hk,h2,Nat.lt_floor_add_one y])
  have hb : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by
    linarith only [hk,h1,Nat.floor_le hy])
  rw [show k = 0 by omega, Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

end
end
end Axes
