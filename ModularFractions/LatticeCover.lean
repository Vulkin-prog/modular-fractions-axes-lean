module

public import ModularFractions.LatticeCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided estimates by widening and shortening an integer interval -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

structure Ready (p l w : ℕ) : Prop where
  positive : 0 < l
  power : (p+1)^2 ≤ w
  length : 2*w ≤ band p l

def error (p w : ℕ) := ((w:ℝ)^(p+1))⁻¹

theorem error_nn (p w : ℕ) : 0 ≤ error p w := by unfold error; positivity

theorem Ready.band_positive (h : Ready p l w) : 0 < band p l :=
  band_pos _ h.positive

theorem Ready.padding (h : Ready p l w) : 0 < w :=
  lt_of_lt_of_le (by positivity) h.power

theorem Ready.cell_bounds (h : Ready p l w) (x : ℝ) (s : ℤ) :
    1 - band p l * error p w ≤ ∑ j ∈ cell (band p l) w x s, grain p l x j ∧
    ∑ j ∈ cell (band p l) w x s, grain p l x j ≤ 1 := by
  let T := period (band p l) w x s
  let S := cell (band p l) w x s
  have hh : S ⊆ T := contained h.length x s
  have he : ∑ j ∈ T, grain p l x j = 1 := all_grains p h.positive x _
  refine ⟨?_,(sum_le_sum_of_subset_of_nonneg hh (fun j _ _ ↦ grain_nonneg _ _ _ _)).trans_eq he⟩
  have ht : ∑ j ∈ T \ S, grain p l x j ≤ (band p l:ℝ) * error p w := by
    refine (sum_le_sum (g := fun _ ↦ error p w) ?_).trans ?_
    · intro j hj
      exact kernel_away h.positive h.power (outside_cell h.band_positive h.length hj)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card sdiff_subset).trans_eq (period_card _ _ _ _))) (error_nn _ _)
  rw [sum_sdiff_eq_sub hh,he] at ht
  change _ ≤ ∑ j ∈ S, grain p l x j
  linarith

def shifts (x y : ℝ) := Ioc ⌊-x⌋ ⌊y-x⌋

def count (x y : ℝ) := ((shifts x y).card:ℝ)

theorem mem_shifts : s ∈ shifts x y ↔ 0 < x+s ∧ x+s ≤ y := by
  rw [shifts,mem_Ioc,Int.floor_lt,Int.le_floor]
  constructor <;> intro h <;> constructor <;> linarith

theorem count_error (x : ℝ) (hy : 0 ≤ y) : |count x y - y| ≤ 1 := by
  have he : ⌊-x⌋ ≤ ⌊y-x⌋ := Int.floor_mono (by linarith)
  rw [count,shifts,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr he),
    Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (-x),Int.floor_le (y-x),
    Int.lt_floor_add_one (-x),Int.lt_floor_add_one (y-x)]

def padded (b : ℕ) (s : ℤ) (y : ℝ) := Ioc (-s) (⌊(b:ℝ)*y⌋ + s)

theorem mem_padded : z ∈ padded b s y ↔ -s < z ∧ (z:ℝ) ≤ b*y+s := by
  rw [padded,mem_Ioc,← Int.floor_add_intCast,Int.le_floor]

def cover (b w : ℕ) (x y : ℝ) := (shifts x y).biUnion (cell b w x)

theorem cover_upper (b w : ℕ) (x y : ℝ) : cover b w x y ⊆ padded b w y := by
  intro z hz
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp hz
  obtain ⟨hl,hu⟩ := mem_shifts.mp hs
  obtain ⟨ha,hb⟩ := mem_cell.mp h
  rw [mem_padded,Int.cast_natCast]
  constructor
  · have hh : -(w:ℝ) < z := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hl.le]
    exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) b)]

theorem cover_lower (hb : 0 < b) (hz : z ∈ padded b (-(w:ℤ)) y)
    (hh : nearDist (x-z/(b:ℝ)) < w/(b:ℝ)) : z ∈ cover b w x y := by
  obtain ⟨s,hs⟩ := close_cell hb hh
  obtain ⟨hl,hu⟩ := mem_padded.mp hz
  obtain ⟨ha,hb'⟩ := mem_cell.mp hs
  rw [neg_neg] at hl
  push_cast at hu
  have hl' : (w:ℝ) < z := by exact_mod_cast hl
  refine mem_biUnion.mpr ⟨s,mem_shifts.mpr ⟨?_,?_⟩,hs⟩
  · exact pos_of_mul_pos_right (show 0 < (b:ℝ)*(x+s) by linarith) (by positivity)
  exact le_of_mul_le_mul_left (by linarith : (b:ℝ)*(x+s) ≤ b*y) (by positivity)

end Bilinear

end
end
end Axes
