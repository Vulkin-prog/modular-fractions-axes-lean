module

public import ModularFractions.LatticeTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cells containing the mass of a translated kernel -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

def cell (b w : ℕ) (x : ℝ) (s : ℤ) :=
  Ioc (⌊(b:ℝ)*(x+s)⌋ - w) (⌊(b:ℝ)*(x+s)⌋ + w)

def period (b w : ℕ) (x : ℝ) (s : ℤ) :=
  Ioc (⌊(b:ℝ)*(x+s)⌋ - w) (⌊(b:ℝ)*(x+s)⌋ - w + b)

theorem mem_cell :
    z ∈ cell b w x s ↔ (b:ℝ)*(x+s)-w < z ∧ (z:ℝ) ≤ b*(x+s)+w := by
  rw [cell,mem_Ioc,← Int.floor_sub_natCast,← Int.floor_add_natCast,Int.floor_lt,Int.le_floor]

theorem mem_period :
    z ∈ period b w x s ↔ (b:ℝ)*(x+s)-w < z ∧ (z:ℝ) ≤ b*(x+s)-w+b := by
  rw [period,mem_Ioc,← Int.floor_sub_natCast,← Int.floor_add_natCast,Int.floor_lt,Int.le_floor]

theorem contained (hw : 2*w ≤ b) (x : ℝ) (s : ℤ) :
    cell b w x s ⊆ period b w x s := by
  intro z hz
  rw [period,mem_Ioc]
  rw [cell,mem_Ioc] at hz
  omega

theorem period_card (b w : ℕ) (x : ℝ) (s : ℤ) : (period b w x s).card = b := by
  rw [period,Int.card_Ioc]; omega

theorem cell_order (hw : 2*w ≤ b) (hs : s < t) (hz : z ∈ cell b w x s) :
    z ∉ cell b w x t := by
  intro h
  have hh : (s:ℝ)+1 ≤ t := by exact_mod_cast Int.add_one_le_of_lt hs
  have hb : (2:ℝ)*w ≤ b := by exact_mod_cast hw
  linarith only [(mem_cell.mp hz).2,(mem_cell.mp h).1,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) b),hb]

theorem cells_disjoint (hw : 2*w ≤ b) (x : ℝ) (I : Finset ℤ) :
    Set.PairwiseDisjoint ↑I (cell b w x) := by
  intro i _ j _ hne
  refine disjoint_left.mpr fun z hi hj ↦ ?_
  rcases hne.lt_or_gt with h|h
  · exact cell_order hw h hi hj
  exact cell_order hw h hj hi

theorem close_cell (hb : 0 < b) (h : nearDist (x-z/(b:ℝ)) < w/(b:ℝ)) :
    ∃ s : ℤ, z ∈ cell b w x s := by
  let r := round (x-z/(b:ℝ))
  have hb' : (0:ℝ) < b := by positivity
  have hh : |(b:ℝ)*(x+ ↑(-r:ℤ))-z| < w := by
    have hu := (lt_div_iff₀' hb').mp h
    change (b:ℝ) * |x-z/(b:ℝ)-r| < w at hu
    rw [show (b:ℝ) * |x-z/(b:ℝ)-r| = |(b:ℝ)*(x-z/(b:ℝ)-r)|
      by rw [abs_mul,abs_of_pos hb']] at hu
    rw [Int.cast_neg,show (b:ℝ)*(x+ -(r:ℝ))-z = b*(x-z/(b:ℝ)-r) by field_simp; ring]
    exact hu
  rw [abs_lt] at hh
  exact ⟨-r,mem_cell.mpr ⟨by linarith, by linarith⟩⟩

theorem outside_cell (hb : 0 < b) (hw : 2*w ≤ b)
    (hz : z ∈ period b w x s \ cell b w x s) :
    (w:ℝ)/b ≤ nearDist (x-z/(b:ℝ)) := by
  by_contra! h
  obtain ⟨t,ht⟩ := close_cell hb h
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  rcases lt_trichotomy s t with h|rfl|h
  · have hh : (s:ℝ)+1 ≤ t := by exact_mod_cast Int.add_one_le_of_lt h
    linarith only [(mem_period.mp hm).2,(mem_cell.mp ht).1,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) b)]
  · exact hn ht
  have hh : (t:ℝ)+1 ≤ s := by exact_mod_cast Int.add_one_le_of_lt h
  have h₁ : (2:ℝ)*w ≤ b := by exact_mod_cast hw
  linarith only [(mem_period.mp hm).1,(mem_cell.mp ht).2,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) b),h₁]

end Bilinear

end
end
end Axes
