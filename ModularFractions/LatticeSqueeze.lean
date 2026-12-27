module

public import ModularFractions.LatticeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite upper and lower approximation to the progression count -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

def approxCount (p l : ℕ) (s : ℤ) (x y : ℝ) :=
  ∑ j ∈ padded (band p l) s y, grain p l x j

theorem Ready.count_upper (h : Ready p l w) (x y : ℝ) :
    count x y ≤ approxCount p l w x y + count x y * band p l * error p w := by
  have hh : count x y * (1 - band p l * error p w) ≤ approxCount p l w x y := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (cover_upper _ _ x _)
      (fun j _ _ ↦ grain_nonneg _ _ _ _))
    rw [cover,sum_biUnion (cells_disjoint h.length _ _),count,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun s _ ↦ (h.cell_bounds x s).1
  linarith

theorem Ready.count_lower (h : Ready p l w) (x y : ℝ) :
    approxCount p l (-(w:ℤ)) x y ≤ count x y +
      (padded (band p l) (-(w:ℤ)) y).card * error p w := by
  let I := padded (band p l) (-(w:ℤ)) y
  let U := cover (band p l) w x y
  have hh : ∑ j ∈ U, grain p l x j ≤ count x y := by
    unfold U cover
    rw [sum_biUnion (cells_disjoint h.length _ _)]
    refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) (fun s _ ↦ (h.cell_bounds x s).2)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_one,count]
  have hi : ∑ j ∈ I \ U, grain p l x j ≤ I.card * error p w := by
    refine (sum_le_sum (g := fun _ ↦ error p w) ?_).trans ?_
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_sdiff.mp hj
      exact kernel_away h.positive h.power
        (le_of_not_gt (fun he ↦ hu (cover_lower h.band_positive hl he)))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (error_nn _ _)
  have he : I ⊆ U ∪ (I \ U) := by
    intro j hj
    by_cases h : j ∈ U
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  refine (sum_le_sum_of_subset_of_nonneg he (fun j _ _ ↦ grain_nonneg _ _ _ _)).trans ?_
  rw [sum_union disjoint_sdiff_self_right]
  exact add_le_add hh hi

theorem size_padding (b : ℕ) (hy : 0 ≤ y) (hs : |s| ≤ (w:ℤ)) :
    |((padded b s y).card:ℝ) - b*y| ≤ 2*w+1 := by
  rw [padded,Int.card_Ioc,← Int.cast_natCast,abs_le]
  have hw : |(s:ℝ)| ≤ w := by exact_mod_cast hs
  rw [abs_le] at hw
  have hz : (0:ℝ) ≤ b*y := by positivity
  rcases le_total (0:ℤ) (⌊(b:ℝ)*y⌋ + s - -s) with h|h
  · rw [Int.toNat_of_nonneg h]
    push_cast
    constructor <;> linarith [Int.floor_le ((b:ℝ)*y),Int.lt_floor_add_one ((b:ℝ)*y)]
  rw [Int.toNat_of_nonpos h]
  have he : (⌊(b:ℝ)*y⌋:ℝ) + s - -s ≤ 0 := by exact_mod_cast h
  push_cast
  constructor <;> linarith [Int.lt_floor_add_one ((b:ℝ)*y)]

end Bilinear

end
end
end Axes
