module

public import ModularFractions.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restriction to a single interval does not increase variation -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {b : ℤ → ℂ} {f : ℤ → ℤ} {C H : ℝ} {S : Finset ℤ}

private def edges (f : ℤ → ℤ) (i : ℤ) :=
  (range (f (i+1) - f i).toNat).image fun t : ℕ ↦ f i + t

private theorem between_edges {i x : ℤ} (h : x ∈ edges f i) :
    f i ≤ x ∧ x < f (i+1) := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  have hh := mem_range.mp ht
  omega

private theorem edges_disjoint (hf : Monotone f) (S : Finset ℤ) :
    Set.PairwiseDisjoint ↑S (edges f) := by
  intro i _ j _ hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨ha,hb⟩ := between_edges hx
  obtain ⟨hc,hd⟩ := between_edges hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt.mpr hc) (hb.trans_le (hf (Int.add_one_le_of_lt h)))
  · exact (not_lt.mpr ha) (hd.trans_le (hf (Int.add_one_le_of_lt h)))

theorem Variation.subsequence (h : Variation b C) (hf : Monotone f) :
    Variation (b ∘ f) C := by
  intro i S
  refine le_trans (add_le_add le_rfl ?_) (h (f i) (S.biUnion (edges f)))
  rw [sum_biUnion (edges_disjoint hf _)]
  refine sum_le_sum fun j _ ↦ ?_
  have hi : Function.Injective (fun t : ℕ ↦ f j+t) :=
    fun _ _ he ↦ Int.ofNat_injective (add_left_cancel he)
  rw [edges,sum_image hi.injOn]
  let g (t : ℕ) := b (f j+t)
  have he : ∑ t ∈ range (f (j+1) - f j).toNat, (g (t+1) - g t) =
      (b ∘ f) (j+1) - (b ∘ f) j := by
    have hu := hf (show j ≤ j+1 by omega)
    rw [sum_range_sub]
    simp only [g,Function.comp_apply,Nat.cast_zero,add_zero]
    rw [Int.toNat_of_nonneg (by omega),add_sub_cancel]
  rw [← he]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun t _ ↦ by simp [g,add_assoc])

def clip (S : Finset ℤ) (b : ℤ → ℂ) (i : ℤ) := if i ∈ S then b i else 0

def Consecutive (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x, i ≤ x → x ≤ j → x ∈ S

theorem Variation.clip (h : Variation b C) (hs : ∀ i, b i ≠ 0 → |(i:ℝ)| ≤ H)
    (hS : Consecutive S) : Variation (Axes.clip S b) C := by
  rcases S.eq_empty_or_nonempty with h₀|h₀
  · have hc := (norm_nonneg _).trans (h.at_point 0)
    subst S
    intro i I
    simpa [Axes.clip] using hc
  let l := S.min' h₀
  let u := S.max' h₀
  let a := min l (-⌈H⌉-1)
  let d := max u (⌈H⌉+1)
  have ha : b a = 0 := by
    by_contra he
    have ht : a ≤ -⌈H⌉-1 := min_le_right _ _
    have ht' : (a:ℝ) ≤ -(⌈H⌉:ℝ)-1 := by exact_mod_cast ht
    linarith [(abs_le.mp (hs a he)).1,Int.le_ceil H]
  have hd : b d = 0 := by
    by_contra he
    have ht : ⌈H⌉+1 ≤ d := le_max_right _ _
    have ht' : (⌈H⌉:ℝ)+1 ≤ d := by exact_mod_cast ht
    linarith [(abs_le.mp (hs d he)).2,Int.le_ceil H]
  let g (x : ℤ) := if x < l then a else if u < x then d else x
  have hlu : l ≤ u := S.min'_le _ (S.max'_mem h₀)
  have hal : a ≤ l := min_le_left _ _
  have hud : u ≤ d := le_max_left _ _
  have hg : Monotone g := by
    intro x y he
    unfold g
    split_ifs <;> omega
  have he : Axes.clip S b = b ∘ g := by
    funext x
    have hm : x ∈ S ↔ l ≤ x ∧ x ≤ u :=
      ⟨fun hx ↦ ⟨S.min'_le x hx,S.le_max' x hx⟩,fun hx ↦
        hS l (S.min'_mem h₀) u (S.max'_mem h₀) x hx.1 hx.2⟩
    simp only [Axes.clip,hm,Function.comp_apply,g]
    split_ifs <;> first | rfl | exact ha.symm | exact hd.symm | omega
  rw [he]
  exact h.subsequence hg

end
end
end Axes
