module

public import ModularFractions.SideRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A grid point cuts out an initial interval of denominators -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def initial (b : ℕ) (s : ℤ) (u : ℝ) (J : Finset ℕ) (t : ℤ) :=
  J.filter fun (n : ℕ) ↦ t ∈ padded b s (u/n)

theorem padded_mono (b : ℕ) (s : ℤ) (h : x ≤ y) :
    padded b s x ⊆ padded b s y := by
  intro t ht
  rw [mem_padded] at ht ⊢
  exact ⟨ht.1,ht.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _)⟩

theorem initial_segment (hJ : Segment Y J) (hu : 0 ≤ u) (b : ℕ) (s t : ℤ) :
    Segment Y (initial b s u J t) := by
  refine ⟨(filter_subset _ _).trans hJ.sub,?_⟩
  intro i hi j hj k hik hkj
  obtain ⟨hi',_⟩ := mem_filter.mp hi
  obtain ⟨hj',ht⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hJ.between i hi' j hj' k hik hkj,padded_mono _ _ ?_ ht⟩
  have hki := (mem_Ioc.mp (hJ.sub hi')).1.trans_le hik
  exact div_le_div_of_nonneg_left hu (by positivity) (by exact_mod_cast hkj)

theorem mem_sample : n ∈ sample N q J ↔ n ∈ J ∧ N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*N ∧ n.Coprime q :=
  mem_filter

theorem initial_filter (N : ℝ) (q b : ℕ) (J : Finset ℕ) (s t : ℤ) (u : ℝ) :
    sample N q (initial b s u J t) =
      (sample N q J).filter (fun (n : ℕ) ↦ t ∈ padded b s (u/n)) := by
  ext n
  simp only [initial,mem_filter,sample]
  tauto

theorem pad_size (hs : |s| ≤ (w:ℤ)) (hr : 0 ≤ R) (hw : 1 ≤ (w:ℝ))
    (hT : (b:ℝ)*R + w ≤ A) : ((padded b s R).card:ℝ) ≤ 3*A := by
  nlinarith [(abs_le.mp (size_padding b hr hs)).2, Nat.cast_nonneg (α := ℝ) b]

theorem pad_abs (hs : |s| ≤ (w:ℤ)) (hr : 0 ≤ R)
    (hT : (b:ℝ)*R + w ≤ A) (ht : t ∈ padded b s R) : |(t:ℝ)| ≤ A := by
  have hs' : |(s:ℝ)| ≤ w := by exact_mod_cast hs
  rw [abs_le] at hs' ⊢
  rw [mem_padded] at ht
  have hl : -(s:ℝ) < t := by exact_mod_cast ht.1
  constructor <;> nlinarith [ht.2,Nat.cast_nonneg (α := ℝ) b]

end Bilinear

end
end
end Axes
