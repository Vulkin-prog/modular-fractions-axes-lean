module

public import ModularFractions.DenominatorBlocks
public import ModularFractions.IntervalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rows on a signed numerator interval -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

open Axes.Tree

variable {d e : Bool} {U V : ℕ → ℤ → Finset ℕ}

structure Panel (N H : ℝ) (a : ArrayRows) : Prop where
  variation : ∀ n ∈ dyad N, Variation (a n) 1
  support : ∀ n ∈ dyad N, ∀ h, a n h ≠ 0 → h ≠ 0 ∧ |(h:ℝ)| ≤ H

def signed (d : Bool) (u : ℕ) : ℤ := if d then u else -(u:ℤ)

theorem signed_inj (d : Bool) : Function.Injective (signed d) := by
  intro i j
  cases d <;> simp [signed]

@[simp] theorem signed_abs (d : Bool) (u : ℕ) : (signed d u).natAbs = u := by
  cases d <;> simp [signed]

theorem signed_real (d : Bool) (u : ℕ) : |(signed d u:ℝ)| = u := by
  cases d <;> simp [signed]

theorem signed_box (d : Bool) (h : I ⊆ base H) (hH : 0 ≤ H) :
    I.image (signed d) ⊆ box H := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_box,signed_real]
  exact ((mem_base hH).mp (h hi)).2

theorem signed_consecutive (d : Bool) (hi : Segment H I) :
    Consecutive (I.image (signed d)) := by
  intro a ha b hb x hl hu
  obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hb
  cases d
  · simp [signed] at hl hu
    exact mem_image.mpr ⟨x.natAbs,hi.between _ hj' _ hi' _ (by omega) (by omega),
      by change -(x.natAbs:ℤ) = x; omega⟩
  simp [signed] at hl hu
  exact mem_image.mpr ⟨x.natAbs,hi.between _ hi' _ hj' _ (by omega) (by omega),
    by change (x.natAbs:ℤ) = x; omega⟩

def narrow (a : ArrayRows) (d : Bool) (I : Finset ℕ) : ArrayRows :=
  fun n ↦ clip (I.image (signed d)) (a n)

def Width (I : Finset ℕ) (Z : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, (i:ℝ) - j ≤ Z

theorem width_all (hH : 0 ≤ H) : Width (base H) H := by
  intro i hi j hj
  linarith [((mem_base hH).mp hi).2,Nat.cast_nonneg (α := ℝ) j]

theorem width_cell (H : ℝ) (i j : ℕ) :
    Width (cell H i j) (max 1 (H/2^i)) := by
  intro a ha b hb
  apply le_trans _ (le_max_right _ _)
  linarith only [(mem_cell.mp ha).2.2,(mem_cell.mp hb).2.1,edge_gap H i j]

theorem narrow_rows (ha : Panel s.N s.H a) (d : Bool) (hi : Segment s.H I) (hw : Width I s.Z) :
    s.Rows (narrow a d I) := by
  intro n hn
  have hh (i : ℤ) (h : narrow a d I n i ≠ 0) : i ∈ I.image (signed d) ∧ a n i ≠ 0 := by
    unfold narrow clip at h
    split at h
    · exact ⟨by assumption,h⟩
    exact (h rfl).elim
  refine ⟨(ha.variation n hn).clip (fun i h ↦ (ha.support n hn i h).2)
    (signed_consecutive d hi),?_,fun i h ↦ ha.support n hn i (hh i h).2⟩
  intro i j h₁ h₂
  obtain ⟨l,hl,rfl⟩ := mem_image.mp (hh i h₁).1
  obtain ⟨r,hr,rfl⟩ := mem_image.mp (hh j h₂).1
  cases d
  · simp only [signed,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_natCast]
    linarith [hw r hr l hl]
  simpa [signed] using hw l hl r hr

end Maxima

end
end
end Axes
