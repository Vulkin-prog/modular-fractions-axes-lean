module

public import ModularFractions.SampleProfile
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Lists of fractions, with repetitions and row-dependent intervals -/

namespace Axes
open Finset PrimeVariance

@[expose] public section
noncomputable section

theorem phase_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [sum_insert ha,prod_insert ha,phase_add,ih]

namespace Shape

variable {k : ℕ}

def choices (s : Shape) (I : ℕ → Finset ℤ) : Finset (ℕ × ℤ) :=
  (dyad s.N).biUnion fun n ↦ (I n).image (Prod.mk n)

def lists (s : Shape) (I : Fin k → ℕ → Finset ℤ) : Finset (Fin k → ℕ × ℤ) :=
  Fintype.piFinset (fun i ↦ s.choices (I i))

def value (s : Shape) (p : ℕ × ℤ) := s.N * p.2 / (s.H * p.1)

def y (s : Shape) (p : Fin k → ℕ × ℤ) := ∑ i, s.value (p i)

def nearLists (s : Shape) (I : Fin k → ℕ → Finset ℤ) (L : ℝ) :=
  (s.lists I).filter fun p ↦ |s.y p| ≤ 1/L

variable {s : Shape} {I : Fin k → ℕ → Finset ℤ}

theorem mem_choices {J : ℕ → Finset ℤ} {p : ℕ × ℤ} :
    p ∈ s.choices J ↔ p.1 ∈ dyad s.N ∧ p.2 ∈ J p.1 := by
  rcases p with ⟨n,i⟩
  simp [choices]

theorem mem_lists {p : Fin k → ℕ × ℤ} :
    p ∈ s.lists I ↔ ∀ i, (p i).1 ∈ dyad s.N ∧ (p i).2 ∈ I i (p i).1 := by
  simp only [lists,Fintype.mem_piFinset,mem_choices]

theorem mem_nearLists {p : Fin k → ℕ × ℤ} {L : ℝ} :
    p ∈ s.nearLists I L ↔ (∀ i, (p i).1 ∈ dyad s.N ∧ (p i).2 ∈ I i (p i).1) ∧
      |s.y p| ≤ 1/L := by
  rw [nearLists, mem_filter,mem_lists]

theorem sum_choices {R : Type*} [AddCommMonoid R] (s : Shape)
    (J : ℕ → Finset ℤ) (g : ℕ × ℤ → R) :
    ∑ p ∈ s.choices J, g p = ∑ n ∈ dyad s.N, ∑ i ∈ J n, g (n,i) := by
  have hd : Set.PairwiseDisjoint ↑(dyad s.N) (fun n ↦ (J n).image (Prod.mk n)) := by
    intro m _ n _ he
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,he'⟩ := mem_image.mp hq
    exact he (congrArg Prod.fst he'.symm)
  rw [choices,sum_biUnion hd]
  exact sum_congr rfl fun _ _ ↦ sum_image (fun _ _ _ _ he ↦ congrArg Prod.snd he)

theorem choices_eq (s : Shape) (J : ℕ → Finset ℤ) (t : ℝ) :
    ∑ p ∈ s.choices J, phase (t * s.value p) =
      ∑ n ∈ dyad s.N, intervalSum (J n) (s.theta t / n) := by
  rw [sum_choices]
  refine sum_congr rfl fun n _ ↦ sum_congr rfl fun i _ ↦ ?_
  congr 1
  unfold value theta
  dsimp only
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem lists_eq (s : Shape) (I : Fin k → ℕ → Finset ℤ) (t : ℝ) :
    ∑ p ∈ s.lists I, phase (t * s.y p) =
      ∏ i, ∑ n ∈ dyad s.N, intervalSum (I i n) (s.theta t / n) := by
  simp only [y,mul_sum,phase_finset,← choices_eq]
  exact (prod_univ_sum (κ := fun _ : Fin k ↦ ℕ × ℤ) (fun i ↦ s.choices (I i))
    (fun _ p ↦ phase (t * s.value p))).symm

theorem lists_fourier {Y B t : ℝ} (h : Allowance Y 4 B) (hs : s.N ≤ Y)
    (ht : |t| ≤ Y) (hi : ∀ i, ∀ n ∈ dyad s.N, Window s.Z (I i n)) :
    ‖∑ p ∈ s.lists I, phase (t/6 * s.y p)‖ ≤ s.profile B t ^ k := by
  rw [lists_eq,norm_prod]
  refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (g := fun _ ↦ s.profile B t)
    (fun i _ ↦ (norm_sum_le _ _).trans (sum_intervals h hs ht (hi i)))).trans_eq ?_
  simp

end Shape

end
end
end Axes
