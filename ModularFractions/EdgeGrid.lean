module

public import ModularFractions.Seed
public import ModularFractions.EdgeFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite grids for summing formally independent edge labels -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Graph

variable {E V A : Type*} [DecidableEq E] [Fintype E] [DecidableEq V]
    {l : List E} {F : Finset E} {e : E}

def grid (T : Finset A) (F : Finset E) (x : E → A) :=
  Fintype.piFinset (fun e ↦ if e ∈ F then T else {x e})

theorem mem_grid {T : Finset A} {x y : E → A} :
    y ∈ grid T F x ↔ ∀ e, if e ∈ F then y e ∈ T else y e = x e := by
  rw [grid,Fintype.mem_piFinset]
  apply forall_congr'
  intro e
  split <;> simp

theorem grid_empty (T : Finset A) (x : E → A) : grid T ∅ x = {x} := by
  simp only [grid,notMem_empty,ite_false,Fintype.piFinset_singleton]

theorem grid_univ (T : Finset A) (x : E → A) :
    grid T univ x = Fintype.piFinset (fun _ : E ↦ T) := by
  simp only [grid,mem_univ,ite_true]

theorem grid_insert (T : Finset A) (x : E → A) (he : e ∉ F) (f : (E → A) → ℝ) :
    ∑ y ∈ grid T F x, ∑ v ∈ T, f (Function.update y e v) =
      ∑ z ∈ grid T (insert e F) x, f z := by
  rw [sum_sigma' (grid T F x) (fun _ ↦ T) (fun y v ↦ f (Function.update y e v))]
  refine sum_bij' (fun y _ ↦ Function.update y.1 e y.2)
    (fun z _ ↦ ⟨Function.update z e (x e),z e⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hy
    apply mem_grid.mpr
    intro d
    by_cases h : d = e
    · simpa only [h,mem_insert_self,ite_true,Function.update_self]
    simpa only [mem_insert,h,false_or,Function.update_of_ne h] using mem_grid.mp h₁ d
  · intro z hz
    refine mem_sigma.mpr ⟨mem_grid.mpr ?_,?_⟩
    · intro d
      by_cases h : d = e
      · simp [h,he]
      simpa only [mem_insert,h,false_or,Function.update_of_ne h] using mem_grid.mp hz d
    · simpa only [mem_insert_self,ite_true] using mem_grid.mp hz e
  · rintro ⟨y,v⟩ hy
    have hh := mem_grid.mp (mem_sigma.mp hy).1 e
    change (if e ∈ F then y e ∈ T else y e = x e) at hh
    rw [ite_eq_right he] at hh
    simp only [Function.update_idem,Function.update_self,← hh,Function.update_eq_self]
  · intro z _
    simp

theorem sum_grid (T : Finset A) (hl : l.Nodup) (x : E → A) (f : (E → A) → ℝ) :
    sumEdges T l f x = ∑ z ∈ grid T l.toFinset x, f z := by
  induction l generalizing f with
  | nil => simp [sumEdges,grid_empty]
  | cons e l ih =>
    obtain ⟨he,h⟩ := List.nodup_cons.mp hl
    rw [sumEdges,ih h,List.toFinset_cons]
    exact grid_insert T x (by simpa) f

theorem sum_here (T : Finset A) (hl : l.Nodup) (x : E → A) (a b : E → V)
    (i : V) (f : (E → A) → ℝ) :
    sumHere T a b i l f x = ∑ z ∈ grid T (l.toFinset.filter (touches a b i)) x, f z := by
  induction l generalizing f with
  | nil => simp [sumHere,grid_empty]
  | cons e l ih =>
    obtain ⟨he,h⟩ := List.nodup_cons.mp hl
    rw [sumHere,List.toFinset_cons,filter_insert]
    by_cases hi : touches a b i e
    · rw [ite_eq_left hi,ite_eq_left hi,ih h]
      exact grid_insert T x (by simp [he]) f
    rw [ite_eq_right hi,ite_eq_right hi,ih h]

theorem contraction (S : Finset V) (T : Finset A) (x : E → A) (a b : E → V)
    (ha : ∀ e, a e ∈ S) (hb : ∀ e, b e ∈ S) (hd : ∀ e, a e ≠ b e)
    (f : V → (E → A) → ℝ) (hf : localRows a b f) (hn : ∀ i z, 0 ≤ f i z) :
    (∑ z ∈ Fintype.piFinset (fun _ : E ↦ T), ∏ i ∈ S, f i z) ≤
      ∏ i ∈ S, √(∑ z ∈ grid T (univ.filter (touches a b i)) x, f i z ^ 2) := by
  have hh := pair_contraction S T a b ha hb hd univ.toList f hf hn x
  simpa only [sum_grid _ (nodup_toList _),sum_here _ (nodup_toList _),
    toList_toFinset,grid_univ] using hh

end Graph

end
end
end Axes
