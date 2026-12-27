module

public import ModularFractions.Panels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Representing each integer interval on the two positive grids -/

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

variable {S : Finset ℤ}

def half (d : Bool) (H : ℝ) (S : Finset ℤ) := (base H).filter fun n ↦ signed d n ∈ S

theorem half_segment (d : Bool) (H : ℝ) (hS : Consecutive S) : Segment H (half d H S) := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi j hj n hl hu
  obtain ⟨hh,he⟩ := mem_filter.mp hi
  obtain ⟨hh',he'⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨(Segment.all H).between _ hh _ hh' n hl hu,?_⟩
  cases d
  · exact hS _ he' _ he _ (by simpa [signed]) (by simpa [signed])
  exact hS _ he _ he' _ (by simpa [signed]) (by simpa [signed])

theorem half_positive (hH : 0 ≤ H) (hS : S ⊆ box H) :
    (half true H S).image (signed true) = S.filter (0 < ·) := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨hh,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨he,by simpa [signed] using (mem_Ioc.mp hh).1⟩
  intro hi
  obtain ⟨hs,hp⟩ := mem_filter.mp hi
  have he : signed true i.natAbs = i := by change (i.natAbs:ℤ) = i; omega
  have ha := mem_box.mp (hS hs)
  rw [← he,signed_real] at ha
  exact mem_image.mpr ⟨i.natAbs,mem_filter.mpr ⟨(mem_base hH).mpr
    ⟨Nat.cast_pos.mpr (by omega),ha⟩,he.symm ▸ hs⟩,he⟩

theorem half_negative (hH : 0 ≤ H) (hS : S ⊆ box H) :
    (half false H S).image (signed false) = S.filter (· < 0) := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨hh,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨he,by simpa [signed] using (mem_Ioc.mp hh).1⟩
  intro hi
  obtain ⟨hs,hp⟩ := mem_filter.mp hi
  have he : signed false i.natAbs = i := by change -(i.natAbs:ℤ) = i; omega
  have ha := mem_box.mp (hS hs)
  rw [← he,signed_real] at ha
  exact mem_image.mpr ⟨i.natAbs,mem_filter.mpr ⟨(mem_base hH).mpr
    ⟨Nat.cast_pos.mpr (by omega),ha⟩,he.symm ▸ hs⟩,he⟩

theorem half_sum (hH : 0 ≤ H) (hS : S ⊆ box H) (f : ℤ → ℂ) (h₀ : f 0 = 0) :
    ∑ i ∈ S, f i = (∑ u ∈ half true H S, f (signed true u)) +
      ∑ u ∈ half false H S, f (signed false u) := by
  rw [← sum_image (f := f) (signed_inj true).injOn,
      ← sum_image (f := f) (signed_inj false).injOn,
      half_positive hH hS,half_negative hH hS]
  rw [← sum_filter_add_sum_filter_not S (0 < ·) f]
  congr 1
  symm
  refine sum_subset (fun x hx ↦ ?_) (fun x hx h ↦ ?_)
  · obtain ⟨hh,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,not_lt.mpr ht.le⟩
  obtain ⟨hh,ht⟩ := mem_filter.mp hx
  have hn : ¬x < 0 := fun h' ↦ h (mem_filter.mpr ⟨hh,h'⟩)
  rw [show x = 0 by omega,h₀]

end Maxima

end
end
end Axes
