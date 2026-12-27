module

public import ModularFractions.BlockSupport
public import ModularFractions.WeightedSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From sparse rows to the intervals used in the proximity count -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {a : ArrayRows} {n : ℕ}

def hull (s : Shape) (a : ArrayRows) (n : ℕ) :=
  (box s.H).filter fun h ↦ ∃ i j, a n i ≠ 0 ∧ a n j ≠ 0 ∧ i ≤ h ∧ h ≤ j

theorem mem_hull {i : ℤ} : i ∈ s.hull a n ↔
    |(i:ℝ)| ≤ s.H ∧ ∃ x y, a n x ≠ 0 ∧ a n y ≠ 0 ∧ x ≤ i ∧ i ≤ y := by
  rw [hull,mem_filter,mem_box]

theorem Rows.hull_mem (h : s.Rows a) (hn : n ∈ dyad s.N)
    {i : ℤ} (hi : a n i ≠ 0) : i ∈ s.hull a n :=
  mem_hull.mpr ⟨((h n hn).support i hi).2,i,i,hi,hi,le_rfl,le_rfl⟩

theorem Rows.window (h : s.Rows a) (hn : n ∈ dyad s.N) : Window s.Z (s.hull a n) := by
  constructor
  · intro i hi j hj z hiz hzj
    obtain ⟨hu,x,y,hx,_,hxi,_⟩ := mem_hull.mp hi
    obtain ⟨hv,u,v,_,hy,_,hjv⟩ := mem_hull.mp hj
    exact mem_hull.mpr ⟨abs_le.mpr ⟨(abs_le.mp hu).1.trans (Int.cast_le.mpr hiz),
      (Int.cast_le.mpr hzj).trans (abs_le.mp hv).2⟩,
      x,v,hx,hy,hxi.trans hiz,hzj.trans hjv⟩
  · intro i hi j hj
    obtain ⟨_,x,y,_,hy,_,hiy⟩ := mem_hull.mp hi
    obtain ⟨_,u,v,hu,_,huj,_⟩ := mem_hull.mp hj
    exact (sub_le_sub (Int.cast_le.mpr hiy) (Int.cast_le.mpr huj)).trans
      ((h n hn).diameter y u hy hu)

def active (a : ArrayRows) (p : ℕ × ℤ) := if p.2.natAbs.Coprime p.1 then a p.1 p.2 else 0

def rowsWeight (b : Fin k → ArrayRows) (p : Fin k → ℕ × ℤ) := ∏ i, active (b i) (p i)

theorem Rows.active_le (h : s.Rows a) (hn : n ∈ dyad s.N) (i : ℤ) :
    ‖active a (n,i)‖ ≤ 1 := by
  simp only [active]
  split
  · exact (h n hn).variation.at_point _
  · simp

theorem rowsWeight_le {b : Fin k → ArrayRows} (ha : ∀ i, s.Rows (b i)) (hp : s.DenRange p) :
    ‖rowsWeight b p‖ ≤ 1 := by
  rw [rowsWeight,norm_prod]
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
    (ha i).active_le (hp i) (p i).2)

theorem rowsWeight_unit {b : Fin k → ArrayRows} (hp : rowsWeight b p ≠ 0) (i : Fin k) :
    (p i).2.natAbs.Coprime (p i).1 := by
  by_contra hn
  exact hp (prod_eq_zero (mem_univ i) (by simp [active,hn]))

theorem range_of_list {I : Fin k → ℕ → Finset ℤ} (h : p ∈ s.lists I) : s.DenRange p :=
  fun i ↦ (mem_lists.mp h i).1

def hulls (s : Shape) (b : Fin k → ArrayRows) := fun i ↦ s.hull (b i)

theorem hulls_windows {b : Fin k → ArrayRows} (ha : ∀ i, s.Rows (b i)) :
    s.Windows (s.hulls b) :=
  fun i _ hn ↦ (ha i).window hn

end Shape

end
end
end Axes
