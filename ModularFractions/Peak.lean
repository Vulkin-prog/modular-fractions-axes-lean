module

public import ModularFractions.Rectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite realization of the supremum over numerator and denominator intervals -/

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

variable {F : ℕ → ℤ → Finset ℤ}

abbrev Pair := Finset ℤ × Finset ℕ

def ranges (N H : ℝ) (k : ℕ) :=
  ((box H).powerset ×ˢ (base (2*N)).powerset).filter (fun w : Pair ↦
    Consecutive w.1 ∧ Segment (2*N) w.2 ∧ (2 ≤ k ∨ w.1 = box H))

theorem consecutive_box (H : ℝ) : Consecutive (box H) := by
  intro i hi j hj x h₁ h₂
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1.trans h₁,h₂.trans (mem_Icc.mp hj).2⟩

theorem mem_ranges {w : Pair} :
    w ∈ ranges N H k ↔ w.1 ⊆ box H ∧ Consecutive w.1 ∧ Segment (2*N) w.2 ∧
      (2 ≤ k ∨ w.1 = box H) := by
  simp only [ranges,mem_filter,mem_product,mem_powerset]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.2.1.sub⟩,h.2⟩⟩

theorem ranges_nonempty (N H : ℝ) (k : ℕ) : (ranges N H k).Nonempty :=
  ⟨(box H,base (2*N)),mem_ranges.mpr
    ⟨le_rfl,consecutive_box _,Segment.all _,Or.inr rfl⟩⟩

def peak (N H : ℝ) (k : ℕ) (g : Pair → ℂ) :=
  (ranges N H k).sup' (ranges_nonempty N H k) fun w ↦ ‖g w‖

theorem peak_le {g : Pair → ℂ} (h : ∀ w ∈ ranges N H k, ‖g w‖ ≤ B) :
    peak N H k g ≤ B := sup'_le _ _ h

theorem le_peak (g : Pair → ℂ) {w : Pair} (h : w ∈ ranges N H k) :
    ‖g w‖ ≤ peak N H k g := le_sup' (fun y ↦ ‖g y‖) h

theorem peak_joint (N H Q : ℝ) (k : ℕ) (g : ℕ → ℤ → Pair → ℂ) :
    ∃ (F : ℕ → ℤ → Finset ℤ) (V : ℕ → ℤ → Finset ℕ), Cuts Q H k F ∧
      Intervals Q (2*N) V ∧ ∀ q x, peak N H k (g q x) = ‖g q x (F q x,V q x)‖ := by
  choose p hp hu using fun q x ↦ exists_max_image (ranges N H k) (fun w ↦ ‖g q x w‖)
    (ranges_nonempty N H k)
  have hh (q x) := mem_ranges.mp (hp q x)
  refine ⟨fun q x ↦ (p q x).1,fun q x ↦ (p q x).2,
    ⟨fun q _ x _ ↦ ⟨(hh q x).1,(hh q x).2.1⟩,?_⟩,fun q _ x _ ↦ (hh q x).2.2.1,?_⟩
  · rcases le_or_gt 2 k with h|h
    · exact Or.inl h
    exact Or.inr ⟨box H,consecutive_box _,by
      funext q x; exact (hh q x).2.2.2.resolve_left h.not_ge⟩
  exact fun q x ↦ le_antisymm (peak_le (hu q x)) (le_peak _ (hp q x))

def peakSum (N H Q : ℝ) (k : ℕ) (g : ℕ → ℤ → Pair → ℂ) :=
  total Q (fun q x ↦ peak N H k (g q x)^(2*k))

theorem at_peak (N H Q : ℝ) (k : ℕ) (g : ℕ → ℤ → Pair → ℂ)
    (h : ∀ F V, Cuts Q H k F → Intervals Q (2*N) V →
      moment Q (2*k) (fun q x ↦ g q x (F q x,V q x)) ≤ B) :
    peakSum N H Q k g ≤ B := by
  obtain ⟨F,V,hf,hv,he⟩ := peak_joint N H Q k g
  simp only [peakSum,he]
  exact h F V hf hv

def both (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ) (w : Pair) :=
  rectangle N a q x w.1 w.2

theorem both_maxima (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      peakSum N H Q k (both N a) ≤ B * size N H Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := rectangles_bound hk he
  exact ⟨B,hB,fun {_ _ _ _} hH hN hq ha ↦ at_peak _ _ _ _ _
    (fun _ _ hf hv ↦ h hH hN hq ha hv hf)⟩

end Maxima

end
end
end Axes
