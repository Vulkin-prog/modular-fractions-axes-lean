module

public import ModularFractions.Progression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic remainders for one interval in a denominator block -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def remSum (q m r : ℕ) (y : ℝ) (J : Finset ℕ) (β : ℕ → ℂ) :=
  ∑ n ∈ J, β n * (remainder q (m*n) r y:ℂ)

theorem remSum_zero (hm : ¬m.Coprime q) (y : ℝ) (J : Finset ℕ)
    (r : ℕ) (β : ℕ → ℂ) : remSum q m r y J β = 0 := by
  simp [remSum,remainder,Nat.coprime_mul_iff_left,hm]

structure Piece (N : ℝ) (J : Finset ℕ) : Prop extends Segment (2*N) J where
  lower : ∀ i ∈ J, N ≤ (i:ℝ)

theorem Piece.weighted_eq (h : Piece N J) (hN : 0 ≤ N) (hq : 0 < q) (hm : m.Coprime q)
    (hy : 0 ≤ y) (r : ℕ) (β : ℕ → ℂ) :
    remSum q m r y J β = weighted N q (label q r m) J β (y/(q*(m:ℝ))) := by
  rw [remSum,← sum_subset (show sample N q J ⊆ J from filter_subset _ _) (by
    intro n hn ht
    have hc : ¬n.Coprime q := fun c ↦ ht (mem_sample.mpr
      ⟨hn,h.lower n hn,(Nat.le_floor_iff (show 0 ≤ 2*N by positivity)).mp (mem_Ioc.mp (h.sub hn)).2,c⟩)
    simp [remainder,Nat.coprime_mul_iff_left,hc])]
  exact sum_congr rfl fun n hn ↦ by
    rw [remainder_eq hq hm (mem_sample.mp hn).2.2.2 hy]

theorem Piece.trivial (h : Piece N J) (hN : 0 ≤ N) (hq : 0 < q)
    (hy : 0 ≤ y) (hβ : ∀ i, ‖β i‖ ≤ 1) (m r : ℕ) :
    ‖remSum q m r y J β‖ ≤ 2*N := by
  by_cases hm : m.Coprime q
  · rw [h.weighted_eq hN hq hm hy]
    exact trivial_weighted hβ hN h.toSegment (by positivity) _ _
  rw [remSum_zero hm,norm_zero]
  positivity

theorem Piece.estimate (h : Piece N J) (hN : 0 < N) (hq : 0 < q) (hm : m.Coprime q)
    (hy : 0 ≤ y) (hβ : ∀ i, ‖β i‖ ≤ 1) (r : ℕ) (hk : 2 ≤ k)
    (ha : Accurate p l w X) (hr : y/(q*(m:ℝ)) ≤ R*N) (hx : R ≤ X)
    (hT : (band p l:ℝ)*R + w ≤ A) :
    ‖remSum q m r y J β‖ ≤ 24*N*w/band p l +
      270*A^2/l * jointMax N (band p l) k β q (label q r m) := by
  rw [h.weighted_eq hN.le hq hm hy]
  exact ha.weighted_le hk h.toSegment hβ hN (by positivity) hr hx hT _ _

end Bilinear

end
end
end Axes
