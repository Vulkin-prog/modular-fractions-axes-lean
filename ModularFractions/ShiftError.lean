module

public import ModularFractions.ComplexBracket
public import ModularFractions.GridSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the weighted discrepancy of a denominator segment -/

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

def weighted (N : ℝ) (q : ℕ) (z : ℤ) (J : Finset ℕ) (β : ℕ → ℂ) (u : ℝ) :=
  ∑ n ∈ sample N q J, β n * (↑(count (frac q z n) (u/n) - u/n):ℂ)

theorem sample_card (hN : 0 ≤ N) (hJ : Segment (2*N) J) (q : ℕ) :
    ((sample N q J).card:ℝ) ≤ 2*N := by
  have hh : sample N q J ⊆ base (2*N) := (filter_subset _ _).trans hJ.sub
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [base,Nat.card_Ioc,tsub_zero]
  exact Nat.floor_le (by positivity)

theorem trivial_weighted (hβ : ∀ i, ‖β i‖ ≤ 1) (hN : 0 ≤ N)
    (hJ : Segment (2*N) J) (hu : 0 ≤ u) (q : ℕ) (z : ℤ) :
    ‖weighted N q z J β u‖ ≤ 2*N := by
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ ∈ sample N q J, (1:ℝ)) ?_ ?_)
  · refine sum_le_sum fun n _ ↦ ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (hβ n) (count_error _ (by positivity)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sample_card hN hJ q

def jointMax (N : ℝ) (b k : ℕ) (β : ℕ → ℂ) (q : ℕ) (z : ℤ) :=
  maximum N b k β q z + maximum N b k (modulus β) q z

theorem jointMax_nn (N : ℝ) (b k : ℕ) (β : ℕ → ℂ) (q : ℕ) (z : ℤ) :
    0 ≤ jointMax N b k β q z := add_nonneg (maximum_nn ..) (maximum_nn ..)

theorem Accurate.weighted_le (h : Accurate p l w X)
    (hk : 2 ≤ k) (hJ : Segment (2*N) J) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (hN : 0 < N) (hu : 0 ≤ u) (hr : u ≤ R*N) (hx : R ≤ X)
    (hT : (band p l:ℝ)*R + w ≤ A) (q : ℕ) (z : ℤ) :
    ‖weighted N q z J β u‖ ≤ 24*N*w/band p l +
      270*A^2/l * jointMax N (band p l) k β q z := by
  have hw : (1:ℝ) ≤ w := Nat.one_le_cast.mpr h.padding
  have he (n : ℕ) (hn : n ∈ sample N q J) :=
    h.envelope (frac q z n) (show 0 ≤ u/n by positivity)
      ((div_le_div_of_nonneg_left hu hN (mem_sample.mp hn).2.1).trans
        (((div_le_iff₀ hN).mpr hr).trans hx))
  have hc := weighted_bracket hβ (by positivity) he
  have hb (s : ℤ) (hs : |s| ≤ (w:ℤ)) (α : ℕ → ℂ) :=
    grid_bound hk hJ hN hu hr hs hw h.positive hT q z α
  have hc' := add_le_add (add_le_add (add_le_add (hb w (by simp) β)
    (hb w (by simp) (modulus β))) (hb (-w) (by simp) (modulus β)))
      (mul_le_mul_of_nonneg_right (sample_card hN.le hJ q)
        (show 0 ≤ 3*(4*(w:ℝ)/band p l) by positivity))
  refine (hc.trans hc').trans ?_
  unfold jointMax
  have hv : 0 ≤ 135*A^2/l * maximum N (band p l) k β q z :=
    mul_nonneg (by positivity) (maximum_nn ..)
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

end Bilinear

end
end
end Axes
