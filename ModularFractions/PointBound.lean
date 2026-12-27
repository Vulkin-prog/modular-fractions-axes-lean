module

public import ModularFractions.SidePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One centered grid component versus the two-interval maximum -/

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

def pointSum (p l : ℕ) (N : ℝ) (q : ℕ) (z : ℤ) (J : Finset ℕ) (β : ℕ → ℂ) (s : ℤ) :=
  ∑ n ∈ sample N q J, β n * (↑(grain p l (frac q z n) s - (band p l:ℝ)⁻¹):ℂ)

theorem point_eq (p : ℕ) (hl : 0 < l) (N : ℝ) (q : ℕ) (z : ℤ) (J : Finset ℕ)
    (β : ℕ → ℂ) (s : ℤ) :
    pointSum p l N q z J β s =
      (∑ ξ ∈ paths p l, ∑ j ∈ range l, ∑ i ∈ range l,
          phase (((tone ξ - j + i:ℤ):ℝ)*drift (band p l) s) *
            sideSum N q z J β (tone ξ - j + i)) / (mass p l:ℂ) := by
  simp only [pointSum,grain_spectrum p hl,← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sideSum,mul_sum]
  exact sum_congr rfl fun n _ ↦ mul_left_comm _ _ _

theorem point_loss (p : ℕ) (hl : 0 < l) (hC : 0 ≤ C) :
    ((paths p l).card:ℝ) * ((l:ℝ)*C) / mass p l ≤ C / l := by
  rw [paths_card,Nat.cast_pow,div_le_div_iff₀ (mass_pos p hl) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_lower p hl) hC)
  rw [Nat.mul_add,pow_add]
  exact le_of_eq (by ring)

theorem point_bound (hk : 2 ≤ k) (hJ : Segment (2*N) J)
    (p : ℕ) (hl : 0 < l) (q : ℕ) (z s : ℤ) (β : ℕ → ℂ) :
    ‖pointSum p l N q z J β s‖ ≤
      (1+8*|(s:ℝ)|) * (5 * maximum N (band p l) k β q z) / l := by
  let T := (1+8*|(s:ℝ)|) * (5 * maximum N (band p l) k β q z)
  have ht := maximum_nn N (band p l) k β q z
  have hm := mass_pos p hl
  rw [point_eq p hl,norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le]
  refine le_trans (b := (∑ _ ∈ paths p l, ∑ _ ∈ range l, T) / mass p l) ?_ ?_
  · refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
      (sum_le_sum fun ξ hξ ↦ (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_))) hm.le
    exact side_twist hk hJ (fun _ hi ↦ tone_span hl hξ hi hj)
      (by unfold band; rw [Nat.add_mul,one_mul]; omega) q z s β
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact point_loss p hl (by unfold T; positivity)

end Bilinear

end
end
end Axes
