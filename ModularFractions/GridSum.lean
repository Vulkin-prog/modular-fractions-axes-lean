module

public import ModularFractions.PaddedSegment
public import ModularFractions.PointBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summation over the full padded grid for a variable interval length -/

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

def gridSum (p l : ℕ) (s : ℤ) (N : ℝ) (q : ℕ) (z : ℤ) (J : Finset ℕ) (β : ℕ → ℂ) (u : ℝ) :=
  ∑ n ∈ sample N q J, β n * (centered p l s (frac q z n) (u/n):ℂ)

theorem grid_eq (hN : 0 < N) (hu : 0 ≤ u) (hr : u ≤ R*N)
    (p l : ℕ) (s : ℤ) (q : ℕ) (z : ℤ) (J : Finset ℕ) (β : ℕ → ℂ) :
    gridSum p l s N q z J β u =
      ∑ t ∈ padded (band p l) s R,
        pointSum p l N q z (initial (band p l) s u J t) β t := by
  simp only [pointSum,initial_filter,sum_filter]
  rw [sum_comm]
  unfold gridSum
  refine sum_congr rfl fun n hn ↦ ?_
  have hnr := (mem_sample.mp hn).2.1
  have ht := padded_mono (band p l) s
    ((div_le_div_of_nonneg_left hu hN hnr).trans ((div_le_iff₀ hN).mpr hr))
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,centered,Complex.ofReal_sum,mul_sum]

theorem grid_bound (hk : 2 ≤ k) (hJ : Segment (2*N) J)
    (hN : 0 < N) (hu : 0 ≤ u) (hr : u ≤ R*N)
    (hs : |s| ≤ (w:ℤ)) (hw : 1 ≤ (w:ℝ)) (hl : 0 < l)
    (hT : (band p l:ℝ)*R + w ≤ A) (q : ℕ) (z : ℤ) (β : ℕ → ℂ) :
    ‖gridSum p l s N q z J β u‖ ≤ 135*A^2/l * maximum N (band p l) k β q z := by
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left (hu.trans hr) hN
  have hA : 1 ≤ A := hw.trans ((le_add_of_nonneg_left (by positivity)).trans hT)
  have hc := pad_size hs hR hw hT
  have hM := maximum_nn N (band p l) k β q z
  rw [grid_eq hN hu hr]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ _ ∈ padded (band p l) s R, 9*A * (5*maximum N (band p l) k β q z) / l) ?_ ?_)
  · refine sum_le_sum fun t ht ↦ (point_bound hk (initial_segment hJ hu _ _ _) p hl _ _ _ _).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [pad_abs hs hR hT ht]) (by positivity)) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end Bilinear

end
end
end Axes
