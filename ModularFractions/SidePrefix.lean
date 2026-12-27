module

public import ModularFractions.SideRows
public import ModularFractions.PrefixAbel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prefix control and summation by parts for each grid point -/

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

def sideSum (N : ℝ) (q : ℕ) (z : ℤ) (J : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) :=
  ∑ n ∈ sample N q J, β n * side (frac q z n) h

theorem side_prefix (hk : 2 ≤ k) (hJ : Segment (2*N) J)
    (ht : ∀ i ∈ range l, |t + (i:ℤ)| < (b:ℤ))
    (q : ℕ) (z : ℤ) (β : ℕ → ℂ) (hi : i ≤ l) :
    ‖∑ j ∈ range i, sideSum N q z J β (t+j)‖ ≤ 5 * maximum N b k β q z := by
  have ha (h : ℤ) (hh : h ∈ arc t i) : |h| ≤ (b:ℤ) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact (ht j (range_mono hi hj)).le
  have hb : arc t i ⊆ box b := fun h hh ↦ mem_box.mpr (by exact_mod_cast ha h hh)
  have he : (∑ j ∈ range i, sideSum N q z J β (t+j)) =
      5 * closed N (shortRow b β) q z (arc t i,J) := by
    rw [← arc_sum t i (sideSum N q z J β)]
    unfold sideSum
    rw [sum_comm,closed,mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [rowSum,mul_sum]
    exact sum_congr rfl fun h hh ↦ row_side (ha h hh) _ _ _ _
  rw [he,norm_mul,show ‖(5:ℂ)‖ = 5 by norm_num]
  exact mul_le_mul_of_nonneg_left (le_peak _
    (mem_ranges.mpr ⟨hb,arc_consecutive t i,hJ,Or.inl hk⟩)) (by norm_num)

theorem side_twist (hk : 2 ≤ k) (hJ : Segment (2*N) J)
    (ht : ∀ i ∈ range l, |t + (i:ℤ)| < (b:ℤ)) (hl : l ≤ b)
    (q : ℕ) (z s : ℤ) (β : ℕ → ℂ) :
    ‖∑ i ∈ range l, phase (((t+i:ℤ):ℝ)*drift b s) * sideSum N q z J β (t+i)‖ ≤
      (1+8*|(s:ℝ)|) * (5 * maximum N b k β q z) := by
  refine (twist_bound (fun i ↦ sideSum N q z J β (t+i)) t (drift b s)
    (fun _ hi ↦ side_prefix hk hJ ht q z β hi)).trans ?_
  have hd : (l:ℝ)*|drift b s| ≤ |(s:ℝ)| := by
    rw [drift,abs_neg,abs_div,Nat.abs_cast]
    by_cases hz : b = 0
    · simp [hz]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm |(s:ℝ)|]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg (by norm_num) (maximum_nn _ _ _ _ _ _))

end Bilinear

end
end
end Axes
