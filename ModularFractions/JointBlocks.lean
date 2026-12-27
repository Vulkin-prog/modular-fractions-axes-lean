module

public import ModularFractions.BlockSums
public import ModularFractions.DyadicBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reassembling the two families of blocks -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

theorem spread_split (hq : 0 < q) (X N : ℝ) (m r : ℕ) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    spread X (Segment N) β q m r ≤ ∑ j ∈ indices N, spread X (Piece (2^j)) β q m r := by
  refine spread_le (sum_nonneg fun _ _ ↦ spread_nn ..) ?_
  intro y hy hy' J hJ
  rw [remSum,strip_decomp hJ.sub]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  exact le_spread hq hy hy' hβ (show 0 ≤ 2*(2:ℝ)^j by positivity)
    (fun _ hp ↦ hp.toSegment) (strip_piece hJ j) m r

theorem group_split (hQ : 0 ≤ Q) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (X M N : ℝ) (α : ℕ → ℕ) :
    group X Q (base M) (Segment N) α β ≤
      ∑ i ∈ indices M, ∑ j ∈ indices N, group X Q (strip (base M) i) (Piece (2^j)) α β := by
  unfold group
  rw [sum_comm (s := indices M)]
  simp_rw [sum_comm (s := indices M) (t := dyad Q)]
  rw [sum_comm (s := indices N)]
  refine sum_le_sum fun q hq ↦ ?_
  rw [sum_comm (s := indices N),strip_decomp (show base M ⊆ base M from le_rfl)]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_comm (s := indices N)]
  have hq' := hQ.trans_lt ((mem_dyad hQ).mp hq).1
  exact sum_le_sum fun m _ ↦ spread_split (by exact_mod_cast hq') X N m (α q) hβ

theorem Window.uniform_bound (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) (hB : 0 < B) (hp : PowerBound k ε B)
    (ha : Admissible Q α) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    group X Q (base M) (Segment N) α β ≤
      (1+2*log X)^2 * (groupCost B p k * X / w) := by
  have hc := groupCost_pos hB p k
  have hx := h.positive
  refine (group_split h.qpos.le hβ X M N α).trans (le_trans (b :=
    ∑ _ ∈ indices M, ∑ _ ∈ indices N, groupCost B p k * X/w) ?_ ?_)
  · refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
    have hw' := h.small (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (index_le h.left hi)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (index_le h.right hj)
    have hs : strip (base M) i ⊆ base Q := by
      intro m hm
      obtain ⟨hl,hu⟩ := (mem_base h.mpos.le).mp (mem_strip.mp hm).1
      exact (mem_base h.qpos.le).mpr ⟨hl,hu.trans h.mq⟩
    exact hw'.block_bound hw hB hp (strip_piece (Segment.all M) i) hs ha hβ
  simp only [sum_const,nsmul_eq_mul]
  rw [← mul_assoc,sq]
  have hl := Real.log_nonneg h.scale
  exact mul_le_mul_of_nonneg_right (mul_le_mul (index_card h.left (h.mq.trans h.qx))
    (index_card h.right h.nx) (by positivity) (by positivity)) (by positivity)

end Bilinear

end
end
end Axes
