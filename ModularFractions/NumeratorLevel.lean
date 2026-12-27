module

public import ModularFractions.LevelBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An admissible signed row for every numerator cell -/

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

def Intervals (Q Y : ℝ) (U : ℕ → ℤ → Finset ℕ) : Prop :=
  ∀ q ∈ dyad Q, ∀ x ∈ residues q, Segment Y (U q x)

def BlockBound (k : ℕ) (ε B : ℝ) : Prop := ∀ (s : Shape) (a : ArrayRows) (Q : ℝ),
  1/2 ≤ Q → s.Rows a → ∀ V, Intervals Q (2*s.N) V →
    moment Q (2*k) (selection s a V) ≤ B * s.scale Q 1^ε * s.budget Q 1 k

theorem BlockBound.cell_sum (h : BlockBound k ε B) (s : Shape) (ha : Panel s.N s.H a)
    (hq : 1/2 ≤ Q) (hv : Intervals Q (2*s.N) V) (d : Bool)
    (hi : Segment s.H I) (hw : Width I s.Z) :
    moment Q (2*k) (side true d s.N a (fun _ _ ↦ I) V) ≤
      B * size s.N s.H Q^ε * s.budget Q 1 k := by
  rw [← clip_selection s a d hi.sub V]
  exact h s _ Q hq (narrow_rows ha d hi hw) V hv

def width (H : ℝ) (i : ℕ) := max 1 (H/2^i)

theorem width_le (hH : 1 ≤ H) (i : ℕ) : width H i ≤ H :=
  max_le hH (div_le_self (zero_le_one.trans hH) (one_le_pow₀ (by norm_num)))

theorem width_total (hH : 1 ≤ H) (hi : (2:ℝ)^i ≤ 2*H) : 2^i * width H i ≤ 2*H := by
  rw [width,mul_max_of_nonneg _ _ (by positivity),mul_one,mul_div_cancel₀ _ (by positivity)]
  exact max_le hi (by linarith)

def levelShape (hH : 1 ≤ H) (hN : H ≤ N) (i : ℕ) : Shape :=
  ⟨N,H,width H i,le_max_left _ _,(width_le hH i).trans hN,width_le hH i⟩

theorem BlockBound.numerator_level (h : BlockBound k ε B) (hk : 2 ≤ k) (hb : 0 < B)
    (hH : 1 ≤ H) (hN : H ≤ N)
    (hq : 1/2 ≤ Q) (ha : Panel N H a) (hv : Intervals Q (2*N) V) (d : Bool)
    (hi : (2:ℝ)^i ≤ 2*H) :
    ∑ j ∈ axis i, moment Q (2*k) (fun q x ↦ ∑ u ∈ cell H i j, column true d N a V u q x) ≤
      3 * B * size N H Q^ε * price N H Q k := by
  let s := levelShape hH hN i
  have hh := zero_lt_one.trans_le hH
  have hn := hh.trans_le hN
  have hq' : 0 < Q := by linarith
  have hy := zero_lt_two.trans_le (size_two hn hh hq')
  have hu (j : ℕ) : moment Q (2*k) (fun q x ↦ ∑ u ∈ cell H i j, column true d N a V u q x) ≤
      B * size N H Q^ε * s.budget Q 1 k :=
    h.cell_sum s ha hq hv d (cell_segment H i j) (width_cell H i j)
  refine (sum_le_sum (fun j (_ : j ∈ axis i) ↦ hu j)).trans ?_
  rw [sum_const,nsmul_eq_mul,axis_card,mul_left_comm]
  have hl := level_budget s (by omega : 0 < k) (.inl hk) hq' (width_total hH hi)
  change 2^i * s.budget Q 1 k ≤ 3 * price N H Q k at hl
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B * size N H Q^ε)).trans_eq (by ring)

end Maxima

end
end
end Axes
