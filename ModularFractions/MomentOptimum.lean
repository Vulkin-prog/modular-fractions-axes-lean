module

public import ModularFractions.MomentChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison with every integral moment of order at least four -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ : ℝ} {low : Bool}

theorem adjacent (hj : 2 ≤ j) (ω : ℝ) :
    level j ω - level (j+1) ω =
      ((j+1:ℝ)-ω*(j+3:ℝ))/((j:ℝ)*(j-1:ℝ)*(j+1:ℝ)) := by
  have hh : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h₀ : (0:ℝ) < j-1 := by linarith
  rw [level_eq hj,level_eq (show 2 ≤ j+1 by omega),left,left]
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem denom (hj : 2 ≤ j) : 0 < (j:ℝ)*(j-1:ℝ)*(j+1:ℝ) := by
  have hh : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h₀ : (0:ℝ) < j-1 := by linarith
  positivity

namespace Branch
variable (h : Branch k ω)
include h

theorem after (hkj : k ≤ j) : level (j+1) ω ≤ level j ω := by
  have hj := h.size.trans hkj
  rw [← sub_nonneg,adjacent hj]
  have h₁ : (k:ℝ) ≤ j := by exact_mod_cast hkj
  refine div_nonneg ?_ (denom hj).le
  nlinarith [h.hi,h.lt]

theorem before (hj : 2 ≤ j) (hjk : j < k) : level j ω ≤ level (j+1) ω := by
  rw [← sub_nonpos,adjacent hj]
  have h₁ : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  refine div_nonpos_of_nonpos_of_nonneg ?_ (denom hj).le
  nlinarith [h.lo,h.lt]

theorem optimal (hj : 2 ≤ j) : level j ω ≤ level k ω := by
  rcases le_total k j with hkj|hjk
  · clear hj
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (h.after hi).trans ih
  induction hjk using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j h' ih => exact (h.before hj h').trans (ih (by omega))

end Branch

end BrunTitchmarsh

end
end
end Axes
