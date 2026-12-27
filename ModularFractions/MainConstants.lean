module

public import ModularFractions.RosserLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The linear sieve constants for fixed ratios, with the upper sieve at ratio three -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

open Filter
open scoped Topology
variable {k d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ : ℝ} {low : Bool}

theorem upper_constant (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, rosserMain false y (y^(1/(3:ℝ))) * log y ≤ 2 + ε := by
  obtain ⟨C,h⟩ := fail_bound (show sMin false ≤ (3:ℝ) by norm_num [sMin])
  have ht := (product_limit (by norm_num : (0:ℝ)<3)).add (tail_limit false C 3)
  have hc : 3 / exp eulerMascheroniConstant + mainMaj false 3 / exp eulerMascheroniConstant =
      2 := by
    rw [mainMaj,FSieve_three,sub_self,max_self,add_zero,← add_div]
    field_simp
    ring
  rw [hc] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds (lt_add_of_pos_right (2:ℝ) he))] with y hh ht'
  rw [rosserMain_false_eq (Nat.lt_succ_self _),add_mul]
  exact (add_le_add_right (hh _) _).trans (le_of_lt ht')

theorem lower_constant (hs : 2 ≤ s) (hs' : s ≤ 4) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, 2 * log (s-1) - ε ≤ rosserMain true y (y^(1/s)) * log y := by
  obtain ⟨C,h⟩ := fail_bound (show sMin true ≤ s from hs)
  have ht := (product_limit (by linarith : 0 < s)).sub (tail_limit true C s)
  have hc : s / exp eulerMascheroniConstant - mainMaj true s / exp eulerMascheroniConstant =
      2 * log (s-1) := by
    rw [mainMaj,fSieve_eq_of_mem_Icc ⟨hs,hs'⟩,← sub_div]
    field_simp
    ring
  rw [hc] at ht
  filter_upwards [h,ht.eventually (lt_mem_nhds (sub_lt_self _ he))] with y hh ht'
  rw [rosserMain_true_eq (Nat.lt_succ_self _),sub_mul]
  exact (le_of_lt ht').trans (sub_le_sub_left (hh _) _)

end Rosser

end
end
end Axes
