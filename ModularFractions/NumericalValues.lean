module

public import ModularFractions.MomentLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Checking the eight rows of Table 1 and both lower-bound examples -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

def Row (ω : ℝ) (k : ℕ) (μ ν D C A : ℝ) : Prop :=
  Branch k ω ∧ left k ω = μ ∧ right k ω = ν ∧ level k ω = D ∧ 2/D = C ∧ 2/(1-ω) = A

theorem table :
    Row (1/2) 2 (1/2) (1/4) (3/4) (8/3) 4 ∧
    Row (51/100) 2 (47/100) (51/200) (29/40) (80/29) (200/49) ∧
    Row (8/15) 2 (2/5) (4/15) (2/3) 3 (30/7) ∧
    Row (3/5) 3 (3/10) (1/5) (1/2) 4 5 ∧
    Row (2/3) 4 (2/9) (1/6) (7/18) (36/7) 6 ∧
    Row (7/10) 4 (1/6) (7/40) (41/120) (240/41) (20/3) ∧
    Row (3/4) 6 (3/20) (1/8) (11/40) (80/11) 8 ∧
    Row (9/10) 18 (9/170) (1/20) (7/68) (136/7) 20 := by
  norm_num [Row,level,left,right]
  repeat' first | constructor! | norm_num

theorem ratio_first : (0.595:ℝ) < 8/3 * log (5/4) := by
  have he := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(1:ℝ)/5| < 1) 7)).2
  rw [show (1:ℝ)-1/5 = (5/4)⁻¹ by norm_num,Real.log_inv] at he
  norm_num [sum_range_succ] at he
  linarith

theorem ratio_next : (0.4448:ℝ) < 80/29 * log (47/40) := by
  have he := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(7:ℝ)/47| < 1) 7)).2
  rw [show (1:ℝ)-7/47 = (47/40)⁻¹ by norm_num,Real.log_inv] at he
  norm_num [sum_range_succ] at he
  linarith

theorem examples :
    (0.595:ℝ) < lower (level 2 (1/2)) (1/3) ∧ (0.4448:ℝ) < lower (level 2 (51/100)) (1/3) := by
  have h := And.intro ratio_first ratio_next
  norm_num [lower,level,left,right] at h ⊢
  exact h

theorem cube_range (hw : 1/2 ≤ ω) (ht : ω < 8/15) :
    Branch 2 ω ∧ level 2 ω/3 ≤ 1/3 ∧ (1:ℝ)/3 < level 2 ω/2 := by
  refine ⟨⟨by norm_num,?_,?_⟩,?_,?_⟩ <;> norm_num [level,left,right] <;> linarith

end BrunTitchmarsh

end
end
end Axes
