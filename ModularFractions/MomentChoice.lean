module

public import ModularFractions.ProgressionMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence of a moment on every branch of the exponent curve -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ : ℝ} {low : Bool}

def left (k : ℕ) (ω : ℝ) : ℝ := ((k:ℝ)-(k+1:ℝ)*ω)/(k-1:ℝ)
def right (k : ℕ) (ω : ℝ) : ℝ := ω/k
def level (k : ℕ) (ω : ℝ) := left k ω + right k ω

structure Branch (k : ℕ) (ω : ℝ) : Prop where
  size : 2 ≤ k
  start : (k:ℝ)/(k+2:ℝ) ≤ ω
  stop : ω ≤ (k+1:ℝ)/(k+3:ℝ)

theorem branches (hw : 1/2 ≤ ω) (hu : ω < 1) : ∃ k, Branch k ω := by
  let k := ⌊2*ω/(1-ω)⌋₊
  have hp := sub_pos.mpr hu
  have h₀ : (2:ℝ) ≤ 2*ω/(1-ω) := (le_div_iff₀ hp).mpr (by linarith)
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; exact h₀)
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (by linarith : 0 ≤ 2*ω/(1-ω)))
  have h₂ : 2*ω < (k+1:ℝ)*(1-ω) := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  change (k:ℝ)*(1-ω) ≤ 2*ω at h₁
  exact ⟨k,hk,(div_le_iff₀ (by positivity)).mpr (by linarith),
    (le_div_iff₀ (by positivity)).mpr (by linarith)⟩

theorem level_eq (hk : 2 ≤ k) (ω : ℝ) :
    level k ω = 1-ω+left k ω/k := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k-1 := by linarith
  unfold level left right
  field_simp
  ring

namespace Branch
variable (h : Branch k ω)
include h

theorem two : (2:ℝ) ≤ k := by exact_mod_cast h.size

theorem pos : (0:ℝ) < k := by linarith [h.two]

theorem sub : (0:ℝ) < k-1 := by linarith [h.two]

theorem lo : (k:ℝ) ≤ ω*(k+2:ℝ) := (div_le_iff₀ (by positivity)).mp h.start

theorem hi : ω*(k+3:ℝ) ≤ k+1 := (le_div_iff₀ (by positivity)).mp h.stop

theorem half : 1/2 ≤ ω :=
  le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith [h.two])) h.start

theorem lt : ω < 1 :=
  h.stop.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))

theorem left_pos : 0 < left k ω := by
  have hh : (k+1:ℝ)*ω < k := by
    rcases h.half.eq_or_lt with he|he
    · nlinarith [h.two]
    linarith [h.hi]
  exact div_pos (sub_pos.mpr hh) h.sub

theorem left_le : left k ω ≤ 1/2 := by
  rw [left,div_le_iff₀ h.sub]
  nlinarith [h.half,h.two]

theorem right_pos : 0 < right k ω := div_pos (by linarith [h.half]) h.pos

theorem gain : 1-ω < level k ω := by
  rw [level_eq h.size]
  exact lt_add_of_pos_right _ (div_pos h.left_pos h.pos)

theorem positive : 0 < level k ω := add_pos h.left_pos h.right_pos

theorem cap : level k ω ≤ 3/4 := by
  rw [level_eq h.size]
  exact le_trans (add_le_add (show 1-ω ≤ 1/2 by linarith [h.half])
    (show left k ω/k ≤ 1/4 from (div_le_iff₀ h.pos).mpr (by linarith [h.two,h.left_le]))) (by norm_num)

end Branch

end BrunTitchmarsh

end
end
end Axes
