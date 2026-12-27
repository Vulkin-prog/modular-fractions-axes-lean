module

public import ModularFractions.MomentChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact chord defect, its two zeros and the coefficient bound -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ : ℝ} {low : Bool}

def chord (ω : ℝ) : ℝ := 1-ω+(1-ω)^2/(4-6*(1-ω))

def deficit (k : ℕ) (ω : ℝ) :=
  ((ω*(k+2:ℝ)-k)*(k+1-ω*(k+3:ℝ))) / ((k:ℝ)*(k-1:ℝ)*(4-6*(1-ω)))

theorem chord_pos (hw : 1/2 ≤ ω) (hu : ω < 1) : 0 < chord ω := by
  have hh : 0 < 4-6*(1-ω) := by linarith
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hu) (div_nonneg (sq_nonneg _) hh.le)

theorem chord_value (hw : 1/2 ≤ ω) (hu : ω < 1) :
    2 / chord ω = 2/(1-ω) - 2/(5*ω-1) := by
  have h₁ : 0 < 4-6*(1-ω) := by linarith
  have h₂ : 0 < 5*ω-1 := by linarith
  have h₃ := sub_pos.mpr hu
  rw [div_eq_iff (chord_pos hw hu).ne',chord]
  generalize he : 4-6*(1-ω) = d at *
  generalize hf : 5*ω-1 = f at *
  field_simp
  rw [← he,← hf]
  ring

namespace Branch
variable (h : Branch k ω)
include h

theorem defect : level k ω = chord ω + deficit k ω := by
  have hh : 0 < 4-6*(1-ω) := by linarith [h.half]
  have hk := h.pos
  have hk' := h.sub
  rw [level_eq h.size,left,chord,deficit]
  generalize he : 4-6*(1-ω) = d at *
  field_simp
  rw [← he]
  ring

theorem chord_bound : chord ω ≤ level k ω := by
  have hh : 0 < 4-6*(1-ω) := by linarith [h.half]
  rw [h.defect]
  exact le_add_of_nonneg_right <| div_nonneg
    (mul_nonneg (sub_nonneg.mpr h.lo) (sub_nonneg.mpr h.hi)) (mul_pos (mul_pos h.pos h.sub) hh).le

theorem chord_iff : level k ω = chord ω ↔
    ω = (k:ℝ)/(k+2:ℝ) ∨ ω = (k+1:ℝ)/(k+3:ℝ) := by
  have hh : 0 < 4-6*(1-ω) := by linarith [h.half]
  have hd := mul_pos (mul_pos h.pos h.sub) hh
  rw [h.defect,add_eq_left,deficit,div_eq_zero_iff,or_iff_left hd.ne',mul_eq_zero,
    sub_eq_zero,sub_eq_zero,eq_div_iff (by positivity),eq_div_iff (by positivity)]
  exact or_congr Iff.rfl eq_comm

theorem curve :
    2/level k ω ≤ 2/(1-ω) - 2/(5*ω-1) ∧ 2/(1-ω)-2/(5*ω-1) < 2/(1-ω)-1/2 := by
  constructor
  · rw [← chord_value h.half h.lt]
    exact div_le_div_of_nonneg_left (by norm_num) (chord_pos h.half h.lt) h.chord_bound
  exact sub_lt_sub_left ((lt_div_iff₀ (by linarith [h.half] : 0 < 5*ω-1)).mpr
    (by linarith [h.lt])) _

end Branch

theorem common_endpoint (hk : 2 ≤ k) (hw : ω = (k+1:ℝ)/(k+3:ℝ)) :
    level k ω = level (k+1) ω := by
  have mono {j : ℕ} : (j:ℝ)/(j+2:ℝ) ≤ (j+1:ℝ)/(j+3:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have he : ω = ((k+1:ℕ):ℝ)/((k+1:ℕ)+2:ℝ) := by
    push_cast
    rw [hw]
    ring_nf
  have h₁ : Branch k ω := ⟨hk,hw.symm ▸ mono (j := k),hw.le⟩
  have h₂ : Branch (k+1) ω := ⟨by omega,he.ge,he.le.trans mono⟩
  exact (h₁.chord_iff.mpr (Or.inr hw)).trans (h₂.chord_iff.mpr (Or.inl he)).symm

end BrunTitchmarsh

end
end
end Axes
