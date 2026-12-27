module

public import ModularFractions.MomentChoice
public import ModularFractions.JointExceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two power ranges, with separate allowances for the bilinear and the splitting steps -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ : ℝ} {low : Bool}

structure Choice (k : ℕ) (ω b σ : ℝ) extends Branch k ω where
  level_pos : 0 < b
  saving : 0 < σ
  fits : σ ≤ left k ω
  room : b + σ < level k ω

theorem Branch.left_scale (h : Branch k ω) : left k ω ≤ 1-ω := by
  rw [left,div_le_iff₀ h.sub]
  linarith [h.half]

theorem Branch.choose (h : Branch k ω) (hb : 0 < b) (hu : b < level k ω) :
    ∃ σ, Choice k ω b σ := by
  let σ := min (left k ω) ((level k ω-b)/2)
  exact ⟨σ,h,hb,lt_min h.left_pos (by linarith),min_le_left ..,
    by linarith [show σ ≤ (level k ω-b)/2 from min_le_right ..]⟩

namespace Choice
variable (h : Choice k ω b σ)
include h

theorem level_lt : b < level k ω := by linarith [h.saving,h.room]

theorem small : b/3 ≤ ω := by linarith [h.level_lt,h.toBranch.cap,h.toBranch.half]

theorem budget (hx : 1 < X) :
    Bilinear.Window X (X^(left k ω-σ)) (X^(right k ω)) (X^ω) (X^σ) k := by
  have hx' := zero_lt_one.trans hx
  have hk := h.toBranch.pos
  have hk' := h.toBranch.sub
  refine ⟨h.size,hx.le,one_le_rpow hx.le h.saving.le,one_le_rpow hx.le (sub_nonneg.mpr h.fits),
    one_le_rpow hx.le h.toBranch.right_pos.le,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hx'.le]
    exact Real.self_le_rpow_of_one_le hx.le (by push_cast; linarith [h.toBranch.half])
  · rw [← Real.rpow_mul_natCast hx'.le,right,div_mul_cancel₀ _ hk.ne']
  rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_mul_natCast hx'.le,
    ← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',← Real.rpow_add hx',
    ← Real.rpow_natCast X k,Nat.cast_sub (show 1 ≤ k by linarith [h.size])]
  push_cast
  apply le_of_eq
  congr 1
  unfold left
  field_simp
  ring

theorem spare : 0 < level k ω - (b+σ) := sub_pos.mpr h.room

theorem depth : ∃ l : ℕ, b < (level k ω - (b+σ))*l := by
  obtain ⟨l,hl⟩ := exists_nat_gt (b/(level k ω - (b+σ)))
  exact ⟨l,by rw [mul_comm]; exact (div_lt_iff₀ h.spare).mp hl⟩

theorem support (hx : 1 < X) (hl : b < (level k ω - (b+σ))*l)
    (ht : low = true → 2*t ≤ b) :
    Rosser.Room low (X^b) (X^t) (X^(level k ω - (b+σ)))
      (X^(left k ω-σ)) (X^(right k ω)) l := by
  have hx' := zero_lt_one.trans hx
  refine ⟨⟨one_le_rpow hx.le h.level_pos.le,?_⟩,one_le_rpow hx.le h.spare.le,
    (h.budget hx).left,(h.budget hx).right,?_,?_⟩
  · intro he
    rw [← Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith [ht he])
  · rw [← Real.rpow_add hx',← Real.rpow_add hx',level]
    exact le_of_eq (by ring_nf)
  rw [← Real.rpow_mul_natCast hx'.le]
  exact Real.rpow_lt_rpow_of_exponent_lt hx hl

theorem exceptional_cost (hc : c < Bilinear.limit k σ) : ω ≤ 1-c := by
  linarith [Bilinear.limit_lt h.size h.saving,h.fits,h.toBranch.left_scale,h.saving]

end Choice

end BrunTitchmarsh

end
end
end Axes
