module

public import ModularFractions.SieveWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit tradeoff between sieve level, interval length and exceptional set -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

open Rosser

def lower (b z : ℝ) := 2/b * log (b/z - 1)

theorem reduce_class (h : Branch k ω) (hx : 1 < X) (hq : q ∈ dyad (X^ω)) :
    0 < q ∧ (q:ℝ) ≤ 2*X := by
  have hx' := zero_lt_one.trans hx
  obtain ⟨hl,hh⟩ := (mem_dyad (by positivity)).mp hq
  exact ⟨Nat.cast_pos.mp (lt_trans (by positivity) hl),
    hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hx.le h.lt.le) (by norm_num))⟩

theorem scale_one (h : Branch k ω) (hx : 1 < X) : 1 ≤ X^ω :=
  Real.one_le_rpow hx.le (by linarith [h.half])

theorem Choice.joint (h : Choice k ω b σ) (hz : b/4 ≤ z) (ht : z ≤ b/2)
    (hc : 0 < c) (hu : c < Bilinear.limit k σ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Joint X (X^ω) (X^z) (2/b + ε) (lower b z - ε) (X^(1-c)) := by
  obtain ⟨l,hl⟩ := h.depth
  have hz' : 0 < z := by linarith [h.level_pos]
  have hs : 2 ≤ b/z := (le_div_iff₀ hz').mpr (by linarith)
  have ht' : b/z ≤ 4 := (div_le_iff₀ hz').mpr (by linarith)
  filter_upwards [error_saving h.size h.saving hc hu l,upper_main h.level_pos he,
    lower_main hz' h.level_pos hs ht' he,eventually_gt_atTop (1:ℝ)] with X hw hm hn hx
  have hx' := zero_lt_one.trans hx
  have ht₁ := hw (h.budget hx) (h.support (low := false) (t := b/3) hx hl (by simp))
  have ht₂ := hw (h.budget hx) (h.support (low := true) (t := z) hx hl (by intro; linarith))
  refine joint_of_bounds hx (scale_one h.toBranch hx)
    (Real.rpow_le_rpow_of_exponent_le hx.le (h.exceptional_cost hu)) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hx.le h.small) ht₁ ht₂ ?_ ?_
  · exact fun _ hq ↦ hm (reduce_class h.toBranch hx hq).1
  intro q hq
  obtain ⟨hp,hq'⟩ := reduce_class h.toBranch hx hq
  exact hn hp hq'

theorem Choice.almost (h : Choice k ω b σ) (hz : b/4 ≤ z) (ht : z ≤ b/2)
    (hd : 0 < δ) (hu : 2*δ < Bilinear.limit k σ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, AlmostAll X (X^ω) (X^z) (2/b + ε) (lower b z - ε)
      (X^(1-δ)) (8*X^ω*X^(-δ)) := by
  obtain ⟨c,hc,hc'⟩ := exists_between hu
  have he' : 0 < ε/2 := by positivity
  filter_upwards [h.joint hz ht (by linarith : 0 < c) hc' he',exceptional_eventual he' hc,
    eventually_gt_atTop (1:ℝ)] with X hw hh hx
  have hf := hh (scale_one h.toBranch hx) hw
  rwa [show 2/b+ε/2+ε/2 = 2/b+ε by ring,show lower b z -ε/2-ε/2 = lower b z-ε by ring] at hf

theorem relax (hx : 1 ≤ X) {A' B' : ℝ}
    (hu : A ≤ A') (hl : B' ≤ B) (h : AlmostAll X Q z A B M N) :
    AlmostAll X Q z A' B' M N := by
  obtain ⟨S,hS,hc,hs⟩ := h
  refine ⟨S,hS,hc,?_⟩
  intro q hq hn r u v I hr hI hi
  obtain ⟨hp,hf⟩ := hs q hq hn hr hI hi
  have he := mass_nn hx hI.order q
  exact ⟨hp.trans (mul_le_mul_of_nonneg_right hu he),(mul_le_mul_of_nonneg_right hl he).trans hf⟩

end BrunTitchmarsh

end
end
end Axes
