module

public import ModularFractions.FiniteEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The centered grain has no zero mode -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}


def drift (b : ℕ) (s : ℤ) := -((s:ℝ)/(b:ℝ))

def side (x : ℝ) (h : ℤ) : ℂ := if h = 0 then 0 else phase (h*x)

theorem side_eval (h : ℤ) (x u : ℝ) :
    phase ((h:ℝ)*(x+u)) - (if h = 0 then 1 else 0) =
      phase ((h:ℝ)*u) * side x h := by
  by_cases hh : h = 0
  · simp [side,hh,phase_zero]
  simp only [side,ite_eq_right hh,sub_zero,mul_add,phase_add]
  exact mul_comm _ _

theorem grain_spectrum (p : ℕ) (hl : 0 < l) (x : ℝ) (s : ℤ) :
    (↑(grain p l x s - (band p l:ℝ)⁻¹):ℂ) =
      (∑ ξ ∈ paths p l, ∑ j ∈ range l, ∑ i ∈ range l,
        phase (((tone ξ - j + i:ℤ):ℝ)*drift (band p l) s) *
          side x (tone ξ - j + i)) / (mass p l:ℂ) := by
  have hm := mass_pos p hl
  have hb := band_pos p hl
  rw [Complex.ofReal_sub,grain,kernel,Complex.ofReal_div,Complex.ofReal_inv,
    Complex.ofReal_natCast,sub_eq_add_neg]
  have h : ((band p l:ℂ)⁻¹) = zeroCount p l / (mass p l:ℂ) := by
    rw [← constant_term p hl]
    field_simp
  rw [h,← sub_eq_add_neg,← sub_div,sub_eq_add_neg x,pulse_expansion,zeroCount]
  simp only [← sum_sub_distrib,side_eval,drift]

end Bilinear

end
end
end Axes
