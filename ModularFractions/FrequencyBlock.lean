module

public import ModularFractions.CommonFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common time scale for both signs of every complementary modulus -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {Φ : ℝ → ℂ} {W : ℝ → ℝ} {C A L T S U d D : ℝ}

def time (D U : ℝ) := max 1 (U/D)

structure Block (M D U T : ℝ) : Prop where
  size : 1 ≤ M
  lower : 0 < D
  origin : 0 < U
  begin : 1 ≤ T
  active : D*T ≤ M*U

namespace Block

variable {M : ℝ}

theorem one (D U : ℝ) : 1 ≤ time D U := le_max_left _ _

theorem pos (D U : ℝ) : 0 < time D U := zero_lt_one.trans_le (one _ _)

theorem lower_scale (h : Block M D U T) : U ≤ D*time D U := by
  rw [← div_le_iff₀' h.lower]
  exact le_max_right _ _

theorem upper_scale (h : Block M D U T) : D*time D U ≤ M*U := by
  rw [time, mul_max_of_nonneg _ _ h.lower.le,mul_one,mul_div_cancel₀ _ h.lower.ne']
  exact max_le ((le_mul_of_one_le_right h.lower.le h.begin).trans h.active)
    (le_mul_of_one_le_left h.origin.le h.size)

theorem controls_time (h : Block M D U T) : T ≤ M*time D U := by
  refine le_of_mul_le_mul_left (h.active.trans ?_) h.lower
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.lower_scale (zero_le_one.trans h.size)

theorem valid (h : Block M D U T) (hd : D ≤ |d|) (hu : |d| ≤ 2*D) :
    parameters T (time D U) U d ∈ ranges (2*M) := by
  have hs := pos D U
  have hm := zero_le_one.trans h.size
  have ht := zero_lt_one.trans_le h.begin
  have hn := h.lower.trans_le hd
  have he : |U/(d*time D U)| = U/(|d| * time D U) := by
    rw [abs_div, abs_of_pos h.origin, abs_mul, abs_of_pos hs]
  refine ⟨abs_le.mp ?_,abs_le.mp ?_,?_⟩
  · simp only [parameters]
    rw [abs_div,abs_of_pos hs,abs_neg,abs_of_pos ht,div_le_iff₀ hs]
    exact h.controls_time.trans (mul_le_mul_of_nonneg_right (by linarith) hs.le)
  · simp only [parameters]
    rw [he]
    exact ((div_le_one (by positivity)).mpr
      (h.lower_scale.trans (mul_le_mul_of_nonneg_right hd hs.le))).trans (by linarith [h.size])
  · change 1 ≤ 2*M*|U/(d*time D U)|
    rw [he, ← mul_div_assoc,one_le_div (by positivity)]
    exact (mul_le_mul_of_nonneg_right hu hs.le).trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h.upper_scale (by norm_num))

end Block

end Signals

end
end
end Axes
