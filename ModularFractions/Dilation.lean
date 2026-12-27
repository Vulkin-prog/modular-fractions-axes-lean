module

public import ModularFractions.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaling the sharp real frequency window -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {a : ArrayRows} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

theorem scale_interval (g : ℝ → ℝ) (hd : 0 < d) :
    ∫ t in slab d, g t = d * ∫ u in slab 1, g (d*u) := by
  have he (u : ℝ) : (slab d).indicator g (d*u) =
      (slab 1).indicator (fun u ↦ g (d*u)) u := by
    have hu : d*u ∈ slab d ↔ u ∈ slab 1 := by
      change -d ≤ d*u ∧ d*u ≤ d ↔ -1 ≤ u ∧ u ≤ 1
      have h₁ : d*(-1) ≤ d*u ↔ -1 ≤ u := mul_le_mul_iff_right₀ hd
      have h₂ : d*u ≤ d*1 ↔ u ≤ 1 := mul_le_mul_iff_right₀ hd
      simpa only [mul_neg,mul_one] using and_congr h₁ h₂
    simp only [Set.indicator,hu]
  have hi := Measure.integral_comp_mul_left ((slab d).indicator g) d
  simp only [he,abs_of_pos (inv_pos.mpr hd),smul_eq_mul] at hi
  rw [integral_indicator (show MeasurableSet (slab d) from measurableSet_Icc),
    integral_indicator (show MeasurableSet (slab 1) from measurableSet_Icc)] at hi
  rw [hi,mul_inv_cancel_left₀ hd.ne']

theorem box_dilate (s : Shape) (a : ArrayRows) (Q T : ℝ) (k : ℕ) (hd : 0 < d) :
    ∫ u in slab d, s.packet a (dyad Q) k (T*u) = d * s.onBox a Q (T*d) k := by
  rw [scale_interval _ hd,onBox]
  simp only [mul_assoc]

theorem budget_dilate (s : Shape) (k : ℕ) (hq : 0 < Q) (ht : 0 < T) (hd : 1 ≤ d) :
    s.budget Q (T*d) k ≤ s.budget Q T k := by
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  unfold budget
  split
  · exact le_rfl
  refine mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) _) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hd) (by positivity)

theorem scale_dilate (s : Shape) (hq : 0 < Q) (T : ℝ) (hd : 1 ≤ d) :
    s.scale Q (T*d) ≤ d * s.scale Q T := by
  have hn := s.Npos
  have hh := s.Hpos
  unfold scale
  rw [mul_add,mul_comm T]
  exact add_le_add_left (le_mul_of_one_le_left (by positivity) hd) _

end Shape

end
end
end Axes
