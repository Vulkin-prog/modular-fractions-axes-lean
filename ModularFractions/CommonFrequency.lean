module

public import ModularFractions.SwitchFunction
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The same real frequency works for every list and divisor in a block -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {Φ : ℝ → ℂ} {W : ℝ → ℝ} {C A L T S U d D : ℝ}

def parameters (T S U d : ℝ) : ℝ × ℝ := (-T/S, U/(d*S))

def coeff (Φ : ℝ → ℂ) (W : ℝ → ℝ) (L T S U d : ℝ) (u w : ℝ) : ℂ :=
  pairFT (switched Φ W L (parameters T S U d)) u w

theorem recovery (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ A) (hr : parameters T S U d ∈ ranges A) (hs : 0 < S)
    (y : ℝ) {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) L) :
    (∫ w, phase (w*l) * ∫ u, phase ((S*u)*y) *
      coeff Φ W L T S U d u w) = Φ (-T*y) * W (U/d * exp l * y) := by
  simp_rw [mul_comm S _, mul_assoc, coeff]
  rw [(weighted_family hp hw hc ha L).exact_recovery hr, switched,window_one hl,
    Complex.ofReal_one,one_mul, parameters]
  congr 2
  · simp only [← mul_assoc,div_mul_cancel₀ _ hs.ne']
  · rw [mul_left_comm _ S, ← mul_assoc, div_mul_eq_mul_div, mul_comm d S,
      ← mul_div_assoc, mul_div_mul_left _ _ hs.ne']
    congr 1
    ring

theorem rescale (hs : 0 < S) (y : ℝ) (f : ℝ → ℂ) :
    (∫ u, phase ((S*u)*y) * f u) =
      (S⁻¹:ℝ) • ∫ t, phase (t*y)*f (t/S) := by
  rw [← abs_of_pos (inv_pos.mpr hs), ← Measure.integral_comp_mul_left
    (fun t ↦ phase (t*y)*f (t/S)) S]
  simp only [mul_div_cancel_left₀ _ hs.ne']

theorem separation (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ A) (hr : parameters T S U d ∈ ranges A) (hs : 0 < S)
    (y : ℝ) {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) L) :
    Φ (-T*y) * W (U/d * exp l * y) =
      (S⁻¹:ℝ) • ∫ w, phase (w*l) * ∫ t, phase (t*y) *
        coeff Φ W L T S U d (t/S) w := by
  rw [← recovery hp hw hc ha hr hs y hl, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← mul_smul_comm]
  exact congrArg (phase (w*l)*·) (rescale hs y (fun u ↦ coeff Φ W L T S U d u w))

theorem speed (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (ha : 0 ≤ A) (L : ℝ) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ T S U d, parameters T S U d ∈ ranges A →
      ∀ u w, ‖coeff Φ W L T S U d u w‖ ≤ B * decay k w * decay k u := by
  obtain ⟨B,hb,hs⟩ := (weighted_family hp hw hc ha L).rapid k
  exact ⟨B,hb,fun _ _ _ _ h ↦ hs _ h⟩

end Signals

end
end
end Axes
