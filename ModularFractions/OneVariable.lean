module

public import ModularFractions.SectionDerivative
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decay and exact inversion with the phase used in the arithmetic sums -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

def decay (k : ℕ) (x : ℝ) : ℝ := ((1 + |x|)^k)⁻¹

theorem decay_pos (k : ℕ) (x : ℝ) : 0 < decay k x := by unfold decay; positivity

theorem decay_cont (k : ℕ) : Continuous (decay k) :=
  by
    unfold decay
    refine Continuous.inv₀ (by fun_prop) ?_
    intro x
    exact (by positivity : 0 < (1 + |x|)^k).ne'

theorem decay_int {k : ℕ} (hk : 2 ≤ k) : Integrable (decay k) := by
  have he := integrable_one_add_norm (μ := (volume : Measure ℝ))
    (show (Module.finrank ℝ ℝ : ℝ) < k by simp; omega)
  convert he using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.norm_eq_abs]
  rfl

theorem decay_le_one (k : ℕ) (x : ℝ) : decay k x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg x)))

theorem decay_mono {k l : ℕ} (h : k ≤ l) (x : ℝ) : decay l x ≤ decay k x :=
  (inv_le_inv₀ (by positivity : 0 < (1 + |x|) ^ l) (by positivity : 0 < (1+|x|)^k)).2
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x)) h)

theorem normalized {k : ℕ} {a B t : ℝ} (h : (1+|t|)^k * a ≤ B) :
    a ≤ B * decay k t := by
  rw [decay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem modulated {f : ℝ → ℂ} (hi : Integrable f) (z : ℝ) :
    Integrable fun t ↦ phase (t*z) * f t := by
  apply hi.mono
  · exact (show Continuous (fun t ↦ phase (t*z)) by unfold phase; fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  · filter_upwards with t
    simp

theorem transform (f : ℝ → ℂ) (z : ℝ) :
    𝓕 f z = ∫ t : ℝ, phase (t*(-z)) * f t := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [phase_ofReal, Real.inner_apply, smul_eq_mul]
  congr 4
  ring

theorem inversion {f : ℝ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (hh : Integrable (𝓕 f)) (x : ℝ) :
    (∫ t, phase (t*x) * 𝓕 f t) = f x := by
  rw [← congrFun (hf.fourierInv_fourier_eq hi hh) x, Real.fourierInv_eq_fourier_neg]
  simp only [transform (𝓕 f), neg_neg]

theorem continuous_ft {f : ℝ → ℂ} (hi : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi

theorem decay_integrable {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℂ} (hg : Continuous g)
    {A : ℝ} (h : ∀ t, ‖g t‖ ≤ A * decay k t) : Integrable g :=
  ((decay_int hk).const_mul A).mono' hg.aestronglyMeasurable (ae_of_all _ h)

end Signals

end
end
end Axes
