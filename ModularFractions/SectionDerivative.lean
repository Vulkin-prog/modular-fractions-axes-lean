module

public import PrimeVariance.Phase
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates on smooth compactly supported sections -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ → ℂ} {K : Set E} {C : ℝ}

theorem smooth_sections (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ iteratedDeriv k (f p.1) p.2) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hf
  | succ k ih =>
    let g : (E × ℝ) → ℝ → ℂ := fun p x ↦ iteratedDeriv k (f p.1) x
    have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have h := (hg.fderiv contDiff_snd (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).clm_apply
      (contDiff_const (c := (1 : ℝ)))
    simpa only [iteratedDeriv_succ, fderiv_apply_one_eq_deriv, g] using h

theorem smooth_row (hf : ContDiff ℝ ∞ (Function.uncurry f)) (p : E) :
    ContDiff ℝ ∞ (f p) :=
  hf.comp ((contDiff_const (c := p)).prodMk contDiff_id)

theorem off_derivative {g : ℝ → ℂ}
    (hg : ∀ x ∉ Set.Icc (-C) C, g x = 0) (k : ℕ) (x : ℝ) (hx : x ∉ Set.Icc (-C) C) :
    iteratedDeriv k g x = 0 := by
  induction k generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using hg x hx
  | succ k ih =>
    have H : iteratedDeriv k g =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact ih y hy
    rw [iteratedDeriv_succ, H.deriv_eq]
    simp

theorem row_integrable {g : ℝ → ℂ} (ht : ContDiff ℝ ∞ g)
    (hg : ∀ x ∉ Set.Icc (-C) C, g x = 0) (k : ℕ) :
    Integrable (iteratedDeriv k g) := by
  exact (ht.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc
      (fun x hx ↦ Classical.byContradiction fun nh ↦ hx (off_derivative hg k x nh)))

/-- Integration in a box of a given uniform majorant. -/
theorem box_bound {g : ℝ → ℂ} (hg : ∀ x ∉ Set.Icc (-C) C, g x = 0)
    {A : ℝ} (h : ∀ x ∈ Set.Icc (-C) C, ‖g x‖ ≤ A) :
    (∫ x, ‖g x‖) ≤ A * volume.real (Set.Icc (-C) C) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (-C) C) (f := fun x ↦ ‖g x‖) (by intro x hx; simp [hg x hx])]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const
    (f := fun x ↦ ‖g x‖) (μ := volume)
    isCompact_Icc.measure_lt_top fun x hx ↦ by simpa using h x hx)

theorem l1_sections (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hK : IsCompact K)
    (hs : ∀ p ∈ K, ∀ x ∉ Set.Icc (-C) C, f p x = 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, (∫ x, ‖iteratedDeriv k (f p) x‖) ≤ B := by
  obtain ⟨A,hA⟩ := (hK.prod (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn
    (smooth_sections hf k).continuous.continuousOn
  refine ⟨|A| * volume.real (Set.Icc (-C) C), by positivity, fun p hp ↦ ?_⟩
  apply box_bound (off_derivative (hs p hp) k)
  exact fun x hx ↦ (hA (p,x) ⟨hp,hx⟩).trans (le_abs_self _)

theorem simple_power (x : ℝ) (k : ℕ) :
    (1+|x|)^k ≤ 2^k * (1+|x|^k) := by
  rcases le_total |x| 1 with h | h
  · have hh := pow_le_pow_left₀ (by positivity) (show 1 + |x| ≤ 2 by linarith) k
    exact hh.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hh := pow_le_pow_left₀ (by positivity) (show 1 + |x| ≤ 2*|x| by linarith) k
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

/-- The constant is uniform on the full compact parameter set. -/
theorem transform_bound (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hK : IsCompact K)
    (hs : ∀ p ∈ K, ∀ x ∉ Set.Icc (-C) C, f p x = 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ t : ℝ, (1+|t|)^k * ‖𝓕 (f p) t‖ ≤ B := by
  obtain ⟨A,hA,h₁⟩ := l1_sections hf hK hs 0
  obtain ⟨B,hB,h₂⟩ := l1_sections hf hK hs k
  simp only [iteratedDeriv_zero] at h₁
  refine ⟨2^k * (A + ((2 * π) ^ k)⁻¹ * B),by positivity,fun p hp t ↦ ?_⟩
  apply (mul_le_mul_of_nonneg_right (simple_power t k) (norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := smooth_row hf p
  apply (Real.one_add_pow_mul_norm_fourier_le (ht.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    (fun j _ ↦ row_integrable ht (hs p hp) j) t).trans
  exact add_le_add (h₁ p hp) (mul_le_mul_of_nonneg_left (h₂ p hp) (by positivity))

end Signals

end
end
end Axes
