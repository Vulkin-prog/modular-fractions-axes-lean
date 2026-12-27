module

public import ModularFractions.Moderate
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Schwartz weight on the real axis and its scaled measure -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open scoped SchwartzMap InnerProductSpace
variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

variable {φ : 𝓢(ℝ,ℝ)} {ψ : 𝓢(ℝ,ℂ)}

def testTransform (φ : 𝓢(ℝ,ℝ)) : ℝ → ℂ := 𝓕 (fun u ↦ (φ u:ℂ))

theorem test_smooth (φ : 𝓢(ℝ,ℝ)) : ContDiff ℝ ∞ (testTransform φ) :=
  (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM φ)).smooth ⊤

theorem test_profile (h : HasCompactSupport (testTransform φ)) :
    ∃ A c, Profile (testTransform φ) A c := by
  obtain ⟨A,hA⟩ := h.exists_bound_of_continuous (test_smooth φ).continuous
  obtain ⟨c,hc⟩ := h.isCompact.isBounded.subset_closedBall 0
  refine ⟨A,max 1 c,le_max_left _ _,hA,fun u hu ↦ ?_⟩
  have he := hc (subset_tsupport _ (Function.mem_support.mpr hu))
  simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using
    (Metric.mem_closedBall.mp he).trans (le_max_right 1 c)

def windowMeasure (φ : 𝓢(ℝ,ℝ)) (T : ℝ) : Measure ℝ :=
  (volume.withDensity (fun t ↦ ENNReal.ofReal (φ t))).map (fun u ↦ T*u)

instance finite_window (φ : 𝓢(ℝ,ℝ)) (T : ℝ) : IsFiniteMeasure (windowMeasure φ T) := by
  have := isFiniteMeasure_withDensity (φ.integrable (μ := volume)).lintegral_lt_top.ne
  unfold windowMeasure
  infer_instance

theorem window_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hφ : ∀ u, 0 ≤ φ u) {f : ℝ → E} (hf : Continuous f) (T : ℝ) :
    (∫ t, f t ∂windowMeasure φ T) = ∫ u, φ u • f (T*u) := by
  have hc : Continuous (fun u : ℝ ↦ T*u) := continuous_const.mul continuous_id'
  unfold windowMeasure
  rw [integral_map hc.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (φ.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hφ _)]

theorem window_iff (hφ : ∀ u, 0 ≤ φ u) {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    Integrable f (windowMeasure φ T) ↔ Integrable (fun u ↦ φ u * f (T*u)) := by
  have hc : Continuous (fun u : ℝ ↦ T*u) := continuous_const.mul continuous_id'
  unfold windowMeasure
  rw [integrable_map_measure hf.aestronglyMeasurable hc.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (φ.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hφ _),smul_eq_mul,Function.comp_apply]

theorem window_characters (hφ : ∀ u, 0 ≤ φ u) (T : ℝ) :
    Characters (windowMeasure φ T) (testTransform φ) T := by
  intro y
  have hc : Continuous (fun t ↦ phase (t*y)) := by unfold phase; fun_prop
  rw [window_integral hφ hc,testTransform,transform]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [show u * -(-T*y) = T*u*y by ring,Complex.real_smul,mul_comm]

end Shape

end
end
end Axes
