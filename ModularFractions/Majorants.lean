module

public import ModularFractions.Autocorrelation
public import ModularFractions.SampleKernel
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Existence of both smooth majorants from Section 4 -/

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

theorem bump_square (b : ContDiffBump (0:ℝ)) (hb : b.rOut ≤ 1/6)
    (hψ : ∀ t, ψ t = (2:ℂ) * (b.normed volume t:ℂ)) {u : ℝ} (hu : |u| ≤ 1) :
    1 ≤ squareTransform ψ u := by
  have hh : Continuous (fun t ↦ phase (t*(-u))) := by unfold phase; fun_prop
  have hi := (ψ.integrable (μ := volume)).bdd_mul (c := 1) hh.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ (phase_norm _).le)
  rw [square_value]
  apply one_le_pow₀
  refine le_trans ?_ (Complex.re_le_norm _)
  have he : 𝓕 ψ u = ∫ t : ℝ, phase (t*(-u)) * ψ t := transform ψ u
  rw [he]
  refine le_trans (b := ∫ t, RCLike.re (phase (t*(-u)) * ψ t)) ?_ (integral_re hi).le
  rw [← b.integral_normed (μ := volume)]
  refine integral_mono b.integrable_normed hi.re ?_
  intro t
  change b.normed volume t ≤ (phase (t*(-u)) * ψ t).re
  rw [hψ]
  by_cases ht : b.normed volume t = 0
  · simp [ht]
  have hs : t ∈ Function.support (b.normed volume) := ht
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  have hh' : 1/2 ≤ (phase (t*(-u))).re := by
    refine phase_half_abs ?_
    rw [abs_mul,abs_neg]
    have := mul_le_of_le_one_right (abs_nonneg t) hu
    linarith
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,mul_zero,zero_add,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_right hh' (b.nonneg_normed (μ := volume) t)]

theorem exists_window :
    ∃ φ : 𝓢(ℝ,ℝ), (∀ u, 0 ≤ φ u) ∧ (∀ u, |u| ≤ 1 → 1 ≤ φ u) ∧
      HasCompactSupport (testTransform φ) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/12,1/6,by norm_num,by norm_num⟩
  let f : ℝ → ℂ := fun t ↦ (2:ℂ) * (b.normed volume t:ℂ)
  have hm (t : ℝ) (ht : f t ≠ 0) : |t| ≤ 1/6 := by
    have hh : t ∈ Function.support (b.normed volume) :=
      fun h ↦ ht (by simp [f,show b.normed volume t = 0 from h])
    rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hh
    exact hh.le
  have hh : HasCompactSupport f := HasCompactSupport.intro (slab_compact (1/6))
    (fun t ht ↦ by_contra (fun he ↦ ht (abs_le.mp (hm t he))))
  have hc : ContDiff ℝ ∞ f := contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp b.contDiff_normed)
  let ψ := hh.toSchwartzMap hc
  refine ⟨squareTransform ψ,fun u ↦ ?_,fun u hu ↦ bump_square b le_rfl (fun _ ↦ rfl) hu,
    square_compact hm⟩
  rw [square_value]
  exact sq_nonneg _

theorem exists_cutoff :
    ∃ W, ContDiff ℝ ∞ W ∧ Cutoff 4 W ∧ (∀ t, 0 ≤ W t) ∧ ∀ x ∈ Set.Icc (1:ℝ) 2, W x = 1 := by
  let b : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨b,b.contDiff,⟨by norm_num,b.contDiff (n := 1),?_⟩,fun _ ↦ b.nonneg,?_⟩
  · intro x hx
    have he : x ∈ Function.support (b : ℝ → ℝ) := hx
    rw [b.support_eq,Metric.mem_ball,Real.dist_eq] at he
    change |x-3/2| < 1 at he
    obtain ⟨h₁,h₂⟩ := abs_lt.mp he
    constructor <;> linarith
  intro x hx
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |x-3/2| ≤ 1/2
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

end Shape

end
end
end Axes
