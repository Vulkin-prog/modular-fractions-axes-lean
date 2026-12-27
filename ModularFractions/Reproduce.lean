module

public import ModularFractions.HybridMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reproducing the zero real frequency inside the reduced sum -/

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

theorem reproducer :
    ∃ (g : ℝ → ℂ) (D : ℝ), 0 < D ∧ Integrable g ∧
      (∀ u, ‖g u‖ ≤ D * decay 4 u) ∧ ∀ x : ℝ, |x| ≤ 1 → (∫ t, phase (t*x)*g t) = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f : 𝓢(ℝ,ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM
    (b.hasCompactSupport.toSchwartzMap b.contDiff)
  let g := 𝓕 f
  let D := 2^4 * ((Iic ((4,0):ℕ × ℕ)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) g
  have hn : 0 ≤ D := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨g,D+1,by positivity,g.integrable,fun u ↦ normalized ?_,?_⟩
  · have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
      (le_refl 4) (le_refl 0) g u
    simp only [Real.norm_eq_abs,norm_iteratedFDeriv_zero] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  intro x hx
  have he : b x = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact hx)
  refine (inversion f.continuous f.integrable g.integrable x).trans ?_
  change (b x:ℂ) = 1
  simp [he]

theorem band_value {n : ℕ} {u : ℤ} (hn : n ∈ dyad s.N) (hu : u ∈ s.primitive n) :
    |s.value (n,u)| ≤ 1 := by
  have hh := s.Hpos
  have hn' := s.Npos
  have h := den_pos hn
  have h₁ := ((mem_dyad hn'.le).mp hn).1
  have h₂ := mem_box.mp (mem_filter.mp hu).1
  simp only [value,abs_div,abs_mul,abs_of_pos hn',abs_of_pos hh,Nat.abs_cast]
  rw [div_le_one (by positivity),mul_comm]
  exact mul_le_mul h₂ h₁.le hn'.le hh.le

theorem band_phase (s : Shape) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) (u : ℤ) :
    phase (u*s.freq q x t n) = phase (u*s.freq q x 0 n) * phase (t*s.value (n,u)) := by
  rw [← phase_add]
  unfold freq frequency theta value
  congr 1
  dsimp only
  ring

theorem reproduce (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ)
    {g : ℝ → ℂ} (hi : Integrable g)
    (hg : ∀ v : ℝ, |v| ≤ 1 → (∫ t, phase (t*v)*g t) = 1) :
    s.F a q x 0 1 = ∫ t, s.F a q x t 1 * g t := by
  have he (n : ℕ) (u : ℤ) (t : ℝ) :
      a n u * phase (u*s.freq q x t n) * g t =
      (a n u * phase (u*s.freq q x 0 n)) * (phase (t*s.value (n,u))*g t) := by
    rw [band_phase]
    ring
  have hh (n : ℕ) (u : ℤ) :
      Integrable (fun t ↦ a n u * phase (u*s.freq q x 0 n) * (phase (t*s.value (n,u))*g t)) :=
    (modulated hi _).const_mul _
  unfold F term wave
  simp only [sum_mul]
  simp only [he]
  rw [integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ (fun u _ ↦ hh n u))]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ (fun u _ ↦ hh n u)]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [integral_const_mul,hg _ (band_value (mem_denominators.mp hn).1 hu),mul_one]

end Shape

end
end
end Axes
