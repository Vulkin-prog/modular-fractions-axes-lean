module

public import ModularFractions.FourierRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion commutes with the finite list expansion -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℂ} {K : Set E} {C : ℝ}

namespace Family

variable {ι : Type*}

theorem atom_int (h : Family K C f) {p : E} (hp : p ∈ K) (x y : ℝ) :
    Integrable fun w ↦ phase (w*y) * ∫ u, phase (u*x) * pairFT (f p) u w := by
  simp_rw [h.first_inversion hp, inside]
  exact modulated (h.slice_int hp x) y

theorem finite_inside (h : Family K C f) {p : E} (hp : p ∈ K)
    (S : Finset ι) (x y : ι → ℝ) (a : ι → ℂ) (w : ℝ) :
    (∑ i ∈ S, a i * (phase (w*y i) * ∫ u, phase (u*x i) * pairFT (f p) u w)) =
      ∫ u, (∑ i ∈ S, a i * (phase (w*y i)*phase (u*x i))) * pairFT (f p) u w := by
  simp only [← integral_const_mul,sum_mul,mul_assoc]
  rw [integral_finsetSum]
  intro i _
  exact ((modulated (h.integrable_pair hp w) (x i)).const_mul _).const_mul _

theorem finite_integrable (h : Family K C f) {p : E} (hp : p ∈ K)
    (S : Finset ι) (x y : ι → ℝ) (a : ι → ℂ) :
    Integrable (fun w ↦
      ∫ u, (∑ i ∈ S, a i * (phase (w*y i)*phase (u*x i))) * pairFT (f p) u w) := by
  simp_rw [← h.finite_inside hp S x y a]
  exact integrable_finsetSum _ (fun i _ ↦ (h.atom_int hp (x i) (y i)).const_mul _)

theorem finite_inverse (h : Family K C f) {p : E} (hp : p ∈ K)
    (S : Finset ι) (x y : ι → ℝ) (a : ι → ℂ) :
    (∑ i ∈ S, a i * f p (x i) (y i)) =
      ∫ w, ∫ u, (∑ i ∈ S, a i * (phase (w*y i)*phase (u*x i))) * pairFT (f p) u w := by
  simp_rw [← h.finite_inside hp S x y a]
  rw [integral_finsetSum _ (fun i _ ↦ (h.atom_int hp (x i) (y i)).const_mul (a i))]
  simp only [integral_const_mul, h.exact_recovery hp]

end Family

end Signals

end
end
end Axes
