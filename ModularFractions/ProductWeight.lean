module

public import ModularFractions.DyadicSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrable majorants for the separated moment, uniformly in the Mellin frequency -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q c B : ℝ}
    {f : Fin k → ℕ → ℂ}

def absoluteMass (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ) (q : ℕ) :=
  ∏ i, ∑ n ∈ s.denominators q 1, ∑ h ∈ s.primitive n, ‖f i n‖*‖b i n h‖

theorem factors_bound (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (t w : ℝ) :
    ‖s.factors b f q x t w‖ ≤ s.absoluteMass b f q := by
  rw [factors,norm_prod,absoluteMass]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  exact (s.F_bound _ 1 q x t).trans_eq (by simp only [twist,twisted,norm_mul,phase_norm,mul_one])

theorem factors_continuous (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (S w : ℝ) : Continuous (fun u ↦ s.factors b f q x (S*u) w) :=
  continuous_finsetProd _ fun _ _ ↦
    (s.continuous_F _ 1 q x).comp (continuous_const.mul continuous_id)

def decayMass (j : ℕ) := ∫ u, decay j u

theorem decayMass_nn (j : ℕ) : 0 ≤ decayMass j :=
  integral_nonneg fun x ↦ (decay_pos j x).le

def sliceNorm (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (S w : ℝ) (j : ℕ) :=
  ∫ u, decay j u * ‖s.factors b f q x (S*u) w‖

theorem slice_norm_int (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (S w : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    Integrable fun u ↦ decay j u * ‖s.factors b f q x (S*u) w‖ := by
  refine ((decay_int hj).mul_const (s.absoluteMass b f q)).mono'
    ((decay_cont j).mul (s.factors_continuous b f q x S w).norm).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (decay_pos _ _).le (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (s.factors_bound b f q x (S*u) w) (decay_pos _ _).le

theorem slice_nonneg (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (S w : ℝ) (j : ℕ) :
    0 ≤ s.sliceNorm b f q x S w j :=
  integral_nonneg fun u ↦ mul_nonneg (decay_pos j u).le (norm_nonneg _)

theorem scale_integral {j : ℕ} (hj : 2 ≤ j) (s : Shape)
    (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ)
    (S w R : ℝ) (g : ℝ → ℂ) (hg : ∀ u, ‖g u‖ ≤ R * decay j u) :
    ‖∫ u, s.factors b f q x (S*u) w * g u‖ ≤ R * s.sliceNorm b f q x S w j := by
  rw [sliceNorm, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) ((s.slice_norm_int b f q x S w hj).const_mul _) ?_)
  filter_upwards with u
  simp only [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hg u) (norm_nonneg _)).trans_eq (by ring)

theorem slice_norm_bound {j : ℕ} (hj : 2 ≤ j) (s : Shape)
    (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ) (S w : ℝ) :
    s.sliceNorm b f q x S w j ≤ decayMass j * s.absoluteMass b f q := by
  rw [sliceNorm,decayMass,← integral_mul_const]
  exact integral_mono (s.slice_norm_int b f q x S w hj) ((decay_int hj).mul_const _)
    fun u ↦ mul_le_mul_of_nonneg_left (s.factors_bound b f q x (S*u) w) (decay_pos j u).le

end Shape

end
end
end Axes
