module

public import ModularFractions.EvenPower
public import ModularFractions.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expanding the full even moment before the two types of lists are separated -/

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
    {a : ArrayRows} {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℕ} {x : ℤ}

def Characters (ν : Measure ℝ) (Φ : ℝ → ℂ) (T : ℝ) : Prop :=
  ∀ y, (∫ t, phase (t*y) ∂ν) = Φ (-T*y)

theorem int_unit (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    Integrable (fun t ↦ phase (t*y)) ν := by
  apply Integrable.of_bound
    ((show Continuous (fun t : ℝ ↦ phase (t*y)) by unfold phase; fun_prop).aestronglyMeasurable) 1
  exact Eventually.of_forall fun _ ↦ le_of_eq (phase_norm _)

theorem int_power (s : Shape) (a : ArrayRows) (r k q : ℕ) (x : ℤ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun t ↦ ‖s.F a q x t r‖ ^ k) ν := by
  refine Integrable.of_bound ((s.continuous_F a r q x).norm.pow k).aestronglyMeasurable
    ((∑ n ∈ s.denominators q r, ∑ u ∈ s.primitive n, ‖a n u‖)^k)
      (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (s.F_bound a r q x t) k

theorem Characters.integrate (h : Characters ν Φ T)
    (ha : s.Rows a) (q : ℕ) (x : ℤ) (k : ℕ) :
    (↑(∫ t, ‖s.F a q x t 1‖ ^ (2*k) ∂ν) : ℂ) =
      ∑ p ∈ s.lists (s.hulls (doubled a k)),
        rowsWeight (doubled a k) p * (modular q x p * Φ (-T*s.y p)) := by
  rw [← integral_complex_ofReal]
  simp_rw [even_expand ha]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, h _]
  intro p _
  exact ((int_unit ν (s.y p)).const_mul _).const_mul _

theorem modular_sum (q : ℕ) (p : Fin k → ℕ × ℤ) :
    (∑ x ∈ residues q, modular q x p) / (q:ℂ) =
      if (denProduct p).Coprime q then nonzeroMean p q else 0 := by
  simp only [nonzeroMean,modular,sum_ite_irrel,sum_const_zero]
  split <;> simp

theorem Characters.residues_sum (h : Characters ν Φ T)
    (ha : s.Rows a) (q k : ℕ) :
    (↑(∫ t, s.residueSum a 1 (2*k) q t ∂ν) : ℂ) / q =
      ∑ p ∈ s.lists (s.hulls (doubled a k)),
        rowsWeight (doubled a k) p * Φ (-T*s.y p) *
          (if (denProduct p).Coprime q then nonzeroMean p q else 0) := by
  unfold residueSum
  rw [integral_finsetSum _ (fun x _ ↦ s.int_power a 1 (2*k) q x ν)]
  simp only [Complex.ofReal_sum,h.integrate ha]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← modular_sum,← mul_sum,← sum_mul]
  ring

end Shape

end
end
end Axes
