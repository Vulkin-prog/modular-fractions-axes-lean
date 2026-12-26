module

public import ModularFractions.PowerChange
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Positivity

/-! # Even moments for arbitrary positive finite frequency measures

For a fixed Q and T the weights include the 1/q factor, and the
finite real measure includes the normalization 1/T. Shortening
only changes the rows and their shape. The averaging data stay fixed.
-/

namespace Axes
open Finset MeasureTheory PrimeVariance Filter

@[expose] public section
noncomputable section

structure Average where
  moduli : Finset ℕ
  positive : ∀ q ∈ moduli, 0 < q
  weight : ℕ → ℝ
  nonneg : ∀ q ∈ moduli, 0 ≤ weight q
  ν : Measure ℝ
  finite : IsFiniteMeasure ν

attribute [instance] Average.finite

def Shape.moment (s : Shape) (M : Average) (a : ArrayRows) (r j : ℕ) :=
  ∑ q ∈ M.moduli, M.weight q * ∫ t : ℝ, s.residueSum a r j q t ∂M.ν

namespace Shape

variable (s : Shape) (a : ArrayRows) (r : ℕ)

theorem moment_nonneg (M : Average) (j : ℕ) : 0 ≤ s.moment M a r j :=
  sum_nonneg fun q hq ↦ mul_nonneg (M.nonneg q hq)
    (integral_nonneg (s.residueSum_nonneg a r j q))

theorem continuous_F (q : ℕ) (x : ℤ) : Continuous (fun t ↦ s.F a q x t r) := by
  unfold F term freq frequency theta wave phase
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  fun_prop

theorem F_bound (q : ℕ) (x : ℤ) (t : ℝ) :
    ‖s.F a q x t r‖ ≤ ∑ n ∈ s.denominators q r, ∑ i ∈ s.primitive n, ‖a n i‖ := by
  unfold F term wave
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun _ _ ↦ by rw [norm_mul,phase_norm,mul_one]

theorem integrable_residueSum (ν : Measure ℝ) [IsFiniteMeasure ν] (j q : ℕ) :
    Integrable (s.residueSum a r j q) ν := by
  unfold residueSum
  refine integrable_finsetSum _ fun i _ ↦ ?_
  refine Integrable.of_bound ((s.continuous_F a r q i).norm.pow j).aestronglyMeasurable
    ((∑ n ∈ s.denominators q r, ∑ u ∈ s.primitive n, ‖a n u‖)^j) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (s.F_bound a r q i t) j

end Shape

namespace Short

variable {s : Shape} {r : ℕ} {a : ArrayRows}

theorem moment_step (h : Short s r) (ha : s.Rows a) (M : Average) (j : ℕ) :
    s.moment M a r (j+1) ≤ tau r ^ j * ∑ f ∈ r.divisors,
      (h.shape f).moment M (restrictRows r f a) 1 (j+1) := by
  unfold Shape.moment
  rw [sum_comm (s := r.divisors),mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [← mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (M.nonneg q hq)
  have he (f : ℕ) (_ : f ∈ r.divisors) :=
    (h.shape f).integrable_residueSum (restrictRows r f a) 1 M.ν (j+1) q
  rw [← integral_finsetSum _ he, ← integral_const_mul]
  exact integral_mono (s.integrable_residueSum a r M.ν (j+1) q)
    ((integrable_finsetSum _ he).const_mul _) (fun t ↦ h.residue_power ha (M.positive q hq) t j)

end Short

end
end
end Axes
