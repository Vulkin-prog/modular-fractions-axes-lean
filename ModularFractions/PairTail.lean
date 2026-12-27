module

public import ModularFractions.PairSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A pointwise bound on the signed discrepancy, before integration -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open Graph

variable {k j n r p₀ : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {a : ArrayRows} {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q t : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℕ} {x : ℤ}

def squareSum (s : Shape) (a : ArrayRows) (m : ℕ) (I : Finset ℕ)
    (q : ℕ) (x : ℤ) (t : ℝ) :=
  ∑ r ∈ I, tau r^(m-1) * ‖s.F a q x t r‖^2

theorem squareSum_nn (s : Shape) (a : ArrayRows) (m : ℕ) (I : Finset ℕ)
    (q : ℕ) (x : ℤ) (t : ℝ) : 0 ≤ s.squareSum a m I q x t :=
  sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg (tau_nonneg r) _) (sq_nonneg _)

theorem discrepancy_tail (ha : s.Rows a) (hr : s.RoughRows p₀ a)
    (q : ℕ) (x : ℤ) (t : ℝ) (k : ℕ) :
    ‖s.discrepancy a q x t k‖ ≤ (2*k:ℕ) *
      (√(s.squareSum a (2*k) (s.labels.filter (fun r ↦ p₀ < r)) q x t) *
        √(s.squareSum a (2*k) s.labels q x t) ^ (2*k-1)) := by
  let f (r : ℕ) := ‖s.F a q x t r‖
  let g (r : ℕ) := if p₀ < r then f r else 0
  have hn (r) : 0 ≤ f r := norm_nonneg _
  have hn' (r) : 0 ≤ g r := by unfold g; split <;> simp [hn]
  have hu (r : ℕ) (h : s.ceiling < r) : f r = 0 := by
    rw [show f r = ‖s.F a q x t r‖ from rfl, F_above _ _ _ _ _ h,norm_zero]
  have hv (r : ℕ) (h : s.ceiling < r) : g r = 0 := by simp [g,hu _ h]
  have hh (r) (h : r ≠ 1) : f r ≤ g r := by
    unfold g
    split
    · exact le_rfl
    next he =>
      simp [f,F_sieved hr q x t h (not_lt.mp he)]
  have he := marked_contraction (Fin (2*k)) (T := s.labels)
    (fun _ h ↦ label_pos h) hn hn' hh hu hv
  rw [Fintype.card_fin] at he
  refine (discrepancy_bound ha q x t k).trans (he.trans_eq ?_)
  have hg : Graph.square (2*k) s.ceiling g =
      s.squareSum a (2*k) (s.labels.filter (fun r ↦ p₀ < r)) q x t := by
    simp only [Graph.square, squareSum,labels,sum_filter,g,f,ite_pow,zero_pow
      (by decide : 2 ≠ 0),mul_ite,mul_zero]
  rw [Graph.length,hg]
  exact rfl

end Shape

end
end
end Axes
