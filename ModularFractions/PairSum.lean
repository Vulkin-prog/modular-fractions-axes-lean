module

public import ModularFractions.PairRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact removal of the shared denominators at each frequency -/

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

def independentSum (s : Shape) (b : Fin k → ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) :=
  ∑ p ∈ s.lists (s.hulls b),
    if PairwiseUnit (fun i ↦ (p i).1) then rowsWeight b p * (modular q x p * phase (t*s.y p))
    else 0

theorem independent_eq (hb : ∀ i, s.Rows (b i)) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.independentSum b q x t = ∑ z ∈ assignments (Fin k) s.labels,
      Graph.coeff z * s.joint b q x t z := by
  simp only [joint_expansion hb,mul_sum,independentSum]
  rw [sum_comm (s := assignments _ _)]
  refine sum_congr rfl fun p hp ↦ ?_
  have h : ∀ i, (p i).1 ∈ dyad s.N := fun i ↦ (mem_lists.mp hp i).1
  have he := sieve (n := fun i ↦ (p i).1) (fun i ↦ den_pos (h i))
    (fun i ↦ upper_label (h i))
  simp only [← mul_assoc,← sum_mul,labels,he,ite_mul,one_mul,zero_mul]

def discrepancy (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (k : ℕ) :=
  (↑(‖s.F a q x t 1‖^(2*k)) : ℂ) - s.independentSum (doubled a k) q x t

theorem discrepancy_eq (ha : s.Rows a) (q : ℕ) (x : ℤ) (t : ℝ) (k : ℕ) :
    s.discrepancy a q x t k = -(∑ z ∈ (assignments (Fin (2*k)) s.labels).erase 1,
      Graph.coeff z * s.joint (doubled a k) q x t z) := by
  rw [discrepancy,independent_eq (ha.doubled k),
    ← add_sum_erase _ _ (one_mem _ s.one_label),coeff_one,one_mul,even_product]
  have he : s.joint (doubled a k) q x t 1 = ∏ i, s.F (doubled a k i) q x t 1 := by
    simp only [joint,common_one]
  rw [he,sub_add_cancel_left]

theorem discrepancy_bound (ha : s.Rows a) (q : ℕ) (x : ℤ) (t : ℝ) (k : ℕ) :
    ‖s.discrepancy a q x t k‖ ≤ ∑ z ∈ (assignments (Fin (2*k)) s.labels).erase 1,
      ∏ i, ‖s.F a q x t (common z i)‖ := by
  rw [discrepancy_eq ha,norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (coeff_norm z)).trans_eq ?_
  simp only [joint,norm_prod,F_doubled_norm]

end Shape

end
end
end Axes
