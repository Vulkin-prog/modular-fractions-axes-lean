module

public import ModularFractions.RowActions
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Even powers as a single unrestricted list sum -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {a : ArrayRows} {n : ℕ}
    {b : Fin k → ArrayRows} {q : ℕ} {x : ℤ} {t w : ℝ}

def doubled (a : ArrayRows) (k : ℕ) (i : Fin (2*k)) : ArrayRows :=
  if i.val < k then a else reflect a

theorem Rows.doubled (h : s.Rows a) (k : ℕ) (i : Fin (2*k)) :
    s.Rows (Shape.doubled a k i) := by
  unfold Shape.doubled
  split
  · exact h
  · exact h.reflect_rows

theorem even_product (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r k : ℕ) :
    (↑(‖s.F a q x t r‖ ^ (2*k)) : ℂ) =
      ∏ i : Fin (2*k), s.F (doubled a k i) q x t r := by
  unfold doubled
  rw [two_mul, Fin.prod_univ_add]
  simp only [Fin.val_castAdd,Fin.is_lt,ite_true,Fin.val_natAdd,not_lt.mpr
    (Nat.le_add_right _ _),ite_false,prod_const,card_univ,Fintype.card_fin,F_reflect]
  rw [← mul_pow,Complex.mul_conj',← two_mul,pow_mul,Complex.ofReal_pow,Complex.ofReal_pow]

theorem even_expand (ha : s.Rows a) (q : ℕ) (x : ℤ) (t : ℝ) (k : ℕ) :
    (↑(‖s.F a q x t 1‖ ^ (2*k)) : ℂ) =
      ∑ p ∈ s.lists (s.hulls (doubled a k)),
        rowsWeight (doubled a k) p * (modular q x p * phase (t*s.y p)) := by
  rw [even_product]
  have h := power_expansion (ha.doubled k) (fun _ _ ↦ 1) q x t
  have hu (b : ArrayRows) : twist b (fun _ ↦ 1) = b := by
    funext n i
    exact one_mul _
  simp only [hu,one_mul,prod_const_one] at h
  exact h

end Shape

end
end
end Axes
