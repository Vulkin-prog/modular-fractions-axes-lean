module

public import ModularFractions.ListPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conjugation with a sign change and scalar normalisation of each row -/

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

open scoped ComplexConjugate

def reflect (a : ArrayRows) : ArrayRows := fun n i ↦ conj (a n (-i))

theorem Rows.reflect_rows (h : s.Rows a) : s.Rows (reflect a) := by
  intro n hn
  have ha := h n hn
  constructor
  · intro m S
    let shift : ℤ → ℤ := fun i ↦ -i-1
    have hu : Set.InjOn shift S := by
      intro i _ j _ he
      simp [shift] at he
      exact he
    have hh := ha.variation (-m) (S.image shift)
    rw [sum_image hu] at hh
    simp only [reflect,Complex.norm_conj,← map_sub]
    refine le_trans (le_of_eq ?_) hh
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev]
    simp [shift, sub_eq_add_neg, add_comm]
  · intro i j hi hj
    have he := ha.diameter (-j) (-i) (fun hz ↦ hj (by simp [reflect,hz]))
      (fun hz ↦ hi (by simp [reflect,hz]))
    rw [Int.cast_neg,Int.cast_neg,neg_sub_neg] at he
    exact he
  · intro i hi
    have he := ha.support (-i) (fun hz ↦ hi (by simp [reflect,hz]))
    simpa using he

theorem Rows.twist_rows (h : s.Rows a) {f : ℕ → ℂ}
    (hf : ∀ n ∈ dyad s.N, ‖f n‖ ≤ 1) : s.Rows (twist a f) := by
  intro n hn
  have ha := h n hn
  constructor
  · intro m S
    simp only [twist,← mul_sub,norm_mul,← mul_sum,← mul_add]
    exact (mul_le_of_le_one_left (by positivity) (hf n hn)).trans (ha.variation m S)
  · intro i j hi hj
    exact ha.diameter _ _ (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  · intro i hi
    exact ha.support _ (right_ne_zero_of_mul hi)

theorem primitive_neg (s : Shape) (n : ℕ) {i : ℤ} :
    -i ∈ s.primitive n ↔ i ∈ s.primitive n := by
  simp [primitive,mem_filter,mem_box]

theorem term_reflect (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) :
    s.term (reflect a) q x t n = conj (s.term a q x t n) := by
  rw [term,term,wave,wave,map_sum]
  refine sum_bij' (fun i _ ↦ -i) (fun i _ ↦ -i)
    (fun i hi ↦ (s.primitive_neg n).mpr hi) (fun i hi ↦ (s.primitive_neg n).mpr hi)
    (fun i _ ↦ neg_neg _) (fun i _ ↦ neg_neg _) ?_
  intro i _
  simp [reflect,neg_mul]

theorem F_reflect (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :
    s.F (reflect a) q x t r = conj (s.F a q x t r) := by
  simp only [F,term_reflect,map_sum]

theorem F_const (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) (z : ℂ) :
    s.F (twist a (fun _ ↦ z)) q x t r = z * s.F a q x t r := by
  simp only [F,term,wave,twist,mul_sum,mul_assoc]

end Shape

end
end
end Axes
