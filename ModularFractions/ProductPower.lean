module

public import ModularFractions.ScalePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the entire product by lower even powers, including the second moment -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {a : ArrayRows} {f : Fin k → ℕ → ℂ} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

theorem power_sum_control (hk : 0 < k) {a : Fin (2*k) → ℝ}
    (hn : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ B) :
    ∏ i, a i ≤ B^2 * ∑ i, (a i)^(2*(k-1)) := by
  obtain ⟨i,hi,hu⟩ := exists_max_image univ a ⟨⟨0,by omega⟩,mem_univ _⟩
  have hh := hn i
  calc
    ∏ j, a j ≤ ∏ _j : Fin (2*k), a i := prod_le_prod₀ (fun j _ ↦ hn j) hu
    _ = a i ^ 2 * a i ^ (2*(k-1)) := by
      rw [prod_const,card_univ,Fintype.card_fin, ← pow_add,show 2+2*(k-1)=2*k by omega]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hh (h i) _) (single_le_sum
      (f := fun j ↦ a j ^ (2*(k-1))) (fun j _ ↦ pow_nonneg (hn j) _) hi)
      (by positivity) (sq_nonneg _)

theorem decay_two (u : ℝ) (j : ℕ) :
    decay (j+2) u * (1+|u|)^2 = decay j u := by
  have hp : 0 < 1+|u| := by positivity
  rw [decay,decay,pow_add]
  field_simp

theorem weighted_product (hk : 0 < k) (a : Fin (2*k) → ℂ) (j : ℕ) (u R : ℝ)
    (h : ∀ i, ‖a i‖ ≤ R * (1+|u|)) :
    decay (j+2) u * ‖∏ i, a i‖ ≤
      R^2 * ∑ i, decay j u * ‖a i‖ ^ (2*(k-1)) := by
  rw [norm_prod, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (power_sum_control hk (fun i ↦ norm_nonneg _) h)
    (decay_pos _ _).le).trans_eq ?_
  rw [mul_pow,← decay_two u j]
  ring

def singleMass (s : Shape) (a : ArrayRows) (q : ℕ) :=
  ∑ n ∈ s.denominators q 1, ∑ i ∈ s.primitive n, ‖a n i‖

theorem power_integrable (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ)
    (S : ℝ) (k : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    Integrable fun u ↦ decay j u * ‖s.F a q x (S*u) 1‖^k := by
  have hc : Continuous (fun u ↦ ‖s.F a q x (S*u) 1‖^k) :=
    ((s.continuous_F a 1 q x).comp (continuous_const.mul continuous_id)).norm.pow _
  refine ((decay_int hj).mul_const (s.singleMass a q ^ k)).mono'
    ((decay_cont j).mul hc).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (mul_nonneg (decay_pos _ _).le (by positivity))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (s.F_bound a 1 q x (S*u)) k) (decay_pos _ _).le

end Shape

end
end
end Axes
