module

public import ModularFractions.RunOrder
public import ModularFractions.SplitTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fixed separation cost for the entire small-prime suffix -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

open Separation
variable {U V : ℕ → List ℕ} {a₁ b₁ F G : ℕ → ℝ} {Z : ℕ → ℕ → ℝ}

theorem easy_scale (F : ℕ → ℝ) (y : ℝ) (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) :
    Easy 1 (fun m n ↦ F m < y/(a₁ m * b₁ n)) := by
  refine (Separation.compare (fun m ↦ F m*a₁ m) (fun n ↦ y/b₁ n)).congr ?_
  intro m n
  rw [lt_div_iff₀ (hb n),lt_div_iff₀ (mul_pos (ha m) (hb n)),mul_assoc]

theorem easy_block (F G : ℕ → ℝ) (y : ℝ) (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i)
    (hf : ∀ i, 0 ≤ F i) (hy : 0 < y) :
    Easy 4 (fun m n ↦ F m * G n < y/(a₁ m * b₁ n)) := by
  refine ((left fun m ↦ F m = 0).or
    (Separation.reverse (fun m ↦ y/(F m*a₁ m)) (fun n ↦ G n*b₁ n))).congr ?_
  intro m n
  rw [lt_div_iff₀ (mul_pos (ha m) (hb n))]
  rcases (hf m).eq_or_lt with h|h
  · simp [← h,hy]
  rw [or_iff_right h.ne',lt_div_iff₀ (mul_pos h (ha m))]
  ring_nf

theorem easy_peak (U V : ℕ → List ℕ) (low : Bool)
    (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) (hy : 0 < y) :
    Easy 12 (fun m n ↦ threshold low (U m ++ V n) < y/(a₁ m * b₁ n)) := by
  have step (b : Bool) :=
    (left fun m ↦ switch low (U m) = b).and
      (easy_block (fun m ↦ ((U m).prod:ℝ)) (fun n ↦ threshold b (V n))
        y ha hb (by intro; positivity) hy)
  refine ((easy_scale (fun m ↦ threshold low (U m)) y ha hb).and
    ((step true).or (step false))).congr ?_
  intro m n
  rw [threshold_append,max_lt_iff]
  cases switch low (U m) <;> simp

theorem easy_good (U V : ℕ → List ℕ) (low : Bool) (hz : Cut Z)
    (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) (hy : 0 < y) :
    Easy 27 (fun m n ↦ Good low (y/(a₁ m*b₁ n)) (Z m n) (U m ++ V n)) :=
  ((easy_order U V).and ((easy_upper U V hz).and (easy_peak U V low ha hb hy))).congr
    fun m n ↦ (good_threshold (div_pos hy (mul_pos (ha m) (hb n)))).symm

theorem easy_fits (U V : ℕ → List ℕ) (F : ℕ → ℝ) :
    Easy 4 (fun m n ↦ Fits (F m) (U m) (V n) ∧ 0 < (U m).prod) := by
  refine ((left fun m ↦ (U m).prod ≤ F m ∧ 0 < (U m).prod).and
    ((right fun n ↦ V n = []).or
      (Separation.compare (fun m ↦ F m/(U m).prod) (fun n ↦ first (V n))))).congr ?_
  intro m n
  by_cases hp : 0 < (U m).prod
  · simp only [Fits,hp,and_true,div_lt_iff₀ (by positivity : 0 < ((U m).prod:ℝ)),
      mul_comm (first (V n):ℝ)]
  simp [hp]

theorem easy_nil (U V : ℕ → List ℕ) (low : Bool) (hz : Cut Z) (T : ℝ)
    (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) (hy : 0 < y) (hf : ∀ i, 1 ≤ F i) :
    Easy 31 (fun m n ↦ Valid low (y/(a₁ m*b₁ n)) (Z m n) T (F m) [] (U m) (V n)) := by
  refine ((easy_good U V low hz ha hb hy).and
    (((left fun m ↦ Small T (U m)).and (right fun n ↦ Small T (V n))).and
      (easy_fits U V F))).congr ?_
  intro m n
  rw [valid_nil (hf m),small_append]
  exact and_congr_right fun h ↦ by
    simp [((order_append.mp h.ordered).1).positive]

end Rosser

end
end
end Axes
