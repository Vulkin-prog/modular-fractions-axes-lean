module

public import ModularFractions.RunCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of the exact Rosser test with a logarithmic loss per large prime -/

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

theorem left_prime (P : ℕ → ℕ) (low : Bool) (hz : Cut Z)
    (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) (y : ℝ) :
    Easy 5 (fun m n ↦ P m ∈ rosserPrimes low (y/(a₁ m*b₁ n)) (Z m n)) := by
  refine (((left fun m ↦ (P m).Prime).and (hz.left (fun m ↦ P m))).and
    ((left fun _ ↦ low = true).or (easy_scale (fun m ↦ (P m:ℝ)^3) y ha hb))).congr ?_
  intro m n
  rw [mem_rosserPrimes,mem_primesLT]

theorem right_prime (P : ℕ → ℕ) (low : Bool) (hz : Cut Z)
    (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) (y : ℝ) :
    Easy 5 (fun m n ↦ P n ∈ rosserPrimes low (y/(a₁ m*b₁ n)) (Z m n)) := by
  have hc : Cut (fun m n ↦ Z n m) := ⟨fun f ↦ (hz.right f).swap,fun f ↦ (hz.left f).swap⟩
  exact (left_prime P low hc hb ha y).swap.congr fun m n ↦ by rw [mul_comm (b₁ n)]

theorem easy_valid (w : List Bool) (U V : ℕ → List ℕ) (low : Bool)
    (hz : Cut Z) (T : ℝ) (ha : ∀ i, 0 < a₁ i) (hb : ∀ i, 0 < b₁ i) (hy : 0 < y)
    (hf : ∀ i, 1 ≤ F i) :
    Easy (31+6*w.length)
      (fun m n ↦ Valid low (y/(a₁ m*b₁ n)) (Z m n) T (F m) w (U m) (V n)) := by
  induction w generalizing U V low Z a₁ b₁ F with
  | nil => exact easy_nil U V low hz T ha hb hy hf
  | cons c w ih =>
    rw [List.length_cons]
    cases c with
    | true =>
      let P := fun m ↦ first (U m)
      have recu := ih (fun m ↦ (U m).tail) V (!low) (cut_left fun m ↦ P m)
        (a₁ := fun m ↦ a₁ m * max 1 (P m:ℝ)) (F := fun m ↦ max 1 (F m/P m))
        (fun m ↦ mul_pos (ha m) (lt_max_of_lt_left zero_lt_one)) hb
        (fun m ↦ le_max_left ..)
      have test := (left_prime P low hz ha hb y).and
        ((left fun m ↦ T < (P m:ℝ)).and ((left fun m ↦ (P m:ℝ) ≤ F m).and recu))
      refine (test.weaken (by omega)).congr ?_
      intro m n
      rw [left_test]
      refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ and_congr_right fun hm ↦ ?_
      have pp := (mem_primesLT.mp (mem_rosserPrimes.mp hp).1).1
      have h₁ : 1 ≤ (P m:ℝ) := by exact_mod_cast pp.one_le
      have h₂ : 1 ≤ F m/P m := (one_le_div (by positivity)).mpr hm
      rw [max_eq_right h₁,max_eq_right h₂,div_div]
      dsimp only [P]
      ring_nf
    | false =>
      let P := fun n ↦ first (V n)
      have recu := ih U (fun n ↦ (V n).tail) (!low) (cut_right fun n ↦ P n)
        (b₁ := fun n ↦ b₁ n * max 1 (P n:ℝ)) ha
        (fun n ↦ mul_pos (hb n) (lt_max_of_lt_left zero_lt_one)) hf
      have test := (right_prime P low hz ha hb y).and
        ((right fun n ↦ T < (P n:ℝ)).and ((Separation.compare F (fun n ↦ P n)).and recu))
      refine (test.weaken (by omega)).congr ?_
      intro m n
      rw [right_test]
      refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      have pp := (mem_primesLT.mp (mem_rosserPrimes.mp hp).1).1
      have h₁ : 1 ≤ (P n:ℝ) := by exact_mod_cast pp.one_le
      rw [max_eq_right h₁,div_div]
      dsimp only [P]
      ring_nf

theorem word_cost (w : List Bool) (low : Bool) (z T : ℝ) (hy : 0 < y) (hm : 1 ≤ M) :
    Easy (31+6*w.length)
      (fun m n ↦ Valid low y z T M w (code m) (code n)) := by
  simpa using easy_valid w code code low (cut_left fun _ ↦ z) T
    (a₁ := fun _ ↦ 1) (b₁ := fun _ ↦ 1) (F := fun _ ↦ M)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hy (fun _ ↦ hm)

end Rosser

end
end
end Axes
