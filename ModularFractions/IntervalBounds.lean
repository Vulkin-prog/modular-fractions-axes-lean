module

public import ModularFractions.IntervalSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper and lower bounds with the true signed errors at both endpoints -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

open Filter
open scoped Topology
variable {k d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ : ℝ} {low : Bool}

open Bilinear Axes.Tree ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def sift (q r : ℕ) (u v z : ℝ) :=
  (terms q r u v).filter fun n ↦ ∀ p ∈ primesLTk q z, ¬p ∣ n

theorem sift_count (q r : ℕ) (u v z : ℝ) :
    siftedCount q (data q r u v) z = (sift q r u v z).card := by
  rw [siftedCount,data_count,sift]
  simp only [Int.natCast_dvd_natCast]

theorem signed_upper (hu : 0 ≤ u) (hv : u ≤ v) (hy : 0 ≤ y) (q r : ℕ) (z : ℝ) :
    ((sift q r u v z).card:ℝ) ≤
      (v-u)/q * rosserMainK q false y z + (error false y z q r v - error false y z q r u) := by
  rw [← signed_sum hu hv,← sift_count]
  have h := lemma1_upper (rosserTrunc y) q (primesLT z).card (data q r u v) z
  rw [truncSet_rosserTrunc_of_card_le hy q false (by omega)] at h
  have he := (Int.cast_le (R := ℝ)).mpr h
  push_cast at he
  exact he

theorem signed_lower (hu : 0 ≤ u) (hv : u ≤ v) (hy : 0 ≤ y) (q r : ℕ) (z : ℝ) :
    (v-u)/q * rosserMainK q true y z + (error true y z q r v - error true y z q r u) ≤
      ((sift q r u v z).card:ℝ) := by
  rw [← signed_sum hu hv,← sift_count]
  have h := lemma1_lower (rosserTrunc y) q (r := (primesLT z).card+1) (by omega) (data q r u v) z
  rw [truncSet_rosserTrunc_of_card_le hy q true (by omega)] at h
  have he := (Int.cast_le (R := ℝ)).mpr h
  push_cast at he
  exact he

def mass (X : ℝ) (q : ℕ) (u v : ℝ) : ℝ := (v-u) / (q.totient * log X)

theorem mass_nn (hx : 1 ≤ X) (hv : u ≤ v) (q : ℕ) : 0 ≤ mass X q u v :=
  div_nonneg (sub_nonneg.mpr hv) (mul_nonneg (by positivity) (log_nonneg hx))

theorem main_eq (hx : 1 < X) (hq : 0 < q) (u v : ℝ) (low : Bool) (y z : ℝ) :
    (v-u)/q * rosserMainK q low y z = normalized q low X y z * mass X q u v := by
  have ht := Nat.totient_pos.mpr hq
  have hl := log_pos hx
  unfold normalized mass
  field_simp

theorem upper_sift (hx : 1 < X) (hq : 0 < q) (hu : 0 ≤ u) (hv : u ≤ v)
    (hy : 0 ≤ y) (hc : normalized q false X y z ≤ C)
    (h₁ : |error false y z q r u| ≤ B) (h₂ : |error false y z q r v| ≤ B) :
    ((sift q r u v z).card:ℝ) ≤ C * mass X q u v + 2*B := by
  refine (signed_upper hu hv hy q r z).trans ?_
  rw [main_eq hx hq]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (mass_nn hx.le hv q))
    (by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2])

theorem lower_sift (hx : 1 < X) (hq : 0 < q) (hu : 0 ≤ u) (hv : u ≤ v)
    (hy : 0 ≤ y) (hc : C ≤ normalized q true X y z)
    (h₁ : |error true y z q r u| ≤ B) (h₂ : |error true y z q r v| ≤ B) :
    C * mass X q u v - 2*B ≤ ((sift q r u v z).card:ℝ) := by
  refine le_trans ?_ (signed_lower hu hv hy q r z)
  rw [main_eq hx hq,sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (mass_nn hx.le hv q))
    (by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1])

end Rosser

end
end
end Axes
