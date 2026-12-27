module

public import ModularFractions.RankOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closure of comparisons under Boolean operations with a logarithmic cost -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Separation

variable {I J : Finset ℕ} {C D H X Y : ℝ} {a b k i j m n d e : ℕ}
    {f g : ℕ → ℕ → ℂ} {P Q : ℕ → ℕ → Prop}

def baseCost (X : ℝ) := 2+2*log X

theorem cost_two (hx : 1 ≤ X) : 2 ≤ baseCost X := by
  unfold baseCost
  linarith [log_nonneg hx]

theorem cost_one (hx : 1 ≤ X) : 1 ≤ baseCost X := (by norm_num : (1:ℝ) ≤ 2).trans (cost_two hx)

def Easy (d : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ (I J : Finset ℕ) (X : ℝ), 1 ≤ X → (I.card:ℝ) ≤ X → (J.card:ℝ) ≤ X →
    Rep I J (baseCost X ^ d) (fun m n ↦ bit (P m n))

theorem Easy.weaken (h : Easy d P) (he : d ≤ e) : Easy e P :=
  fun _ _ _ hx hi hj ↦ (h _ _ _ hx hi hj).mono (pow_le_pow_right₀ (cost_one hx) he)

theorem Easy.congr (h : Easy d P) (he : ∀ m n, P m n ↔ Q m n) : Easy d Q :=
  fun _ _ _ hx hi hj ↦ (h _ _ _ hx hi hj).congr fun m _ n _ ↦ congrArg bit (propext (he m n))

theorem Easy.swap (h : Easy d P) : Easy d (fun m n ↦ P n m) :=
  fun _ _ _ hx hi hj ↦ (h _ _ _ hx hj hi).transpose

theorem left (u : ℕ → Prop) : Easy 0 (fun m _ ↦ u m) := by
  intro I J X _ _ _
  rw [pow_zero]
  exact (Rep.atom I J (a := fun m ↦ bit (u m)) (b := fun _ ↦ 1)
    (fun _ ↦ bit_norm _) (by simp)).congr (by simp)

theorem right (v : ℕ → Prop) : Easy 0 (fun _ n ↦ v n) := (left v).swap

theorem compare (u v : ℕ → ℝ) : Easy 1 (fun m n ↦ u m < v n) := by
  intro I J X hx _ hj
  rw [pow_one]
  exact (compare_real hx hj I u v).mono (by unfold baseCost; linarith)

theorem reverse (u v : ℕ → ℝ) : Easy 1 (fun m n ↦ v n < u m) := (compare v u).swap

theorem Easy.and (h : Easy d P) (g : Easy e Q) : Easy (d+e) (fun m n ↦ P m n ∧ Q m n) := by
  intro I J X hx hi hj
  rw [pow_add]
  exact ((h _ _ _ hx hi hj).mul (g _ _ _ hx hi hj)).congr (fun _ _ _ _ ↦ (bit_and _ _).symm)

theorem Easy.neg (h : Easy d P) : Easy (d+1) (fun m n ↦ ¬P m n) := by
  intro I J X hx hi hj
  have he : Rep I J 1 (fun _ _ ↦ 1) := by
    simpa using left (fun _ ↦ True) _ _ _ hx hi hj
  refine ((he.add (h _ _ _ hx hi hj).neg).congr (fun m _ n _ ↦ (bit_neg (P m n)).symm)).mono ?_
  rw [pow_succ]
  nlinarith [cost_two hx,one_le_pow₀ (cost_one hx) (n := d)]

theorem Easy.or (h : Easy d P) (g : Easy e Q) :
    Easy (d+1+(e+1)+1) (fun m n ↦ P m n ∨ Q m n) :=
  (h.neg.and g.neg).neg.congr fun _ _ ↦ by tauto

theorem compare_le (u v : ℕ → ℝ) : Easy 2 (fun m n ↦ u m ≤ v n) :=
  (reverse u v).neg.congr fun _ _ ↦ not_lt

theorem reverse_le (u v : ℕ → ℝ) : Easy 2 (fun m n ↦ v n ≤ u m) :=
  (compare_le v u).swap

end Separation

end
end
end Axes
