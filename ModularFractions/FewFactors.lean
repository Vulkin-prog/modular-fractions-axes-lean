module

public import ModularFractions.PrimeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Least prime factor cutoffs, with equality at the upper endpoint -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

theorem power_le_prod (S : List ℕ) (h : ∀ i ∈ S, p ≤ i) : p^S.length ≤ S.prod := by
  induction S with
  | nil => simp
  | cons i S ih =>
    rw [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h i List.mem_cons_self) (ih fun _ hi ↦ h _ (List.mem_cons_of_mem _ hi))

theorem min_power (hn : 1 < n) :
    n.minFac^n.primeFactorsList.length ≤ n := by
  refine le_trans (power_le_prod n.primeFactorsList ?_) (Nat.prod_primeFactorsList (by omega)).le
  intro i hi
  obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (show n ≠ 0 by omega)).mp hi
  exact Nat.minFac_le_of_dvd hp.two_le hd

theorem few_factors (hd : 0 < d) (hn : 1 < n) (hv : (n:ℝ) ≤ X)
    (hc : X^(1/(d:ℝ)) ≤ n.minFac) :
    n.primeFactorsList.length < d ∨ (n:ℝ) = X ∧ n = n.minFac^d ∧ n.primeFactorsList.length = d := by
  rcases lt_or_ge n.primeFactorsList.length d with h|h
  · exact Or.inl h
  have hp := Nat.minFac_prime hn.ne'
  have ht := Nat.pow_le_pow_right hp.pos h
  have hx := (Nat.cast_nonneg n (α := ℝ)).trans hv
  have he : X ≤ (n.minFac:ℝ)^d :=
    (Bilinear.power_root hx hd).symm.le.trans (pow_le_pow_left₀ (by positivity) hc d)
  have he' : n ≤ n.minFac^d := by exact_mod_cast hv.trans he
  refine .inr ⟨le_antisymm hv (he.trans ?_),le_antisymm he' (ht.trans (min_power hn)),
    le_antisymm ?_ h⟩
  · exact_mod_cast ht.trans (min_power hn)
  exact (pow_le_pow_iff_right₀ hp.one_lt).mp ((min_power hn).trans he')

theorem possible_cube {I : Set ℝ} (hi : Rosser.Interval X u v I)
    (hn : n ∈ Rosser.rough q r I (X^(1/(3:ℝ)))) :
    n.primeFactorsList.length ≤ 2 ∨ (n:ℝ) = X ∧ n = n.minFac^3 := by
  have hc : X^(1/((3:ℕ):ℝ)) ≤ (n.minFac:ℝ) := by simpa using hn.2.2.2
  rcases few_factors (by decide : 0 < 3) hn.1 ((hi.outside hn.2.1).2.trans hi.stop) hc with h|h
  · exact .inl (by omega)
  exact .inr ⟨h.1,h.2.1⟩

end BrunTitchmarsh

end
end
end Axes
