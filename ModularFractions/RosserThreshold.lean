module

public import ModularFractions.SmallPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compressing all Rosser inequalities within a run into one real comparison -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

def switch : Bool → List ℕ → Bool
  | low,[] => low
  | low,_::s => switch (!low) s

def threshold : Bool → List ℕ → ℝ
  | _,[] => 0
  | low,p::s => max (if low then 0 else (p:ℝ)^3) ((p:ℝ)*threshold (!low) s)

theorem threshold_nn (low : Bool) (s : List ℕ) : 0 ≤ threshold low s := by
  cases s with
  | nil => exact le_rfl
  | cons p s =>
    rw [threshold]
    apply le_max_of_le_left
    split <;> positivity

theorem threshold_append (low : Bool) (u v : List ℕ) :
    threshold low (u ++ v) = max (threshold low u) ((u.prod:ℝ)*threshold (switch low u) v) := by
  induction u generalizing low with
  | nil =>
    simp only [List.nil_append,threshold,List.prod_nil,Nat.cast_one,one_mul,switch]
    exact (max_eq_right (threshold_nn ..)).symm
  | cons p u ih =>
    rw [List.cons_append,threshold,threshold,ih,List.prod_cons,
      Nat.cast_mul,switch,mul_max_of_nonneg _ _ (by positivity),← max_assoc,mul_assoc]

theorem threshold_cons (hy : 0 < y) (hp : 0 < p) :
    threshold low (p::s) < y ↔
      (low = true ∨ (p:ℝ)^3 < y) ∧ threshold (!low) s < y/p := by
  rw [threshold,max_lt_iff,lt_div_iff₀ (by positivity),mul_comm (p:ℝ)]
  cases low <;> simp [hy]

theorem ordered_cons : Ordered (p::s) ↔
    p.Prime ∧ Ordered s ∧ (∀ i ∈ s, (i:ℝ) < p) := by
  constructor
  · intro h
    exact ⟨h.primes p List.mem_cons_self,h.sub (List.sublist_cons_of_sublist p (.refl s)),
      fun i hi ↦ by exact_mod_cast (List.pairwise_cons.mp h.decreasing).1 i hi⟩
  rintro ⟨hp,hs,hh⟩
  refine ⟨?_,List.pairwise_cons.mpr ⟨fun i hi ↦ by exact_mod_cast hh i hi,hs.decreasing⟩⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact hp
  exact hs.primes _ hi

theorem good_threshold (hy : 0 < y) :
    Good low y z s ↔ Ordered s ∧ (∀ i ∈ s, (i:ℝ) < z) ∧ threshold low s < y := by
  induction s generalizing low y z with
  | nil =>
    have h : Ordered [] := by constructor <;> simp
    simp [Good,h,threshold,hy]
  | cons p s ih =>
    rw [good_cons,ordered_cons]
    by_cases hp : p.Prime
    · have hp' := hp.pos
      rw [ih (by positivity),threshold_cons hy hp']
      constructor
      · rintro ⟨⟨_,hz⟩,ht,⟨ho,hu,he⟩⟩
        refine ⟨⟨hp,ho,hu⟩,?_,ht,he⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact hz
        exact (hu i hi).trans hz
      rintro ⟨⟨_,ho,hu⟩,hz,ht,he⟩
      exact ⟨⟨hp,hz p List.mem_cons_self⟩,ht,ho,hu,he⟩
    simp [hp]

end Rosser

end
end
end Axes
