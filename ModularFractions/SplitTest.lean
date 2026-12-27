module

public import ModularFractions.PrimeSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading the two prime lists from a prescribed sequence of choices -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

def Valid (low : Bool) (y z T M : ℝ) (w : List Bool) (u v : List ℕ) :=
  ∃ s, Good low y z s ∧ scatter T M s = ⟨w,u,v⟩

theorem valid_nil (hm : 1 ≤ M) :
    Valid low y z T M [] u v ↔ Good low y z (u ++ v) ∧ Small T (u ++ v) ∧ Fits M u v := by
  constructor
  · rintro ⟨s,hs,he⟩
    have hc := (scatter_empty hs.ordered M T).mp (by rw [he])
    rw [scatter_small hc,Split.stop,Split.mk.injEq] at he
    rw [← he.2.1,← he.2.2,chop_append]
    exact ⟨hs,hc,chop_fits hs.ordered hm⟩
  rintro ⟨h,hc,hf⟩
  exact ⟨u++v,h,by rw [scatter_small hc,Split.stop,chop_of_fits h.ordered hf]⟩

theorem valid_left : Valid low y z T M (true::w) (p::u) v ↔
    p ∈ rosserPrimes low y z ∧ T < (p:ℝ) ∧ (p:ℝ) ≤ M ∧
    Valid (!low) (y/p) p T (M/p) w u v := by
  constructor
  · rintro ⟨s,hs,he⟩
    cases s with
    | nil => simp [scatter,Split.stop] at he
    | cons i s =>
      rw [scatter] at he
      split_ifs at he with h₁ h₂
      · simp [Split.stop] at he
      · simp only [Split.front,ite_true,Split.mk.injEq,List.cons.injEq] at he
        obtain ⟨⟨_,hw⟩,⟨rfl,hu⟩,hv⟩ := he
        rw [Good] at hs
        exact ⟨hs.1,lt_of_not_ge h₁,h₂,s,hs.2,by rw [← hw,← hu,← hv]⟩
      simp [Split.front] at he
  rintro ⟨hp,ht,hm,s,hs,he⟩
  exact ⟨p::s,⟨hp,hs⟩,by rw [scatter,ite_eq_right ht.not_ge,ite_eq_left hm,he]; rfl⟩

theorem valid_right : Valid low y z T M (false::w) u (p::v) ↔
    p ∈ rosserPrimes low y z ∧ T < (p:ℝ) ∧ M < (p:ℝ) ∧
    Valid (!low) (y/p) p T M w u v := by
  constructor
  · rintro ⟨s,hs,he⟩
    cases s with
    | nil => simp [scatter,Split.stop] at he
    | cons i s =>
      rw [scatter] at he
      split_ifs at he with h₁ h₂
      · simp [Split.stop] at he
      · simp [Split.front] at he
      simp only [Split.front,Bool.false_eq_true,ite_false,Split.mk.injEq,List.cons.injEq] at he
      obtain ⟨⟨_,hw⟩,hu,⟨rfl,hv⟩⟩ := he
      rw [Good] at hs
      exact ⟨hs.1,lt_of_not_ge h₁,lt_of_not_ge h₂,s,hs.2,by rw [← hw,← hu,← hv]⟩
  rintro ⟨hp,ht,hm,s,hs,he⟩
  exact ⟨p::s,⟨hp,hs⟩,by rw [scatter,ite_eq_right ht.not_ge,ite_eq_right hm.not_ge,he]; rfl⟩

theorem left_empty : ¬ Valid low y z T M (true::w) [] v := by
  rintro ⟨s,_,he⟩
  cases s with
  | nil => simp [scatter,Split.stop] at he
  | cons p s =>
    rw [scatter] at he
    split_ifs at he <;> simp [Split.front,Split.stop] at he

theorem right_empty : ¬ Valid low y z T M (false::w) u [] := by
  rintro ⟨s,_,he⟩
  cases s with
  | nil => simp [scatter,Split.stop] at he
  | cons p s =>
    rw [scatter] at he
    split_ifs at he <;> simp [Split.front,Split.stop] at he

theorem left_test : Valid low y z T M (true::w) u v ↔
    first u ∈ rosserPrimes low y z ∧ T < (first u:ℝ) ∧ (first u:ℝ) ≤ M ∧
    Valid (!low) (y/first u) (first u) T (M/first u) w u.tail v := by
  cases u with
  | nil => simp [left_empty,first,mem_rosserPrimes,mem_primesLT,Nat.not_prime_zero]
  | cons p s => exact valid_left

theorem right_test : Valid low y z T M (false::w) u v ↔
    first v ∈ rosserPrimes low y z ∧ T < (first v:ℝ) ∧ M < (first v:ℝ) ∧
    Valid (!low) (y/first v) (first v) T M w u v.tail := by
  cases v with
  | nil => simp [right_empty,first,mem_rosserPrimes,mem_primesLT,Nat.not_prime_zero]
  | cons p s => exact valid_right

theorem Valid.prod (h : Valid low y z T M w u v) : u.prod*v.prod ∈ rosserSet low y z := by
  obtain ⟨s,hs,he⟩ := h
  have hh := (scatter_parts T M s).2.2
  rw [he] at hh
  exact hh.symm ▸ hs.mem

end Rosser

end
end
end Axes
