module

public import ModularFractions.PrimeWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The maximal fitting prefix of a decreasing prime list -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

def first (s : List ℕ) := s.headD 0

def chop (M : ℝ) : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | p :: s => if (p:ℝ) ≤ M then
      (p :: (chop (M/p) s).1,(chop (M/p) s).2)
    else ([],p::s)

def Fits (M : ℝ) (u v : List ℕ) : Prop :=
  (u.prod:ℝ) ≤ M ∧ (v = [] ∨ M < u.prod * (first v:ℝ))

theorem chop_append (M : ℝ) (s : List ℕ) : (chop M s).1 ++ (chop M s).2 = s := by
  induction s generalizing M with
  | nil => rfl
  | cons p s ih =>
    rw [chop]
    split
    · simp [ih]
    rfl

theorem fits_cons (hp : 0 < p) :
    Fits M (p::u) v ↔ Fits (M/p) u v := by
  simp only [Fits,List.prod_cons,Nat.cast_mul,le_div_iff₀ (by positivity : 0 < (p:ℝ)),
    div_lt_iff₀ (by positivity : 0 < (p:ℝ))]
  rw [mul_comm (p:ℝ) _,mul_right_comm]

theorem chop_fits (h : Ordered s) (hm : 1 ≤ M) :
    Fits M (chop M s).1 (chop M s).2 := by
  induction s generalizing M with
  | nil => exact ⟨by simpa [chop],Or.inl rfl⟩
  | cons p s ih =>
    have hp := (h.primes p List.mem_cons_self).pos
    rw [chop]
    split
    next ht =>
      exact (fits_cons hp).mpr
        (ih (h.sub (List.sublist_cons_of_sublist p (List.Sublist.refl _)))
          ((one_le_div (by positivity)).mpr ht))
    next ht =>
      refine ⟨by simpa,Or.inr ?_⟩
      simpa [first] using lt_of_not_ge ht

theorem chop_of_fits (h : Ordered (u ++ v)) (hf : Fits M u v) :
    chop M (u ++ v) = (u,v) := by
  induction u generalizing M with
  | nil =>
    cases v with
    | nil => rfl
    | cons p v =>
      have he : ¬ (p:ℝ) ≤ M := by
        have := hf.2
        simp [first] at this
        exact this.not_ge
      simp only [List.nil_append,chop,ite_eq_right he]
  | cons p u ih =>
    rw [List.cons_append] at h ⊢
    have hp := (h.primes p List.mem_cons_self).pos
    have h' := h.sub (List.sublist_cons_of_sublist p (List.Sublist.refl _))
    have hu := (h'.sub (List.prefix_append u v).sublist).positive
    have hi : (p:ℝ) ≤ M := by
      have := hf.1
      rw [List.prod_cons,Nat.cast_mul] at this
      exact (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hu)).trans this
    rw [chop,ite_eq_left hi,ih h' ((fits_cons hp).mp hf)]

def Small (T : ℝ) (s : List ℕ) := ∀ p ∈ s, (p:ℝ) ≤ T

theorem small_cons (h : Ordered (p::s)) : Small T (p::s) ↔ (p:ℝ) ≤ T := by
  refine ⟨fun hs ↦ hs p List.mem_cons_self,?_⟩
  intro hp i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact hp
  exact (Nat.cast_lt.mpr ((List.pairwise_cons.mp h.decreasing).1 i hi)).le.trans hp

theorem small_append : Small T (u ++ v) ↔ Small T u ∧ Small T v := by
  simp only [Small,List.mem_append]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (.inl hi),fun i hi ↦ h i (.inr hi)⟩,
    fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩

theorem Fits.suffix (hf : Fits M u v) (hs : Small T v) (hp : 0 < u.prod)
    (hy : (u.prod:ℝ) * v.prod ≤ y) (hn : 1 ≤ N) (hb : y*T ≤ M*N) (ht : 1 ≤ T) :
    (v.prod:ℝ) ≤ N := by
  rcases hf.2 with hv|hv
  · simpa [hv]
  by_cases he : v = []
  · simpa [he]
  have hi : first v ∈ v := by cases v with
    | nil => contradiction
    | cons p v => exact List.mem_cons_self
  have hh := hv.trans_le (mul_le_mul_of_nonneg_left (hs _ hi) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < (u.prod:ℝ)) (by linarith : 0 < T))
  rw [mul_right_comm _ T]
  exact ((mul_le_mul_of_nonneg_right hy (by linarith : 0 ≤ T)).trans hb).trans
    (mul_le_mul_of_nonneg_right hh.le (by linarith))

end Rosser

end
end
end Axes
