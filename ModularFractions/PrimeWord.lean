module

public import ModularFractions.IwaniecLinearSieve.Rosser
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decreasing prime lists and the Rosser support -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

structure Ordered (s : List ℕ) : Prop where
  primes : ∀ p ∈ s, Nat.Prime p
  decreasing : s.Pairwise (· > ·)

def code (d : ℕ) := d.primeFactorsList.reverse

theorem code_prod (hd : 0 < d) : (code d).prod = d := by
  rw [code,List.prod_reverse,Nat.prod_primeFactorsList hd.ne']

theorem Ordered.code_eq (h : Ordered s) : code s.prod = s := by
  have hc : s.reverse.prod = s.prod := List.prod_reverse _
  have hp : ∀ p ∈ s.reverse, Nat.Prime p := fun p hp ↦ h.primes p (List.mem_reverse.mp hp)
  have he : s.reverse = s.prod.primeFactorsList := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
      (fun _ _ _ _ ↦ le_antisymm) ?_ (Nat.primeFactorsList_sorted _).pairwise
        (Nat.primeFactorsList_unique hc hp)
    rw [List.pairwise_reverse]
    exact h.decreasing.imp (fun h ↦ le_of_lt h)
  rw [code,← he,List.reverse_reverse]

theorem Ordered.sub (h : Ordered s) (hu : u.Sublist s) : Ordered u :=
  ⟨fun p hp ↦ h.primes p (hu.subset hp),h.decreasing.sublist hu⟩

theorem Ordered.positive (h : Ordered s) : 0 < s.prod :=
  List.prod_pos fun p hp ↦ (h.primes p hp).pos

def Good : Bool → ℝ → ℝ → List ℕ → Prop
  | _,_,_,[] => True
  | low,y,z,p::s => p ∈ rosserPrimes low y z ∧ Good (!low) (y/p) p s

theorem good_cons : Good low y z (p::s) ↔
    (p.Prime ∧ (p:ℝ) < z) ∧ (low = true ∨ (p:ℝ)^3 < y) ∧ Good (!low) (y/p) p s := by
  rw [Good,mem_rosserPrimes,mem_primesLT,and_assoc]

theorem Good.below (h : Good low y z s) : ∀ p ∈ s, (p:ℝ) < z := by
  induction s generalizing low y z with
  | nil => simp
  | cons p s ih =>
    obtain ⟨⟨_,hp⟩,_,hs⟩ := good_cons.mp h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hp
    exact (ih hs i hi).trans hp

theorem Good.ordered (h : Good low y z s) : Ordered s := by
  induction s generalizing low y z with
  | nil => constructor <;> simp
  | cons p s ih =>
    obtain ⟨⟨hp,_⟩,_,hs⟩ := good_cons.mp h
    have hh := ih hs
    refine ⟨?_,List.pairwise_cons.mpr ⟨fun i hi ↦ ?_,hh.decreasing⟩⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hp
      exact hh.primes i hi
    exact_mod_cast hs.below i hi

theorem Good.mem (h : Good low y z s) : s.prod ∈ rosserSet low y z := by
  induction s generalizing low y z with
  | nil => exact one_mem_rosserSet
  | cons p s ih =>
    rw [Good] at h
    exact mem_rosserSet.mpr (Or.inr ⟨p,h.1,s.prod,ih h.2,List.prod_cons⟩)

theorem support_iff : d ∈ rosserSet low y z ↔ ∃ s, Good low y z s ∧ s.prod = d := by
  constructor
  · intro hd
    induction z using primesLT_induction generalizing d low y with
    | h z ih =>
      rcases mem_rosserSet.mp hd with rfl|⟨p,hp,e,he,rfl⟩
      · exact ⟨[],trivial,rfl⟩
      obtain ⟨s,hs,rfl⟩ := ih p (rosserPrimes_subset hp) he
      exact ⟨p::s,⟨hp,hs⟩,List.prod_cons⟩
  rintro ⟨s,hs,rfl⟩
  exact hs.mem

theorem Good.unique (h : Good low y z s) (h' : Good low y z t) (he : s.prod = t.prod) :
    s = t := by rw [← h.ordered.code_eq,he,h'.ordered.code_eq]

structure Level (low : Bool) (y z : ℝ) : Prop where
  size : 1 ≤ y
  first : low = true → z^2 ≤ y

theorem Level.step (h : Level low y z) (hp : p ∈ rosserPrimes low y z) :
    (p:ℝ)^2 ≤ y ∧ Level (!low) (y/p) p := by
  obtain ⟨⟨hp,hz⟩,hu⟩ := (and_congr mem_primesLT Iff.rfl).mp (mem_rosserPrimes.mp hp)
  have he : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp.pos
  have hc : (p:ℝ)^2 ≤ y := by
    rcases hu with hl|hc
    · exact (pow_le_pow_left₀ (by positivity) hz.le _).trans (h.first hl)
    exact (pow_le_pow_right₀ he (by decide : 2 ≤ 3)).trans hc.le
  refine ⟨hc,(one_le_div (by positivity)).mpr (by nlinarith),?_⟩
  intro hl
  have hh : low ≠ true := by cases low <;> simp_all
  rw [le_div_iff₀ (by positivity),← pow_succ]
  exact (hu.resolve_left hh).le

theorem Level.cap (h : Level low y z) (hs : Good low y z s) :
    (s.prod:ℝ) ≤ y := by
  induction s generalizing low y z with
  | nil => simpa using h.size
  | cons p s ih =>
    rw [Good] at hs
    have hh := ih (h.step hs.1).2 hs.2
    have hp := (prime_of_mem_primesLT (rosserPrimes_subset hs.1)).pos
    rw [List.prod_cons,Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hh

end Rosser

end
end
end Axes
