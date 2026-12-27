module

public import ModularFractions.IntervalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primes and least prime factors for all endpoint conventions -/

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
variable {I : Set ℝ}

structure Interval (X u v : ℝ) (I : Set ℝ) : Prop where
  start : 0 ≤ u
  order : u ≤ v
  stop : v ≤ X
  inside : Set.Ioo u v ⊆ I
  outside : I ⊆ Set.Icc u v

def primes (q r : ℕ) (I : Set ℝ) : Set ℕ :=
  {p | Nat.Prime p ∧ (p:ℝ) ∈ I ∧ p ≡ r [MOD q]}

def rough (q r : ℕ) (I : Set ℝ) (z : ℝ) : Set ℕ :=
  {n | 1 < n ∧ (n:ℝ) ∈ I ∧ n ≡ r [MOD q] ∧ z ≤ (n.minFac:ℝ)}

theorem small_class (hp : (p:ℝ) < z) (hz : z ≤ q) (hr : r < q) (he : p ≡ r [MOD q]) :
    p = r := by
  have hh : p < q := by exact_mod_cast hp.trans_le hz
  change p % q = r % q at he
  rwa [Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hr] at he

theorem sift_prime (hp : Nat.Prime p) (hz : z ≤ (p:ℝ)) (ht : p ∈ terms q r u v) :
    p ∈ sift q r u v z := by
  refine mem_filter.mpr ⟨ht,?_⟩
  intro i hi hid
  obtain ⟨hi',h⟩ := mem_primesLT.mp (mem_primesLTk.mp hi).1
  obtain rfl := (hp.dvd_iff_eq hi'.ne_one).mp hid
  exact h.not_ge hz

theorem sift_factor (hn : n ∈ sift q r u v z) (hr : r.Coprime q) (h : n ≠ 1) :
    z ≤ (n.minFac:ℝ) := by
  obtain ⟨ht,hp⟩ := mem_filter.mp hn
  by_contra! hz
  have hd := Nat.minFac_dvd n
  have hc := (terms_coprime ht hr).of_dvd_left hd
  have hm := Nat.minFac_prime h
  exact hp n.minFac (mem_primesLTk.mpr ⟨mem_primesLT.mpr ⟨hm,hz⟩,
    fun hq ↦ hm.ne_one (hc.eq_one_of_dvd hq)⟩) hd

theorem ncard_insert_two {S T : Set ℕ} (a b : ℕ) (h : S ⊆ insert a (insert b T))
    (hf : T.Finite) : S.ncard ≤ T.ncard + 2 := by
  have he := Set.ncard_le_ncard h ((hf.insert b).insert a)
  have h₁ := Set.ncard_insert_le a (insert b T)
  have h₂ := Set.ncard_insert_le b T
  omega

theorem Interval.prime_count (h : Interval X u v I) (hr : r < q) (hz : z ≤ q) :
    (primes q r I).ncard ≤ (sift q r u v z).card + 2 := by
  rw [← Set.ncard_coe_finset]
  refine ncard_insert_two ⌊u⌋₊ r ?_ (Finset.finite_toSet _)
  rintro p ⟨hp,hi,he⟩
  obtain ⟨hl,hh⟩ := h.outside hi
  rcases hl.eq_or_lt with h'|h'
  · exact .inl (by rw [h',Nat.floor_natCast])
  refine .inr ?_
  rcases lt_or_ge (p:ℝ) z with ht|ht
  · exact .inl (small_class ht hz hr he)
  exact .inr (sift_prime hp ht ((mem_terms h.start h.order).mpr ⟨h',hh,he⟩))

theorem Interval.rough_finite (h : Interval X u v I) (q r : ℕ) (z : ℝ) :
    (rough q r I z).Finite := by
  refine (Set.finite_Iic ⌊v⌋₊).subset ?_
  rintro n ⟨_,hi,_⟩
  exact Nat.le_floor (h.outside hi).2

theorem Interval.rough_count (h : Interval X u v I) (hr : r.Coprime q) (z : ℝ) :
    (sift q r u v z).card ≤ (rough q r I z).ncard + 2 := by
  rw [← Set.ncard_coe_finset]
  refine ncard_insert_two ⌊v⌋₊ 1 ?_ (h.rough_finite q r z)
  intro n hn
  have ht := (mem_filter.mp (show n ∈ sift q r u v z from hn)).1
  obtain ⟨hl,hh,he⟩ := (mem_terms h.start h.order).mp ht
  rcases hh.eq_or_lt with h'|h'
  · exact .inl (by rw [← h',Nat.floor_natCast])
  refine .inr ?_
  by_cases h₁ : n = 1
  · exact .inl h₁
  have h₀ := Nat.cast_pos.mp (h.start.trans_lt hl)
  exact .inr ⟨by omega,h.inside ⟨hl,h'⟩,he,sift_factor hn hr h₁⟩

theorem canonical (hq : 1 < q) (hr : r.Coprime q) : r%q ∈ Bilinear.reduced q := by
  have hc : (r%q).Coprime q := (Nat.mod_modEq r q).gcd_eq.trans hr
  have hn : r%q ≠ 0 := by
    intro he
    rw [he,Nat.coprime_zero_left] at hc
    exact hq.ne hc.symm
  exact Bilinear.mem_reduced.mpr ⟨⟨by omega,Nat.mod_lt _ (by omega)⟩,hc⟩

theorem primes_canonical (q r : ℕ) (I : Set ℝ) : primes q (r%q) I = primes q r I := by
  ext p
  simp [primes,Nat.ModEq]

theorem rough_canonical (q r : ℕ) (I : Set ℝ) (z : ℝ) : rough q (r%q) I z = rough q r I z := by
  ext n
  simp [rough,Nat.ModEq]

end Rosser

end
end
end Axes
