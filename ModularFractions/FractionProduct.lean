module

public import ModularFractions.Seed
public import ModularFractions.FractionLists
public import ModularFractions.Residues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive numerator and the product of all denominators -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ × ℤ} {q : ℕ}

def denProduct (p : ι → ℕ × ℤ) := ∏ i, (p i).1
def topSum (p : ι → ℕ × ℤ) := delta univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)
def inverseSum (p : ι → ℕ × ℤ) (q : ℕ) := ∑ i, (p i).2 * (p i).1.gcdA q

structure Reduced (p : ι → ℕ × ℤ) : Prop where
  positive : ∀ i, 1 < (p i).1
  primitive : ∀ i, (p i).2.natAbs.Coprime (p i).1
  disjoint : ∀ i j, i ≠ j → (p i).1.Coprime (p j).1

theorem denProduct_factor (p : ι → ℕ × ℤ) (i : ι) :
    (p i).1 * ∏ j ∈ univ.erase i, (p j).1 = denProduct p :=
  mul_prod_erase univ (fun j ↦ (p j).1) (mem_univ i)

theorem Reduced.coprime (h : Reduced p) : (denProduct p).Coprime (topSum p).natAbs := by
  refine Nat.coprime_of_dvd fun l hl hq ht ↦ ?_
  have hdiv : (l:ℤ) ∣ ∏ i, ((p i).1:ℤ) := by
    simpa only [denProduct,Nat.cast_prod] using Int.natCast_dvd_natCast.mpr hq
  refine complement univ (fun i ↦ (p i).1) (fun i ↦ (p i).2) (l:ℤ)
    (Nat.prime_iff_prime_int.mp hl) ?_ ?_ hdiv (Int.natCast_dvd.mpr ht)
  · intro i _ hi hf
    exact hl.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left
      (Int.natCast_dvd_natCast.mp hi) (h.primitive i).symm) (Int.natCast_dvd.mp hf)
  · intro i _ j _ hij hi hj
    exact hl.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left
      (Int.natCast_dvd_natCast.mp hi) (h.disjoint i j hij)) (Int.natCast_dvd_natCast.mp hj)

omit [DecidableEq ι] in
theorem Reduced.den_pos (h : Reduced p) : 0 < denProduct p :=
  prod_pos fun i _ ↦ Nat.zero_lt_one.trans (h.positive i)

theorem Reduced.nonzero [Nonempty ι] (h : Reduced p) : topSum p ≠ 0 := by
  intro he
  have hc := h.coprime
  rw [he, Int.natAbs_zero, Nat.coprime_zero_right] at hc
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hd : (p i).1 ∣ denProduct p := ⟨_,(denProduct_factor p i).symm⟩
  exact (h.positive i).not_ge ((Nat.le_of_dvd h.den_pos hd).trans_eq hc)

omit [DecidableEq ι] in
theorem denProduct_unit : (denProduct p).Coprime q ↔ ∀ i, (p i).1.Coprime q := by
  simp [denProduct, Nat.coprime_prod_left_iff]

theorem Reduced.unit_of_dvd (h : Reduced p) (hd : (q:ℤ) ∣ topSum p) :
    (denProduct p).Coprime q :=
  (Nat.Coprime.of_dvd_left (Int.natCast_dvd.mp hd) h.coprime.symm).symm

theorem inverseSum_mod (hu : (denProduct p).Coprime q) :
    (denProduct p:ℤ) * inverseSum p q ≡ topSum p [ZMOD q] := by
  unfold inverseSum topSum delta
  rw [mul_sum, Int.modEq_iff_dvd, ← sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ Int.modEq_iff_dvd.mp ?_
  rw [← denProduct_factor p i, Nat.cast_mul, Nat.cast_prod]
  have hi := denProduct_unit.mp hu i
  have he := (bezout_one hi).mul_left ((p i).2 * ∏ j ∈ univ.erase i, ((p j).1:ℤ))
  rw [mul_one] at he
  convert he using 1
  ring

theorem inverseSum_dvd (hu : (denProduct p).Coprime q) :
    (q:ℤ) ∣ inverseSum p q ↔ (q:ℤ) ∣ topSum p := by
  rw [← (inverseSum_mod hu).dvd_iff, Int.natCast_dvd, Int.natCast_dvd,
    Int.natAbs_mul, Int.natAbs_natCast]
  exact (hu.symm.dvd_mul_left).symm

end
end
end Axes
