module

public import ModularFractions.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Permuting the nonzero residues in Lemma 7.1 -/

namespace Axes
open Finset PrimeVariance

@[expose] public section
noncomputable section

def residues (q : ℕ) := Ico (1:ℤ) (q:ℤ)

def changeX (q r f : ℕ) (x : ℤ) := x * f * r.gcdA q % q

variable {q r f m : ℕ} {x y : ℤ}

theorem bezout_one (h : r.Coprime q) : (r:ℤ) * r.gcdA q ≡ 1 [ZMOD q] := by
  apply Int.modEq_iff_dvd.mpr
  have he := Nat.gcd_eq_gcd_ab r q
  rw [h.gcd_eq_one, Nat.cast_one] at he
  exact ⟨r.gcdB q, sub_eq_of_eq_add (he.trans (add_comm _ _))⟩

theorem changeX_spec (h : r.Coprime q) (f : ℕ) (x : ℤ) :
    changeX q r f x * r ≡ x * f [ZMOD q] := by
  have he : changeX q r f x ≡ x * f * r.gcdA q [ZMOD q] := Int.emod_emod _ _
  refine (he.mul_right r).trans ?_
  rw [mul_assoc, mul_comm (r.gcdA q)]
  simpa only [mul_one] using (bezout_one h).mul_left (x * f)

theorem changeX_cancel (h : r.Coprime q) (hf : f ∣ r)
    (he : changeX q r f x = changeX q r f y) : x ≡ y [ZMOD q] := by
  have ha := changeX_spec h f x
  rw [he] at ha
  have hb := (ha.symm.trans (changeX_spec h f y)).dvd
  rw [← sub_mul] at hb
  have hc : IsCoprime (q:ℤ) (f:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (h.of_dvd_left hf).symm
  exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_right hb)

theorem changeX_mem (h : r.Coprime q) (hf : f ∣ r) (hx : x ∈ residues q) :
    changeX q r f x ∈ residues q := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hq : 0 < (q:ℤ) := by omega
  have hn : changeX q r f x ≠ 0 := by
    intro he
    have e : x % q = 0 % q := changeX_cancel h hf (y := 0)
      (by rw [he]; simp [changeX])
    rw [Int.emod_eq_of_lt (by omega) hu,Int.zero_emod] at e
    omega
  have h0 : 0 ≤ changeX q r f x := Int.emod_nonneg _ hq.ne'
  exact mem_Ico.mpr ⟨by omega,Int.emod_lt_of_pos _ hq⟩

theorem changeX_inj (h : r.Coprime q) (hf : f ∣ r) :
    Set.InjOn (changeX q r f) ↑(residues q) := by
  intro x hx y hy he
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  obtain ⟨hc,hd⟩ := mem_Ico.mp hy
  have e : x % q = y % q := changeX_cancel h hf he
  rwa [Int.emod_eq_of_lt (by omega) hb,Int.emod_eq_of_lt (by omega) hd] at e

theorem sum_changeX {R : Type*} [AddCommMonoid R] (h : r.Coprime q) (hf : f ∣ r)
    (g : ℤ → R) :
    ∑ x ∈ residues q, g (changeX q r f x) = ∑ x ∈ residues q, g x := by
  have ht : Set.MapsTo (changeX q r f) ↑(residues q) ↑(residues q) :=
    fun _ hx ↦ changeX_mem h hf hx
  have hi := changeX_inj h hf
  exact sum_bij (fun i _ ↦ changeX q r f i) (fun _ hx ↦ ht hx)
    (fun _ hx _ hy ↦ hi hx hy) (fun _ hy ↦ by
      obtain ⟨i,hi',he⟩ := surjOn_of_injOn_of_card_le _ ht hi le_rfl hy
      exact ⟨i,hi',he⟩)
    (fun _ _ ↦ rfl)

theorem changeX_inverse (hr : r.Coprime q) (hm : m.Coprime q) (x : ℤ) (f : ℕ) :
    changeX q r f x * m.gcdA q ≡ (f:ℤ) * x * (r*m).gcdA q [ZMOD q] := by
  have h := Nat.coprime_mul_iff_left.mpr ⟨hr,hm⟩
  have hh : changeX q r f x * m.gcdA q * ↑(r*m) ≡ (f:ℤ) * x [ZMOD q] := by
    rw [Int.natCast_mul, show changeX q r f x * m.gcdA q * (↑r*↑m) =
      (changeX q r f x * r) * (m * m.gcdA q) by ring]
    simpa only [mul_one,mul_comm x (f:ℤ)] using (changeX_spec hr f x).mul (bezout_one hm)
  have he := hh.mul_right ((r*m).gcdA q)
  rw [mul_assoc (changeX _ _ _ _ * _)] at he
  have hz := (bezout_one h).mul_left (changeX q r f x * m.gcdA q)
  rw [mul_one] at hz
  exact hz.symm.trans he

theorem phase_period {a b : ℝ} (he : ∃ k : ℤ, a - b = k) (i : ℤ) :
    phase (i*a) = phase (i*b) := by
  obtain ⟨k,hk⟩ := he
  have h : (i:ℝ)*a = i*b + (↑(i*k):ℝ) := by
    rw [Int.cast_mul,← hk]
    ring
  rw [h,phase_add,phase_eq_one.mpr ⟨i*k,rfl⟩,mul_one]

theorem changeX_frequency (hq : 0 < q) (hr : r.Coprime q) (hm : m.Coprime q)
    (x : ℤ) (f : ℕ) (θ : ℝ) :
    ∃ k : ℤ, (f:ℝ)*frequency q x θ (r*m) -
      frequency q (changeX q r f x) (θ*f/r) m = k := by
  obtain ⟨k,hk⟩ := (changeX_inverse hr hm x f).dvd
  have hh := congrArg (Int.cast (R := ℝ)) hk
  push_cast at hh
  refine ⟨k,?_⟩
  rw [frequency,frequency, Nat.cast_mul]
  have he : (f:ℝ) * (θ / (↑r * ↑m)) = θ*f/↑r/↑m := by
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [mul_add,he,add_sub_add_right_eq_sub]
  rw [← mul_div_assoc, ← sub_div,div_eq_iff (by positivity)]
  linear_combination hh

end
end
end Axes
