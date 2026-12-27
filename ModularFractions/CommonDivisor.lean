module

public import ModularFractions.Contract
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing a common factor from numerator and denominator -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

open Axes.Tree

variable {d e : Bool} {U V : ℕ → ℤ → Finset ℕ}

theorem combined_inverse (hr : r.Coprime q) (hn : n.Coprime q) :
    (r:ℤ)*(r*n).gcdA q ≡ n.gcdA q [ZMOD q] := by
  have ha := (bezout_one hn).mul_right ((r:ℤ)*(r*n).gcdA q)
  have hb := (bezout_one (Nat.coprime_mul_iff_left.mpr ⟨hr,hn⟩)).mul_left (n.gcdA q)
  rw [one_mul] at ha
  rw [Int.natCast_mul,mul_one] at hb
  rw [show (n:ℤ)*n.gcdA q*((r:ℤ)*(r*n).gcdA q) =
      n.gcdA q * (↑r*↑n*(r*n).gcdA q) by ring] at ha
  exact ha.symm.trans hb

theorem combined_phase (hr : r.Coprime q) (hn : n.Coprime q) (hq : 0 < q)
    (x h : ℤ) :
    phase (((r:ℝ)*h)*((x:ℝ)*(r*n).gcdA q/q)) = phase (h*((x:ℝ)*n.gcdA q/q)) := by
  obtain ⟨l,hl⟩ := ((combined_inverse hr hn).symm.mul_left x).dvd
  have he := congrArg (Int.cast (R := ℝ)) hl
  push_cast at he
  rw [mul_comm (r:ℝ),mul_assoc]
  apply phase_period _ h
  refine ⟨l,?_⟩
  rw [← mul_div_assoc,← sub_div,div_eq_iff (by positivity)]
  linear_combination he

theorem signed_mul (d : Bool) (r m : ℕ) : signed d (r*m) = (r:ℤ)*signed d m := by
  cases d <;> simp [signed]

theorem raw_contract (d : Bool) (a : ArrayRows) (x : ℤ) (hr : 0 < r)
    (hN : 0 ≤ N) (hq : 0 < q) (u n : ℕ) :
    raw N a (signed d (r*u)) (r*n) q x =
      if r.Coprime q then raw (N/r) (contracted r a) (signed d u) n q x else 0 := by
  unfold raw
  simp only [dyad_contract hN hr,Nat.coprime_mul_iff_left]
  by_cases hh : r.Coprime q
  · rw [ite_eq_left hh]
    by_cases hn : n.Coprime q
    · simp only [contracted,stride,signed_mul,Int.cast_mul,Int.cast_natCast,
        combined_phase hh hn hq]
      split_ifs <;> tauto
    simp [hn]
  simp [hh]

theorem coprime_contract (hr : 0 < r) :
    Nat.gcd (r*m) (r*n) = r ↔ m.Coprime n := by
  rw [Nat.gcd_mul_left]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hr (h.trans (mul_one r).symm),
    fun h ↦ by rw [h.gcd_eq_one,mul_one]⟩

theorem sum_contract (hr : 0 < r) (I : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ n, f n ≠ 0 → r ∣ n) :
    ∑ n ∈ I, f n = ∑ n ∈ contract r I, f (r*n) := by
  rw [← sum_filter_of_ne (p := fun n ↦ r ∣ n) (fun n _ ↦ hf n)]
  symm
  exact sum_bij (fun n _ ↦ r*n)
    (fun n h ↦ mem_filter.mpr ⟨(mem_contract hr).mp h,dvd_mul_right _ _⟩)
    (fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hr)
    (fun n h ↦ by
      obtain ⟨hn,hd⟩ := mem_filter.mp h
      obtain ⟨m,he⟩ := hd
      subst n
      exact ⟨m,(mem_contract hr).mpr hn,rfl⟩)
    (fun _ _ ↦ rfl)

end Maxima

end
end
end Axes
