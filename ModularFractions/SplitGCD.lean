module

public import ModularFractions.CommonDivisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact decomposition by the greatest common divisor on each side -/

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

def component (d : Bool) (N : ℝ) (a : ArrayRows) (U V : ℕ → ℤ → Finset ℕ) (r : ℕ) :
    Signal := fun q x ↦ if r.Coprime q then
      side true d (N/r) (contracted r a) (pull r U) (pull r V) q x else 0

theorem component_identity (d : Bool) (a : ArrayRows) (U V : ℕ → ℤ → Finset ℕ)
    (x : ℤ) (hr : 0 < r) (hN : 0 ≤ N) (hq : 0 < q) :
    component d N a U V r q x =
      ∑ u ∈ U q x, ∑ n ∈ V q x,
        if u.gcd n = r then raw N a (signed d u) n q x else 0 := by
  let g (u n : ℕ) := if u.gcd n = r then raw N a (signed d u) n q x else 0
  have hg (u n) (h : g u n ≠ 0) : u.gcd n = r := by
    by_contra he
    exact h (ite_eq_right he)
  have he : ∑ u ∈ U q x, ∑ n ∈ V q x, g u n =
      ∑ u ∈ contract r (U q x), ∑ n ∈ contract r (V q x), g (r*u) (r*n) := by
    rw [sum_contract hr _ (fun u ↦ ∑ n ∈ V q x, g u n) (fun u h ↦ ?_)]
    · refine sum_congr rfl fun u _ ↦ sum_contract hr _ (g (r*u)) (fun n h ↦ ?_)
      rw [← hg _ _ h]
      exact Nat.gcd_dvd_right _ _
    obtain ⟨n,_,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [← hg _ _ hn]
    exact Nat.gcd_dvd_left _ _
  refine Eq.trans ?_ he.symm
  unfold component side column pull
  rw [ite_sum_zero]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun n _ ↦ ?_
  unfold g atom
  simp only [true_implies,raw_contract d a x hr hN hq,coprime_contract hr]
  split_ifs <;> rfl

theorem full_side (d : Bool) (a : ArrayRows) (V : ℕ → ℤ → Finset ℕ) (x : ℤ)
    (hN : 0 ≤ N) (hq : 0 < q) (hu : U q x ⊆ base H) :
    side false d N a U V q x = ∑ r ∈ base H, component d N a U V r q x := by
  have hh (r) (hr : r ∈ base H) := component_identity d a U V x (mem_Ioc.mp hr).1 hN hq
  rw [sum_congr rfl hh,sum_comm]
  unfold side column
  refine sum_congr rfl fun u h ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  have h₁ := (mem_Ioc.mp (hu h)).1
  have hg : u.gcd n ∈ base H := mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left _ h₁,
    (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left _ _)).trans (mem_Ioc.mp (hu h)).2⟩
  simp [atom,hg]

end Maxima

end
end
end Axes
