module

public import ModularFractions.ReducedMaxima
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Contracted rows and intervals in the gcd decomposition -/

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

def contract (r : ℕ) (I : Finset ℕ) := (I.filter fun n ↦ r ∣ n).image (· / r)

theorem mem_contract (hr : 0 < r) : m ∈ contract r I ↔ r*m ∈ I := by
  constructor
  · intro hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
    exact (mem_filter.mp hn).1
  intro hm
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hm,dvd_mul_right _ _⟩,Nat.mul_div_cancel_left _ hr⟩

theorem contract_segment (hY : 0 ≤ Y) (hr : 0 < r) (hi : Segment Y I) :
    Segment (Y/r) (contract r I) := by
  refine ⟨fun n hn ↦ ?_,fun i hi' j hj' n hl hu ↦ ?_⟩
  · have hh := ((mem_base hY).mp (hi.sub ((mem_contract hr).mp hn)))
    rw [Nat.cast_mul] at hh
    rw [mem_base (by positivity),le_div_iff₀' (by positivity)]
    exact ⟨pos_of_mul_pos_right hh.1 (by positivity),hh.2⟩
  exact (mem_contract hr).mpr (hi.between _ ((mem_contract hr).mp hi')
    _ ((mem_contract hr).mp hj') _ (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hu))

def pull (r : ℕ) (U : ℕ → ℤ → Finset ℕ) := fun q x ↦ contract r (U q x)

theorem Intervals.pull_down (h : Intervals Q Y U) (hy : 0 ≤ Y) (hr : 0 < r) :
    Intervals Q (Y/r) (pull r U) :=
  fun q hq x hx ↦ contract_segment hy hr (h q hq x hx)

theorem Admissible.pull_down (h : Admissible Q Y k U) (hy : 0 ≤ Y) (hr : 0 < r) :
    Admissible Q (Y/r) k (pull r U) := by
  refine ⟨h.1.pull_down hy hr,h.2.imp_right ?_⟩
  rintro ⟨I,hi,rfl⟩
  exact ⟨contract r I,contract_segment hy hr hi,rfl⟩

theorem dyad_contract (hn : 0 ≤ N) (hr : 0 < r) :
    m ∈ dyad (N/r) ↔ r*m ∈ dyad N := by
  rw [mem_dyad (by positivity),mem_dyad hn,Nat.cast_mul,
    div_lt_iff₀' (by positivity),← mul_div_assoc,le_div_iff₀' (by positivity)]

def contracted (r : ℕ) (a : ArrayRows) : ArrayRows := fun n ↦ stride r (a (r*n))

theorem Panel.contract_rows (ha : Panel N H a) (hn : 0 ≤ N) (hr : 0 < r) :
    Panel (N/r) (H/r) (contracted r a) := by
  refine ⟨fun n h ↦ (ha.variation _ ((dyad_contract hn hr).mp h)).stride _,?_⟩
  intro n h i hi
  have ht := ha.support _ ((dyad_contract hn hr).mp h) (r*i) hi
  have hh := ht.2
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact ⟨right_ne_zero_of_mul ht.1,(le_div_iff₀' (by positivity)).mpr hh⟩

end Maxima

end
end
end Axes
