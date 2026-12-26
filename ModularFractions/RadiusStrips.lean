module

public import ModularFractions.Proximity
public import ModularFractions.DivisorSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact telescoping kernel for the cost of the missing zero frequency -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

def gap (i : ℕ) : ℝ := 1/(i:ℝ) - 1/(i+1:ℕ)

theorem gap_nonneg {i : ℕ} (hi : 0 < i) : 0 ≤ gap i :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast i.le_succ))

theorem gap_sum {m n : ℕ} (h : m ≤ n + 1) :
    ∑ i ∈ Icc m n, gap i = (1:ℝ)/m - 1/(n+1:ℕ) := by
  by_cases he : m ≤ n
  · have hh := sum_Icc_sub he (fun i ↦ 1/(i:ℝ))
    unfold gap
    simpa only [← sum_neg_distrib,neg_sub] using congrArg Neg.neg hh
  · rw [show m = n+1 by omega, Icc_eq_empty_of_lt (by omega), sum_empty, sub_self]

theorem gap_total (n : ℕ) : ∑ i ∈ Icc 1 n, gap i ≤ 1 := by
  rw [gap_sum (by omega), Nat.cast_one,div_one]
  exact sub_le_self _ (by positivity)

theorem gap_cost {i : ℕ} (hi : 0 < i) : gap i * i ≤ (i:ℝ)⁻¹ := by
  rw [gap, Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

theorem strips {l z : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) (hz : 0 ≤ z)
    (hc : z*l ≤ 1) (N : ℕ) :
    l ≤ 2 * (1/(N+1:ℕ) + ∑ i ∈ Icc 1 N with z ≤ (↑(i:ℕ):ℝ), gap i) := by
  let m := min (N+1) (max 1 ⌈z⌉₊)
  have he : Icc m N ⊆ {i ∈ Icc 1 N | z ≤ (↑(i:ℕ):ℝ)} := by
    intro i hi
    rw [mem_Icc] at hi
    rw [mem_filter, mem_Icc, ← Nat.ceil_le]
    unfold m at hi
    omega
  have hh := sum_le_sum_of_subset_of_nonneg (f := gap) he (fun i hi _ ↦
    gap_nonneg (mem_Icc.mp (mem_filter.mp hi).1).1)
  have h1 : (m:ℝ) ≤ z+1 := by
    have hu' := Nat.cast_le (α := ℝ) |>.mpr
      (show m ≤ max 1 ⌈z⌉₊ from min_le_right _ _)
    rw [Nat.cast_max, Nat.cast_one] at hu'
    exact hu'.trans (max_le (by linarith) (Nat.ceil_lt_add_one hz).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [gap_sum (show m ≤ N+1 from min_le_left _ _), add_sub_cancel, mul_one_div]
  have hm : 0 < m := by unfold m; omega
  rw [le_div_iff₀ (by positivity)]
  nlinarith

variable {X : Type*} {S : Finset X} {z l : X → ℝ} {Y A B U L : ℝ}

theorem strip_aggregate (N : ℕ) (hl : ∀ x ∈ S, 0 ≤ l x) (hu : ∀ x ∈ S, l x ≤ 1)
    (hz : ∀ x ∈ S, 0 ≤ z x) (hc : ∀ x ∈ S, z x * l x ≤ 1) :
    ∑ x ∈ S, l x ≤ 2 * (S.card / ((N+1:ℕ):ℝ) +
      ∑ i ∈ Icc 1 N, gap i * ((S.filter (fun x ↦ z x ≤ (↑(i:ℕ):ℝ))).card:ℝ)) := by
  refine (sum_le_sum (s := S) (fun x h ↦ strips (hl x h) (hu x h) (hz x h) (hc x h) N)).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div, sum_filter]
  rw [sum_comm]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem strip_count (h : Allowance Y 4 L) (hU : 0 < U) (hY : U ≤ Y)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : (S.card:ℝ) ≤ A)
    (hi : ∀ i ∈ Icc 1 ⌊U⌋₊,
      ((S.filter (fun x ↦ z x ≤ (↑(i:ℕ):ℝ))).card:ℝ) ≤ A / U * i + B)
    (hl : ∀ x ∈ S, 0 ≤ l x) (hu : ∀ x ∈ S, l x ≤ 1)
    (hz : ∀ x ∈ S, 0 ≤ z x) (hc : ∀ x ∈ S, z x * l x ≤ 1) :
    ∑ x ∈ S, l x ≤ 4 * L * (A/U + B) := by
  have he := strip_aggregate ⌊U⌋₊ hl hu hz hc
  have ht : (S.card:ℝ) / (⌊U⌋₊+1:ℕ) ≤ A/U := by
    exact div_le_div₀ hA hn hU (by simpa using (Nat.lt_floor_add_one U).le)
  have ih := sum_le_sum (s := Icc 1 ⌊U⌋₊) fun i hh ↦ mul_le_mul_of_nonneg_left (hi i hh)
    (gap_nonneg (mem_Icc.mp hh).1)
  have hg : ∑ i ∈ Icc 1 ⌊U⌋₊, gap i * i ≤ L := by
    refine (sum_le_sum (fun i hi ↦ gap_cost (mem_Icc.mp hi).1)).trans ?_
    have hsub : Icc 1 ⌊U⌋₊ ⊆ Icc 1 ⌊2*Y⌋₊ := Icc_subset_Icc le_rfl
      (Nat.floor_mono (by linarith))
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans h.harm
  simp only [mul_add,mul_left_comm (gap _) (A/U),sum_add_distrib,← mul_sum,← sum_mul] at ih
  have hq : 0 ≤ A/U := by positivity
  linarith [mul_le_mul_of_nonneg_left hg hq,
    mul_le_mul_of_nonneg_right (gap_total ⌊U⌋₊) hB, h.one,
    mul_le_mul_of_nonneg_right h.one hq,mul_le_mul_of_nonneg_right h.one hB]

end
end
end Axes
