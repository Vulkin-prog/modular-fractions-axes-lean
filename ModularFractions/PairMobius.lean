module

public import ModularFractions.MarkedVertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact inclusion and exclusion over unordered pairs -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Graph

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {i : ι}
    {M p₀ r : ℕ} {T : Finset ℕ} {z : Edge ι → ℕ} {e : Edge ι}

def gate (r n : ℕ) : ℂ := if r ∣ n then 1 else 0
def coeff (z : Edge ι → ℕ) := ∏ e, mob (z e)

theorem coeff_one : coeff (1 : Edge ι → ℕ) = 1 := by
  simp [coeff,mob]

theorem coeff_norm (z : Edge ι → ℕ) : ‖coeff z‖ ≤ 1 := by
  rw [coeff,norm_prod]
  exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun e _ ↦ mob_bound (z e))).trans_eq (by simp)

theorem link_gate (z : Edge ι → ℕ) (n : ι → ℕ) :
    (∀ i, common z i ∣ n i) ↔
      ∀ e, z e ∣ n (first e) ∧ z e ∣ n (second e) := by
  simp only [common_dvd]
  constructor
  · intro h e
    exact ⟨h _ e (mem_star.mpr (Or.inl rfl)),h _ e (mem_star.mpr (Or.inr rfl))⟩
  · intro h i e he
    rcases mem_star.mp he with rfl|rfl
    · exact (h e).1
    exact (h e).2

def edgeFactor (n : ι → ℕ) (e : Edge ι) (d : ℕ) :=
  if d ∣ n (first e) ∧ d ∣ n (second e) then mob d else 0

theorem factors (z : Edge ι → ℕ) (n : ι → ℕ) :
    coeff z * (∏ i, gate (common z i) (n i)) = ∏ e, edgeFactor n e (z e) := by
  simp only [coeff,gate,edgeFactor,Fintype.prod_ite_zero,link_gate,prod_const_one,
    mul_ite,mul_one,mul_zero]

theorem one_pair {a b : ℕ} (ha : 0 < a) (hm : a ≤ M) :
    (∑ d ∈ Icc 1 M, if d ∣ a ∧ d ∣ b then mob d else 0) =
      if a.Coprime b then 1 else 0 := by
  have he := mob_sum ha (b:ℤ)
  simp only [Int.natCast_dvd_natCast,Int.natAbs_natCast,Nat.coprime_comm (n := b)] at he
  rw [← he,← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors,ne_eq,ha.ne',not_false_eq_true,
    and_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha,
    (Nat.le_of_dvd ha h.1).trans hm⟩,h⟩⟩

theorem sieve {n : ι → ℕ} (hn : ∀ i, 0 < n i) (hm : ∀ i, n i ≤ M) :
    (∑ z ∈ assignments ι (Icc 1 M), coeff z * (∏ i, gate (common z i) (n i))) =
      if PairwiseUnit n then 1 else 0 := by
  simp only [factors,assignments]
  rw [← prod_univ_sum (fun _ : Edge ι ↦ Icc 1 M) (edgeFactor n)]
  have he (e : Edge ι) : (∑ d ∈ Icc 1 M, edgeFactor n e d) =
      if (n e.1.1).Coprime (n e.1.2) then 1 else 0 := one_pair (hn _) (hm _)
  simp only [he,Fintype.prod_ite_zero,prod_const_one,PairwiseUnit.edges]

end Graph

end
end
end Axes
