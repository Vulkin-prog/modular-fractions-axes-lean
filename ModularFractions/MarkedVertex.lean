module

public import ModularFractions.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling every nontrivial edge labelling by one marked star -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Graph

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {i : ι}
    {M p₀ r : ℕ} {T : Finset ℕ} {z : Edge ι → ℕ} {e : Edge ι}

def assignments (ι : Type*) [LinearOrder ι] [Fintype ι] (T : Finset ℕ) :=
  Fintype.piFinset (fun _ : Edge ι ↦ T)

theorem one_mem (ι : Type*) [LinearOrder ι] [Fintype ι] (ht : 1 ∈ T) :
    (1 : Edge ι → ℕ) ∈ assignments ι T := Fintype.mem_piFinset.mpr fun _ ↦ ht

theorem common_one (i : ι) : common 1 i = 1 :=
  Nat.eq_one_of_dvd_one (common_dvd.mpr fun _ _ ↦ dvd_rfl)

theorem marked (hz : z ≠ 1) : ∃ i, common z i ≠ 1 := by
  by_contra! h
  apply hz
  funext e
  have hd : z e ∣ common z (first e) :=
    dvd_lcm (mem_star.mpr (Or.inl rfl) : e ∈ starSet (first e))
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

def markedRows (f g : ℕ → ℝ) (i j : ι) := if j = i then g else f

theorem marked_product (f g : ℕ → ℝ) (i : ι) (m M : ℕ) :
    ∏ j, length m M (markedRows f g i j) =
      length m M g * length m M f ^ (Fintype.card ι - 1) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [markedRows,ite_true]
  congr 1
  refine (prod_congr (s₂ := univ.erase i) (g := fun _ ↦ length m M f) rfl ?_).trans ?_
  · intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1]
  rw [prod_const,card_erase_of_mem (mem_univ i),card_univ]

theorem marked_sum {f g : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (he : ∀ r, r ≠ 1 → f r ≤ g r) (hz : z ≠ 1) :
    (∏ i, f (common z i)) ≤ ∑ i, ∏ j, markedRows f g i j (common z j) := by
  obtain ⟨i,hi⟩ := marked hz
  have hn (i j : ι) (r : ℕ) : 0 ≤ markedRows f g i j r := by
    unfold markedRows
    split <;> first | exact hf _ | exact hg _
  refine le_trans ?_ (single_le_sum (f := fun i ↦ ∏ j, markedRows f g i j (common z j))
    (fun j _ ↦ prod_nonneg (fun d _ ↦ hn j d _)) (mem_univ i))
  refine prod_le_prod₀ (fun _ _ ↦ hf _) ?_
  intro j _
  unfold markedRows
  split
  next h => subst j; exact he _ hi
  · exact le_rfl

theorem marked_contraction (ι : Type*) [LinearOrder ι] [Fintype ι]
    (ht : ∀ d ∈ T, 0 < d) {f g : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (he : ∀ r, r ≠ 1 → f r ≤ g r)
    (hm : ∀ r, M < r → f r = 0) (hn : ∀ r, M < r → g r = 0) :
    (∑ z ∈ (assignments ι T).erase 1, ∏ i, f (common z i)) ≤
      Fintype.card ι * (length (Fintype.card ι) M g *
        length (Fintype.card ι) M f ^ (Fintype.card ι - 1)) := by
  refine (sum_le_sum (fun z hz ↦ marked_sum hf hg he (mem_erase.mp hz).1)).trans ?_
  rw [sum_comm]
  have h₁ (i j : ι) (r : ℕ) : 0 ≤ markedRows f g i j r := by
    unfold markedRows
    split <;> first | exact hf _ | exact hg _
  have h₂ (i j : ι) (r : ℕ) (hr : M < r) : markedRows f g i j r = 0 := by
    unfold markedRows
    split <;> first | exact hm _ hr | exact hn _ hr
  have hh (i : ι) (_ : i ∈ univ) := (sum_le_sum_of_subset_of_nonneg
    (erase_subset 1 (assignments ι T)) (f := fun z ↦ ∏ j, markedRows f g i j (common z j))
    (fun z _ _ ↦ prod_nonneg (fun j _ ↦ h₁ i j _))).trans
      ((contract ht _ (h₂ i) (h₁ i)).trans_eq (marked_product f g i _ _))
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

end Graph

end
end
end Axes
