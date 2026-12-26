module

public import ModularFractions.PairCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairwise coprimality via an explicit average over a finite product -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {M : ℕ}

abbrev Edge (ι : Type*) [LinearOrder ι] := {e : ι × ι // e.1 < e.2}

def colors (ι : Type*) [LinearOrder ι] [Fintype ι] (M : ℕ) :=
  Fintype.piFinset (fun _ : Edge ι ↦ range M)

theorem colors_card (ι : Type*) [LinearOrder ι] [Fintype ι] (M : ℕ) :
    (colors ι M).card = M ^ Fintype.card (Edge ι) := by
  simp only [colors,Fintype.card_piFinset,card_range,prod_const,card_univ]

def incidence (e : Edge ι) (i : ι) : Prop := e.1.1 = i ∨ e.1.2 = i

def rowFactor (M : ℕ) (u : Edge ι → ℕ) (i : ι) (n : ℕ) :=
  ∏ e : Edge ι, (if e.1.1 = i then leftFactor M (u e) n else 1) *
    (if e.1.2 = i then rightFactor M (u e) n else 1)

theorem incidence_card (i : ι) :
    (univ.filter (fun e : Edge ι ↦ incidence e i)).card ≤ Fintype.card ι - 1 := by
  let f (e : Edge ι) := if e.1.1 = i then e.1.2 else e.1.1
  have hh : (univ.erase i).card = Fintype.card ι - 1 := by simp
  rw [← hh]
  refine card_le_card_of_injOn f ?_ ?_
  · intro e he
    simp only [mem_coe,mem_erase,mem_univ,and_true]
    unfold f
    split
    · exact fun he' ↦ (ne_of_lt e.property) (by grind)
    · assumption
  · intro e he d hd h
    simp only [mem_coe,incidence] at he hd
    unfold f at h
    have := e.property
    have := d.property
    apply Subtype.ext
    apply Prod.ext <;> grind

theorem rowFactor_bound (M : ℕ) (u : Edge ι → ℕ) (i : ι) {n : ℕ} (hn : 0 < n) :
    ‖rowFactor M u i n‖ ≤ tau n ^ (Fintype.card ι - 1) := by
  have ht := one_le_tau hn
  rw [rowFactor,norm_prod]
  refine le_trans (b := ∏ e : Edge ι, if incidence e i then tau n else 1) ?_ ?_
  · refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ ?_
    have he := ne_of_lt e.property
    by_cases h : e.1.1 = i
    · have h' : e.1.2 ≠ i := fun hi ↦ he (h.trans hi.symm)
      simp only [incidence,h,h',true_or,ite_true,ite_false,mul_one]
      exact leftFactor_bound _ _ _
    by_cases h' : e.1.2 = i
    · simp only [incidence,h,h',false_or,ite_true,ite_false,one_mul]
      exact rightFactor_bound _ _ _
    simp [incidence,h,h']
  · rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ ht (incidence_card i)

theorem rowFactor_product (M : ℕ) (u : Edge ι → ℕ) (n : ι → ℕ) :
    (∏ i, rowFactor M u i (n i)) =
      ∏ e : Edge ι, leftFactor M (u e) (n e.1.1) * rightFactor M (u e) (n e.1.2) := by
  unfold rowFactor
  rw [prod_comm]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [prod_mul_distrib,Fintype.prod_ite_eq,Fintype.prod_ite_eq]

def PairwiseUnit (n : ι → ℕ) := ∀ i j, i ≠ j → (n i).Coprime (n j)

omit [Fintype ι] in
theorem PairwiseUnit.edges {n : ι → ℕ} :
    PairwiseUnit n ↔ ∀ e : Edge ι, (n e.1.1).Coprime (n e.1.2) := by
  constructor
  · exact fun h e ↦ h _ _ e.2.ne
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact h ⟨(i,j),h'⟩
    · exact (h ⟨(j,i),h'⟩).symm

theorem pair_average {n : ι → ℕ} (hn : ∀ i, 0 < n i) (hm : ∀ i, n i < M) :
    (∑ u ∈ colors ι M, ∏ i, rowFactor M u i (n i)) =
      if PairwiseUnit n then ((colors ι M).card:ℂ) else 0 := by
  let f (e : Edge ι) (x : ℕ) :=
    leftFactor M x (n e.1.1) * rightFactor M x (n e.1.2)
  simp only [rowFactor_product]
  rw [colors, ← prod_univ_sum (fun _ : Edge ι ↦ range M) f]
  by_cases h : PairwiseUnit n
  · rw [ite_eq_left h]
    have he (e : Edge ι) : ∑ x ∈ range M, f e x = (M:ℂ) := by
      unfold f
      rw [pair_character (hn _) (hn _) (hm _) (hm _), ite_eq_left (PairwiseUnit.edges.mp h e),
        mul_one]
    simp only [he,prod_const,card_univ, Fintype.card_piFinset,card_range,Nat.cast_pow]
  · rw [ite_eq_right h]
    obtain ⟨e,he⟩ := not_forall.mp (mt PairwiseUnit.edges.mpr h)
    apply prod_eq_zero (mem_univ e)
    unfold f
    rw [pair_character (hn _) (hn _) (hm _) (hm _),ite_eq_right he,mul_zero]

end
end
end Axes
