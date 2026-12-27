module

public import ModularFractions.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The square sum associated to an incident star -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Graph

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {i : ι}
    {M p₀ r : ℕ} {T : Finset ℕ} {z : Edge ι → ℕ} {e : Edge ι}

def square (m M : ℕ) (f : ℕ → ℝ) :=
  ∑ r ∈ Icc 1 M, tau r ^ (m-1) * f r ^ 2

def length (m M : ℕ) (f : ℕ → ℝ) := √(square m M f)

theorem square_nn (m M : ℕ) (f : ℕ → ℝ) : 0 ≤ square m M f :=
  sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg (tau_nonneg r) _) (sq_nonneg _)

theorem length_sq (m M : ℕ) (f : ℕ → ℝ) : length m M f ^ 2 = square m M f :=
  Real.sq_sqrt (square_nn _ _ _)

theorem fiber (ht : ∀ d ∈ T, 0 < d) {f : ℕ → ℝ} (hf : ∀ r, M < r → f r = 0)
    (i : ι) :
    ∑ z ∈ grid T (starSet i) (fun _ ↦ 1), f (common z i) ^ 2 ≤
      square (Fintype.card ι) M f := by
  let G := grid T (starSet i) (fun _ ↦ 1)
  let A := G.filter (fun z ↦ common z i ≤ M)
  have he : ∑ z ∈ G, f (common z i)^2 = ∑ z ∈ A, f (common z i)^2 := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro z hz h
    have hu : M < common z i := not_le.mp (fun h' ↦ h (mem_filter.mpr ⟨hz,h'⟩))
    rw [hf _ hu,zero_pow (by decide : 2 ≠ 0)]
  have hr : ∀ z ∈ A, common z i ∈ Icc 1 M := fun z hz ↦
    mem_Icc.mpr ⟨common_pos ht (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  rw [he,← sum_fiberwise_of_maps_to (g := fun z ↦ common z i) hr,square]
  refine sum_le_sum fun r h ↦ ?_
  have h₁ := (mem_Icc.mp h).1
  let U := A.filter (fun z ↦ common z i = r)
  have hu : U ⊆ G.filter (fun z ↦ common z i = r) :=
    filter_subset_filter _ (filter_subset _ _)
  have ha := (Nat.cast_le.mpr (card_le_card hu)).trans (labels_le h₁ T i)
  refine le_trans (b := ∑ _ ∈ U, f r^2) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun z hz ↦ by rw [(mem_filter.mp hz).2])
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

theorem contract (ht : ∀ d ∈ T, 0 < d) (F : ι → ℕ → ℝ)
    (hf : ∀ i r, M < r → F i r = 0) (hn : ∀ i r, 0 ≤ F i r) :
    (∑ z ∈ Fintype.piFinset (fun _ : Edge ι ↦ T), ∏ i, F i (common z i)) ≤
      ∏ i, length (Fintype.card ι) M (F i) := by
  have he : localRows first second (fun i z ↦ F i (common z i)) := by
    intro i e z d h
    exact congrArg (F i) (common_local i h z d)
  refine (contraction univ T (fun _ ↦ 1) first second (fun _ ↦ mem_univ _)
    (fun _ ↦ mem_univ _) (fun e ↦ ne_of_lt e.property) _ he
    (fun i z ↦ hn i (common z i))).trans ?_
  exact prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun i _ ↦ Real.sqrt_le_sqrt (fiber ht (hf i) i))

end Graph

end
end
end Axes
