module

public import ModularFractions.EdgeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisor labels at a vertex and the number of incident assignments -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Graph

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {i : ι}
    {M p₀ r : ℕ} {T : Finset ℕ} {z : Edge ι → ℕ} {e : Edge ι}

def first (e : Edge ι) := e.1.1
def second (e : Edge ι) := e.1.2

def starSet (i : ι) := (univ : Finset (Edge ι)).filter (touches first second i)

theorem mem_star : e ∈ starSet i ↔ i = first e ∨ i = second e := by
  simp [starSet,touches]

theorem star_card (i : ι) : (starSet i).card ≤ Fintype.card ι - 1 := by
  have he : starSet i = univ.filter (fun e : Edge ι ↦ incidence e i) := by
    ext e
    rw [mem_star,Finset.mem_filter]
    simp only [mem_univ,true_and,incidence,first,second]
    grind
  rw [he]
  exact incidence_card i

def common (z : Edge ι → ℕ) (i : ι) := (starSet i).lcm z

theorem common_local (i : ι) (h : ¬ touches first second i e) (z : Edge ι → ℕ)
    (d : ℕ) : common (Function.update z e d) i = common z i := by
  apply lcm_congr rfl
  intro u hu
  exact Function.update_of_ne (by rintro rfl; exact h (mem_filter.mp hu).2) _ _

theorem common_dvd : common z i ∣ r ↔ ∀ e ∈ starSet i, z e ∣ r :=
  lcm_dvd_iff

theorem common_pos (ht : ∀ d ∈ T, 0 < d)
    (hz : z ∈ grid T (starSet i) (fun _ ↦ 1)) : 0 < common z i := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro e he
  exact (ht _ (by simpa only [he,ite_true] using mem_grid.mp hz e)).ne'

theorem labels_le (hr : 0 < r) (T : Finset ℕ) (i : ι) :
    (((grid T (starSet i) (fun _ ↦ 1)).filter (fun z ↦ common z i = r)).card:ℝ)
      ≤ tau r ^ (Fintype.card ι - 1) := by
  have h : (grid T (starSet i) (fun _ ↦ 1)).filter (fun z ↦ common z i = r) ⊆
      grid r.divisors (starSet i) (fun _ ↦ 1) := by
    intro z hz
    obtain ⟨hg,he⟩ := mem_filter.mp hz
    apply mem_grid.mpr
    intro e
    by_cases h : e ∈ starSet i
    · rw [ite_eq_left h,Nat.mem_divisors]
      exact ⟨he ▸ (dvd_lcm h : z e ∣ common z i),hr.ne'⟩
    simpa only [h,ite_false] using mem_grid.mp hg e
  refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
  have he : (grid r.divisors (starSet i) (fun _ ↦ 1)).card =
      r.divisors.card ^ (starSet i).card := by
    rw [grid,Fintype.card_piFinset,← prod_const]
    simp only [apply_ite Finset.card,card_singleton]
    rw [← prod_filter (s := univ) (fun e ↦ e ∈ starSet i) (fun _ ↦ r.divisors.card),
      filter_mem_eq_inter,univ_inter]
  rw [he,Nat.cast_pow]
  exact pow_le_pow_right₀ (one_le_tau hr) (star_card i)

end Graph

end
end
end Axes
