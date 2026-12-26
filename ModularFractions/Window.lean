module

public import ModularFractions.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integer points of a bounded interval, with arbitrary endpoints -/

namespace Axes
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

/-- Only the integer points and their diameter matter in the count. -/
structure Window (Z : ℝ) (S : Finset ℤ) : Prop where
  between : ∀ i ∈ S, ∀ j ∈ S, ∀ k : ℤ, i ≤ k → k ≤ j → k ∈ S
  width : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) - j ≤ Z

def integerPoints (H : ℝ) (I : Set ℝ) := (box H).filter fun i ↦ (↑(i:ℤ):ℝ) ∈ I

theorem mem_integerPoints {H : ℝ} {I : Set ℝ} {i : ℤ} :
    i ∈ integerPoints H I ↔ |(i:ℝ)| ≤ H ∧ (i:ℝ) ∈ I := by
  rw [integerPoints,mem_filter,mem_box]

theorem real_window {Z : ℝ} {I : Set ℝ} (hc : I.OrdConnected)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x-y ≤ Z) (H : ℝ) : Window Z (integerPoints H I) := by
  refine ⟨?_,fun i hi j hj ↦ hd _ (mem_integerPoints.mp hi).2 _ (mem_integerPoints.mp hj).2⟩
  intro i hi j hj k hik hkj
  obtain ⟨h1,h2⟩ := mem_integerPoints.mp hi
  obtain ⟨h3,h4⟩ := mem_integerPoints.mp hj
  have ha := (Int.cast_le (R := ℝ)).mpr hik
  have hb := (Int.cast_le (R := ℝ)).mpr hkj
  exact mem_integerPoints.mpr ⟨abs_le.mpr ⟨(abs_le.mp h1).1.trans ha,
    hb.trans (abs_le.mp h3).2⟩,hc.out h2 h4 ⟨ha,hb⟩⟩

def pulse (S : Finset ℤ) (i : ℤ) : ℂ := if i ∈ S then 1 else 0

def intervalSum (S : Finset ℤ) (α : ℝ) := ∑ i ∈ S, phase (i * α)

theorem pulse_norm (S : Finset ℤ) (i : ℤ) : ‖pulse S i‖ ≤ 1 := by
  unfold pulse
  split <;> simp

theorem pulse_diff (S : Finset ℤ) (i : ℤ) : ‖pulse S (i+1) - pulse S i‖ ≤ 1 := by
  unfold pulse
  split_ifs <;> simp

variable {Z : ℝ} {S : Finset ℤ}

theorem Window.variation (h : Window Z S) : Variation (pulse S) 3 := by
  intro m U
  have he : ∑ j ∈ U, ‖pulse S (j+1) - pulse S j‖ ≤ 2 := by
    obtain h0 | hs := S.eq_empty_or_nonempty
    · simp [pulse,h0]
    let V : Finset ℤ := {S.min' hs-1,S.max' hs}
    have hc : V.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have hg : ∀ i ∈ U, ‖pulse S (i+1) - pulse S i‖ ≠ 0 → i ∈ V := by
      intro i _ hi
      simp only [V,mem_insert,mem_singleton]
      by_cases h1 : i ∈ S
      · have h2 : i+1 ∉ S := fun h2 ↦ hi (by simp [pulse,h1,h2])
        right
        exact (S.le_max' _ h1).eq_of_not_lt (fun hin ↦ h2
          (h.between _ h1 _ (S.max'_mem hs) _ (by omega) (by omega)))
      · have h2 : i+1 ∈ S := by
          by_contra hn
          exact hi (by simp [pulse,h1,hn])
        left
        have hle := S.min'_le _ h2
        have hlt : i < S.min' hs := lt_of_not_ge (fun he' ↦ h1
          (h.between _ (S.min'_mem hs) _ h2 _ he' (by omega)))
        omega
    rw [← sum_filter_of_ne hg]
    refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun i _ ↦ pulse_diff S i).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    have hc' := (card_le_card (show U.filter (· ∈ V) ⊆ V from
      fun _ hi ↦ (mem_filter.mp hi).2)).trans hc
    exact_mod_cast hc'
  linarith only [pulse_norm S m,he]

theorem Window.sum_gap (h : Window Z S) (α : ℝ) :
    4 * nearDist α * ‖intervalSum S α‖ ≤ 3 := by
  have hh : Supported S (pulse S) := by
    intro i hi
    by_contra he
    exact hi (by simp [pulse,he])
  have he : wave S (pulse S) α = intervalSum S α :=
    sum_congr rfl fun i hi ↦ by simp [pulse,hi]
  rw [← he]
  exact h.variation.wave_gap hh α

theorem Window.sum_cap (h : Window Z S) (hz : 1 ≤ Z) (α : ℝ) :
    ‖intervalSum S α‖ ≤ 2 * Z := by
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm, sum_const,nsmul_eq_mul,mul_one]
  exact (card_diameter (zero_le_one.trans hz) h.width).trans (by linarith)

end
end
end Axes
