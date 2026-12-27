module

public import ModularFractions.ListHull
public import ModularFractions.EdgeFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual Fourier weight satisfies the hypotheses of the divisor switch -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {b : Fin (2*k) → ArrayRows} {Φ : ℝ → ℂ}
  {W : ℝ → ℝ} {M c T Q C : ℝ}

structure Profile (Φ : ℝ → ℂ) (M c : ℝ) : Prop where
  size : 1 ≤ c
  upper : ∀ t, ‖Φ t‖ ≤ M
  reach : ∀ t, Φ t ≠ 0 → |t| ≤ c

def pairWeight (s : Shape) (b : Fin (2*k) → ArrayRows) (Φ : ℝ → ℂ) (T : ℝ)
    (p : Fin (2*k) → ℕ × ℤ) :=
  if PairwiseUnit (fun i ↦ (p i).1) then rowsWeight b p * Φ (-T*s.y p) else 0

theorem Profile.nonneg (h : Profile Φ M c) : 0 ≤ M := (norm_nonneg _).trans (h.upper 0)

theorem Profile.restricted (h : Profile Φ M c) (hb : ∀ i, s.Rows (b i)) (ht : 0 < T) :
    s.Restricted (s.hulls b) (s.pairWeight b Φ T) M c T := by
  constructor
  · intro p hp
    rw [pairWeight]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (rowsWeight_le hb (range_of_list hp))).trans
        (h.upper _)
    · simpa only [norm_zero] using h.nonneg
  · intro p hp he
    rw [pairWeight] at he
    split at he
    · rename_i hd
      exact ⟨(range_of_list hp).large, rowsWeight_unit (left_ne_zero_of_mul he), hd⟩
    · exact (he rfl).elim
  · intro p _ he
    have hu : Φ (-T*s.y p) ≠ 0 := by
      intro hx
      exact he (by simp only [pairWeight,hx,mul_zero,ite_self])
    have hv := h.reach _ hu
    rwa [abs_mul, abs_neg, abs_of_pos ht, ← le_div_iff₀' ht] at hv

theorem Profile.compare (h : Profile Φ M c) (hW : Cutoff C W)
    (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T →
      ∀ b : Fin (2*k) → ArrayRows, (∀ i, s.Rows (b i)) →
      ‖(∑ p ∈ s.lists (s.hulls b), s.pairWeight b Φ T p * switchSum C W Q p) -
        ∑ p ∈ s.lists (s.hulls b), s.pairWeight b Φ T p * shiftedSum C W Q p‖ ≤
        M * B * s.scale Q T ^ ε * s.budget Q T k := by
  obtain ⟨B,hb,hc⟩ := weighted_switch hW hk h.size he
  exact ⟨B,hb,fun s Q T hq ht b ha ↦ hc s Q T M hq ht h.nonneg (s.hulls b)
    (hulls_windows ha) _ (h.restricted ha (zero_lt_one.trans_le ht))⟩

end Shape

end
end
end Axes
