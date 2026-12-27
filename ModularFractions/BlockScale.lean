module

public import ModularFractions.BlockBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One polynomial scale for all complementary blocks -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {a : ArrayRows} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

def envelope (s : Shape) (j : ℕ) (M Q T : ℝ) :=
  (M+4) * s.scale Q T^(2*j+2)

theorem power_scale (s : Shape) (j : ℕ) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) :
    s.scale Q T ≤ s.scale Q T^(2*j+2) :=
  le_self_pow₀ (one_le_two.trans (s.scale_two (by linarith) (by linarith))) (by omega)

theorem envelope_size (s : Shape) (j : ℕ) (hm : 1 ≤ M) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) :
    s.scale Q T ≤ s.envelope j M Q T := by
  have ha := s.scale_pos (show 0 < Q by linarith) (show 0 < T by linarith)
  exact (s.power_scale j hq ht).trans (le_mul_of_one_le_left (by positivity) (by linarith))

theorem envelope_floor (s : Shape) (j : ℕ) (hm : 1 ≤ M) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) :
    (⌊M*(s.switchScale j Q/T)⌋₊:ℝ) ≤ s.envelope j M Q T := by
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := by linarith
  have hm' : 0 < M := by linarith
  have hu := s.shift_pos j hq'
  have ha := s.scale_pos hq' ht'
  refine (Nat.floor_le (by positivity)).trans ?_
  exact mul_le_mul (by linarith : M ≤ M+4) ((div_le_self hu.le ht).trans
    (LargeScale.of_domain s j hq ht).shift) (by positivity) (by positivity)

theorem envelope_block (s : Shape) (j : ℕ) (hq : 1/2 ≤ Q) (hd : 1/2 ≤ D)
    (h : Block M D (s.switchScale j Q) T) :
    s.scale D (time D (s.switchScale j Q)) ≤ s.envelope j M Q T := by
  let X := s.scale Q T^(2*j+2)
  have ht := h.begin
  have hm := zero_lt_one.trans_le h.size
  have hu : s.switchScale j Q ≤ X := (LargeScale.of_domain s j hq ht).shift
  have hs : s.scale Q T ≤ X := s.power_scale j hq ht
  have hx : 2 ≤ X := (s.scale_two (by linarith) (by linarith)).trans hs
  have he : D ≤ M*X := (le_mul_of_one_le_right h.lower.le ht).trans
    (h.active.trans (mul_le_mul_of_nonneg_left hu hm.le))
  have hf : time D (s.switchScale j Q) ≤ 2*X := by
    refine max_le (by linarith) ((div_le_iff₀ h.lower).mpr ?_)
    nlinarith
  change _ ≤ (M+4)*X
  rw [scale] at hs ⊢
  linarith

end Shape

end
end
end Axes
