module

public import ModularFractions.Reproduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The section at real frequency zero, without truncating the Fourier integral -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

theorem power_pair (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A^(m-1) * B ≤ A^m + B^m := by
  rcases le_total A B with h|h
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA h (m-1)) hB
    rw [← pow_succ,Nat.sub_add_cancel hm] at hh
    exact hh.trans (le_add_of_nonneg_left (pow_nonneg hA _))
  have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hA (m-1))
  rw [← pow_succ,Nat.sub_add_cancel hm] at hh
  exact hh.trans (le_add_of_nonneg_right (pow_nonneg hB _))

theorem section_weight {g f : ℝ → ℂ} (hm : 0 < m) (hD : 0 < D)
    (hd : ∀ t, ‖g t‖ ≤ D * decay 4 t)
    (hi : Integrable fun t ↦ decay 4 t * ‖f t‖^m) :
    ‖∫ t, f t * g t‖^m ≤ D * (1+D*decayMass 4)^m * ∫ t, decay 4 t * ‖f t‖^m := by
  let A := ‖∫ t, f t * g t‖
  let R := 1 + D*decayMass 4
  have hn : 0 ≤ A := norm_nonneg _
  have hr : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hD.le (decayMass_nn 4))
  have hh : R * A^m ≤ D * A^m * decayMass 4 +
      D * R^m * ∫ t, decay 4 t * ‖f t‖^m := by
    have hu : A ≤ ∫ t, ‖f t * g t‖ := norm_integral_le_integral_norm _
    rw [show R * A^m = A^(m-1)*R*A by rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel hm];ring]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [decayMass,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    have h₁ := (decay_int (by decide : 2 ≤ 4)).const_mul (D * A^m)
    have h₂ := hi.const_mul (D * R^m)
    rw [← integral_add h₁ h₂]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦
      mul_nonneg (by positivity) (norm_nonneg _)) (h₁.add h₂) (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd t) (norm_nonneg _))
      (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_right (power_pair hm hn (show 0 ≤ R*‖f t‖ by positivity))
      (mul_nonneg hD.le (decay_pos 4 t).le)
    rw [mul_pow] at he
    linarith only [he]
  unfold R at hh
  change A^m ≤ _
  linarith only [hh]

theorem single_frequency (hk : 0 < k) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ),
      ‖s.F a q x 0 1‖^(2*k) ≤ B*s.singlePower a q x 1 k := by
  obtain ⟨g,D,hD,hi,hd,hg⟩ := reproducer
  have h := decayMass_nn 4
  refine ⟨D * (1+D*decayMass 4)^(2*k), by positivity, ?_⟩
  intro s a q x
  have hh := s.power_integrable a q x 1 (2*k) (by decide : 2 ≤ 4)
  simp only [one_mul] at hh
  rw [s.reproduce a q x hi hg]
  simpa only [singlePower,one_mul] using section_weight (f := fun t ↦ s.F a q x t 1)
    (by omega : 0 < 2*k) hD hd hh

end Shape

end
end
end Axes
