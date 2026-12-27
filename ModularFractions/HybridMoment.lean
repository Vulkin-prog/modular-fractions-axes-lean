module

public import ModularFractions.WindowMoment
public import ModularFractions.Majorants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 4.1 for all orders and both measures -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open scoped SchwartzMap InnerProductSpace
variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

variable {φ : 𝓢(ℝ,ℝ)} {ψ : 𝓢(ℝ,ℂ)}

theorem window_step (hφ : ∀ u, 0 ≤ φ u) (hs : HasCompactSupport (testTransform φ))
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hk : 0 < k) (ih : Hybrid (k-1)) (he : 0 < ε) :
    ∃ D, 0 < D ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      windowValue φ T (s.testPacket a C Q W k) ≤ D * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨A,c,h⟩ := test_profile hs
  obtain ⟨B,hB,hm⟩ := window_moderate hc hW hφ (2*k)
  obtain ⟨D,hD,hd⟩ := h.induction_step (test_smooth φ) hw hc hW hk ih he hB
  have hc' := zero_le_one.trans hc.size
  refine ⟨D+1,by positivity,?_⟩
  intro s a Q T hq ht ha
  have hq' : 0 < Q := by linarith
  have ht' := zero_lt_one.trans_le ht
  rw [smooth_integral s a k hφ hW hc' hq' ht']
  refine (hd Q T (windowMeasure φ T) hq ht (window_characters hφ T)
    hc' hq' (hm hc' hq' ht') s a ha).trans ?_
  have hy := s.scale_pos hq' ht'
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (s.budget_pos hq' ht' _).le

theorem hybrid_all (k : ℕ) : Hybrid k := by
  induction k with
  | zero => exact hybrid_zero
  | succ k ih =>
    obtain ⟨φ,hφ,h₁,hs⟩ := exists_window
    obtain ⟨W,hw,hc,hW,h₂⟩ := exists_cutoff
    intro ε he
    obtain ⟨D,hD,hd⟩ := window_step hφ hs hw hc hW (Nat.succ_pos k) ih he
    refine ⟨D,hD,?_⟩
    intro s a Q T hq ht ha
    have ht' := zero_lt_one.trans_le ht
    exact (s.box_of_window a Q _ ht' hφ h₁).trans
      ((s.compare_windows a _ hφ hc hW h₂ (by linarith) ht').trans (hd s a Q T hq ht ha))

/-- The smooth-modulus assertion of Proposition 4.1. The weight need not dominate
the interval and the modulus cutoff need not be one on [1,2]. -/
theorem hybrid_smooth (hφ : ∀ u, 0 ≤ φ u) (hs : HasCompactSupport (testTransform φ))
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hk : 0 < k) (he : 0 < ε) :
    ∃ D, 0 < D ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      windowValue φ T (s.testPacket a C Q W k) ≤ D * s.scale Q T^ε * s.budget Q T k :=
  window_step hφ hs hw hc hW hk (hybrid_all _) he

/-- The sharp-modulus assertion of Proposition 4.1, with the original normalized
density. Nonnegativity suffices even without the majorization condition. -/
theorem hybrid_dyadic (hφ : ∀ u, 0 ≤ φ u) (hs : HasCompactSupport (testTransform φ))
    (hk : 0 < k) (he : 0 < ε) :
    ∃ D, 0 < D ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      windowValue φ T (s.packet a (dyad Q) k) ≤ D * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨W,hw,hc,hW,h₂⟩ := exists_cutoff
  obtain ⟨D,hD,hd⟩ := hybrid_smooth hφ hs hw hc hW hk he
  refine ⟨D,hD,?_⟩
  intro s a Q T hq ht ha
  exact (s.compare_windows a _ hφ hc hW h₂ (by linarith) (zero_lt_one.trans_le ht)).trans
    (hd s a Q T hq ht ha)

end Shape

end
end
end Axes
