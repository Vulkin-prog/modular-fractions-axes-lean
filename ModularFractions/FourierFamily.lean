module

public import ModularFractions.TwoVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform decay for both real frequencies in the divisor switch -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℂ} {K : Set E} {C : ℝ}

/-- Joint smoothness, with both supports controlled on compact parameter sets. -/
structure Family (K : Set E) (C : ℝ) (f : E → ℝ → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (fun v : (E × ℝ) × ℝ ↦ f v.1.1 v.1.2 v.2)
  compact : IsCompact K
  support : ∀ p ∈ K, ∀ x y, f p x y ≠ 0 → x ∈ slab C ∧ y ∈ slab C

namespace Family

theorem flip (h : Family K C f) : Family K C (fun p y x ↦ f p x y) :=
  ⟨h.smooth.comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd),
    h.compact,fun p hp x y he ↦ (h.support p hp y x he).symm⟩

theorem member (h : Family K C f) {p : E} (hp : p ∈ K) : Within C (f p) :=
  ⟨h.smooth.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd),
    h.support p hp⟩

theorem inner_decay (h : Family K C f) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ K, ∀ x w, ‖inside (f p) w x‖ ≤ B * decay k w := by
  let G (q : E × ℝ) := f q.1 q.2
  obtain ⟨B,hB,hb⟩ := transform_bound (f := G) (C := C) h.smooth
    (h.compact.prod (slab_compact C))
    (fun q hq y hy ↦ Classical.byContradiction fun he ↦ hy (h.support _ hq.1 _ _ he).2) k
  refine ⟨B,hB, fun p hp x w ↦ ?_⟩
  by_cases hx : x ∈ slab C
  · exact normalized (hb (p,x) ⟨hp,hx⟩ w)
  · rw [(h.member hp).inner_support w _ hx, norm_zero]
    exact mul_nonneg hB (decay_pos _ _).le

theorem right_decay (h : Family K C f) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ K, ∀ u w, ‖pairFT (f p) u w‖ ≤ B * decay k w := by
  obtain ⟨B,hB,hb⟩ := h.inner_decay k
  refine ⟨B * volume.real (slab C),by positivity,fun p hp u w ↦ ?_⟩
  apply (Real.norm_fourier_le_integral_norm (inside (f p) w) u).trans
  rw [mul_right_comm B]
  apply box_bound ((h.member hp).inner_support w)
  exact fun x _ ↦ hb p hp x w

/-- Two separate integrations by parts give a product bound. No mixed derivatives
under a parameter integral are needed. -/
theorem rapid (h : Family K C f) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ p ∈ K, ∀ u w,
      ‖pairFT (f p) u w‖ ≤ B * decay k w * decay k u := by
  obtain ⟨R,hR,hr⟩ := h.right_decay (k+k)
  obtain ⟨L,hL,hl⟩ := h.flip.right_decay (k+k)
  refine ⟨max R L,le_max_of_le_left hR,fun p hp u w ↦ ?_⟩
  have H (x : ℝ) : decay (k+k) x = decay k x * decay k x := by
    simp [decay,pow_add]
  rcases le_total (decay k w) (decay k u) with he|he
  · apply (hr p hp u w).trans
    rw [H,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (decay_pos _ _).le)
      he (decay_pos _ _).le (mul_nonneg (le_max_of_le_left hR) (decay_pos _ _).le)
  · rw [(h.member hp).flip_ft]
    apply (hl p hp w u).trans
    rw [H,← mul_assoc,mul_right_comm (max R L)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (decay_pos _ _).le)
      he (decay_pos _ _).le (mul_nonneg (le_max_of_le_left hR) (decay_pos _ _).le)

end Family

end Signals

end
end
end Axes
