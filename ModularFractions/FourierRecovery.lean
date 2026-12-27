module

public import ModularFractions.FourierFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iterated inversion for the simultaneous separation of all rows -/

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

namespace Family

theorem curve_int (h : Family K C f) {p : E} (hp : p ∈ K) (x : ℝ) :
    Integrable (f p x) := by
  have hc : Continuous (f p x) :=
    (h.member hp).cont.comp (continuous_const.prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (slab_compact C)
      fun y hy ↦ (h.support p hp x y hy).2)

theorem slice_int (h : Family K C f) {p : E} (hp : p ∈ K) (x : ℝ) :
    Integrable (𝓕 (f p x)) := by
  obtain ⟨B,_,hb⟩ := h.inner_decay 2
  exact decay_integrable le_rfl (continuous_ft (h.curve_int hp x)) (hb p hp x)

theorem integrable_pair (h : Family K C f) {p : E} (hp : p ∈ K) (w : ℝ) :
    Integrable (fun u ↦ pairFT (f p) u w) := by
  obtain ⟨B,_,hb⟩ := h.rapid 2
  exact decay_integrable le_rfl (continuous_ft ((h.member hp).inner_int w))
    (fun u ↦ hb p hp u w)

theorem first_inversion (h : Family K C f) {p : E} (hp : p ∈ K) (w x : ℝ) :
    (∫ u, phase (u*x) * pairFT (f p) u w) = inside (f p) w x :=
  inversion ((h.member hp).inner_continuous w) ((h.member hp).inner_int w)
    (h.integrable_pair hp w) x

theorem exact_recovery (h : Family K C f) {p : E} (hp : p ∈ K) (x y : ℝ) :
    (∫ w, phase (w*y) * ∫ u, phase (u*x) * pairFT (f p) u w) = f p x y := by
  simp_rw [h.first_inversion hp, inside]
  exact inversion ((h.member hp).cont.comp (continuous_const.prodMk continuous_id))
    (h.curve_int hp x) (h.slice_int hp x) y

end Family

end Signals

end
end
end Axes
