module

public import ModularFractions.BlockEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 6.1 for arbitrary rows and an arbitrary smooth frequency profile -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m : ℕ} {s : Shape} {b : Fin (2*k) → ArrayRows}
    {a : ArrayRows} {f : Fin (2*k) → ℕ → ℂ} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε δ R Y w u P : ℝ} {L : Finset ℕ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ}

theorem Profile.after_switch (h : Profile Φ M c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hk : 0 < k) (ih : Hybrid (k-1))
    (he : 0 < ε) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (b : Fin (2*k) → ArrayRows), (∀ i, s.Rows (b i)) →
      ∀ Q T, 1/2 ≤ Q → 1 ≤ T →
        ‖s.switchedPart b Φ T C W Q‖ ≤ B * s.scale Q T^ε * s.budget Q T k := by
  have hm := extent_one (2*k) hc.size h.size
  obtain ⟨δ,R,hd,hd',hR,hr⟩ := room (2*k) (expense (2*k)+1) hm (by omega) he
  obtain ⟨A,hA,hp'⟩ := ih.product hk hm hd hd'
  obtain ⟨B,hB,hb⟩ := h.to_product hp hw hc hk (by decide : 2 ≤ 6)
  refine ⟨2*B*A*R,by positivity,?_⟩
  intro s b ha Q T hq ht
  have hq' : 0 < Q := by linarith
  have hg := s.budget_pos hq' (zero_lt_one.trans_le ht) k
  obtain ⟨P,hP,hE⟩ := hr s Q T hq ht
  have hP' := hP.allowed.pos
  refine (hb s b ha Q T _ hq' ht (by positivity) (hp' s b ha Q T P hq ht hP)).trans ?_
  refine (mul_le_mul_of_nonneg_right (hP.count hc.size h.size hq ht) (by positivity)).trans ?_
  have hi := mul_le_mul_of_nonneg_left hE
    (by positivity : 0 ≤ 2*B*A*s.budget Q T k)
  rw [pow_succ] at hi
  exact le_trans (le_of_eq (by ring)) (hi.trans_eq (by ring))

/-- The contribution before switching, restricted to pairwise coprime denominators. -/
def coprimePart (s : Shape) (b : Fin (2*k) → ArrayRows) (Φ : ℝ → ℂ)
    (T C : ℝ) (W : ℝ → ℝ) (Q : ℝ) :=
  ∑ p ∈ s.lists (s.hulls b), s.pairWeight b Φ T p * switchSum C W Q p

/-- Proposition 6.1, under the preceding order of the sharp-window estimate. -/
theorem Profile.coprime (h : Profile Φ M c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hk : 0 < k) (ih : Hybrid (k-1))
    (he : 0 < ε) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (b : Fin (2*k) → ArrayRows), (∀ i, s.Rows (b i)) →
      ∀ Q T, 1/2 ≤ Q → 1 ≤ T →
        ‖s.coprimePart b Φ T C W Q‖ ≤ B * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨A,hA,ha⟩ := h.compare hc hk he
  obtain ⟨B,hB,hb⟩ := h.after_switch hp hw hc hk ih he
  refine ⟨M*A+B,add_nonneg (mul_nonneg h.nonneg hA) hB,?_⟩
  intro s b hr Q T hq ht
  have hu : ‖s.coprimePart b Φ T C W Q - s.switchedPart b Φ T C W Q‖ ≤
      M * A * s.scale Q T^ε * s.budget Q T k := ha s Q T hq ht b hr
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hu (hb s b hr Q T hq ht)).trans_eq
    (by ring))

end Shape

end
end
end Axes
