module

public import ModularFractions.CommonSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common exceptional set even when the roughness cutoff is chosen after seeing each modulus -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

open Rosser

theorem rough_mono {I : Set ℝ} (hI : Interval X u v I) (hx : 1 ≤ X) (hz : z ≤ t)
    (q r : ℕ) :
    ((Rosser.rough q r I (X^t)).ncard:ℝ) ≤ ((Rosser.rough q r I (X^z)).ncard:ℝ) := by
  refine Nat.cast_le.mpr <| Set.ncard_le_ncard ?_ (hI.rough_finite ..)
  rintro n ⟨hn,hi,he,hp⟩
  exact ⟨hn,hi,he,(Real.rpow_le_rpow_of_exponent_le hx hz).trans hp⟩

/-- All four endpoint conventions, all classes and every cutoff in the closed range. -/
theorem uniform (h : Branch k ω) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      E ⊆ dyad (X^ω) ∧ (E.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧ ∀ q ∈ dyad (X^ω), q ∉ E →
        ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → X^(1-δ) ≤ v-u →
          ((primes q r I).ncard:ℝ) ≤ (2/level k ω + ε)*mass X q u v ∧
          ∀ z ∈ Set.Icc (level k ω/4) (level k ω/2),
            (lower (level k ω) z - ε)*mass X q u v ≤ ((Rosser.rough q r I (X^z)).ncard:ℝ) := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨S,hS,hU,hC⟩ := finite_cover h.positive he'
  obtain ⟨δ,hd,hδ⟩ := simultaneous h he' S hU
  refine ⟨δ,hd,?_⟩
  filter_upwards [hδ,eventually_ge_atTop (1:ℝ)] with X hw hx
  obtain ⟨E,hE,hE',hq⟩ := hw
  refine ⟨E,hE,hE',?_⟩
  intro q hq' hn r u v I hr hI hi
  have hh (t) (ht : t ∈ S) := hq q hq' hn t ht hr hI hi
  have hp := mass_nn hx hI.order q
  constructor
  · exact (hh _ hS).1.trans (mul_le_mul_of_nonneg_right (by linarith) hp)
  intro z hz
  obtain ⟨t,ht,ht'⟩ := hC z hz
  rcases ht' with h₁|⟨h₁,h₂⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp).trans (by positivity)
  exact (mul_le_mul_of_nonneg_right (by linarith) hp).trans
    ((hh t ht).2.trans (rough_mono hI hx h₁ q r))

end BrunTitchmarsh

end
end
end Axes
