module

public import ModularFractions.MomentLimit
public import ModularFractions.MomentCurve
public import ModularFractions.MomentOptimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Brun–Titchmarsh bound and the lower bound on the same moduli -/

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

/-- Theorem 1.1, with the factor 8 in the size of the exceptional set. -/
theorem prime_bound (h : Branch k ω) (he : 0 < ε) :
    (2/level k ω ≤ 2/(1-ω)-2/(5*ω-1) ∧ 2/(1-ω)-2/(5*ω-1) < 2/(1-ω)-1/2) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad (X^ω) ∧ (S.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧ ∀ q ∈ dyad (X^ω), q ∉ S →
        ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → X^(1-δ) ≤ v-u →
          ((primes q r I).ncard:ℝ) ≤ (2/level k ω + ε)*mass X q u v := by
  obtain ⟨δ,hd,hs⟩ := extended h (z := level k ω/3)
    (by linarith [h.positive]) (by linarith [h.positive]) he
  refine ⟨h.curve,δ,hd,?_⟩
  filter_upwards [hs] with X hw
  obtain ⟨S,hS,hc,hq⟩ := hw
  exact ⟨S,hS,hc,fun q hq' hn _ _ _ _ hr hI hi ↦ (hq q hq' hn hr hI hi).1⟩

/-- Theorem 1.2. The exceptional set is common to the two inequalities. -/
theorem rough_bound (h : Branch k ω) (hz : level k ω/3 ≤ z) (ht : z < level k ω/2)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∃ S : Finset ℕ,
      S ⊆ dyad (X^ω) ∧ (S.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧ ∀ q ∈ dyad (X^ω), q ∉ S →
        ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → X^(1-δ) ≤ v-u →
          ((primes q r I).ncard:ℝ) ≤ (2/level k ω + ε)*mass X q u v ∧
          (2/level k ω*log (level k ω/z-1)-ε)*mass X q u v ≤
            ((Rosser.rough q r I (X^z)).ncard:ℝ) :=
  extended h (by linarith [h.positive] : level k ω/4 ≤ z) ht he

end BrunTitchmarsh

end
end
end Axes
