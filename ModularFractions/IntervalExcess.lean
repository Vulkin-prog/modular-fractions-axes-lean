module

public import ModularFractions.MomentLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Excess on all intervals, with the maximum over residue classes inside the dyadic sum -/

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

def excess (X A : ℝ) (q r : ℕ) :=
  sSup {t : ℝ | t = 0 ∨ ∃ u v I, Interval X u v I ∧
    t = max (((primes q r I).ncard:ℝ) - A*mass X q u v) 0}

def maxExcess (X A : ℝ) (q : ℕ) :=
  if h : (Bilinear.reduced q).Nonempty then
    (Bilinear.reduced q).sup' h (excess X A q)
  else 0

theorem excess_le {H : ℝ} (h : Deviations X z A B H q) (hh : 0 ≤ H) :
    maxExcess X A q ≤ H := by
  unfold maxExcess
  split
  · apply Finset.sup'_le
    intro r hr
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro u (rfl|⟨a,b,I,hI,rfl⟩)
    · exact hh
    exact max_le (by linarith [h.upper (Bilinear.mem_reduced.mp hr).2 hI]) hh
  exact hh

theorem total_excess (h : Branch k ω) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      (∑ q ∈ dyad (X^ω), maxExcess X (2/level k ω + ε) q) ≤ 8*X^(1-c) := by
  obtain ⟨b,hb,hb',hz,ht,hu,_⟩ := choose_level h.positive (z := level k ω/3)
    (by linarith [h.positive]) (by linarith [h.positive]) he
  obtain ⟨σ,hs⟩ := h.choose hb hb'
  have hp := hs.saving
  obtain ⟨c,hc,hu'⟩ := exists_between ((by positivity : 0 < σ/16).trans_le
    (Bilinear.one_sixteenth h.size hs.saving))
  refine ⟨c,hc,?_⟩
  filter_upwards [hs.joint hz ht hc hu' (by positivity : 0 < ε/2),
    eventually_ge_atTop (1:ℝ)] with X hw hx
  obtain ⟨F,hF,hS,hq⟩ := hw
  refine le_trans (sum_le_sum fun q hq' ↦ ?_) hS
  refine excess_le (B := lower b (level k ω/3) - ε/2) (z := X^(level k ω/3))
    ⟨?_,(hq q hq').lower⟩ (hF q)
  intro r u v I hr hI
  exact ((hq q hq').upper hr hI).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hu (mass_nn hx hI.order q)) _)

end BrunTitchmarsh

end
end
end Axes
