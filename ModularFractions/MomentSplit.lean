module

public import ModularFractions.ListIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact sum of the separated and shared-denominator contributions -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {a : ArrayRows} {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℕ} {x : ℤ}

def smoothAverage (ν : Measure ℝ) [IsFiniteMeasure ν] (hC : 0 ≤ C)
    (hQ : 0 < Q) (hW : ∀ t, 0 ≤ W t) : Average where
  moduli := segment C Q
  positive := fun _ h ↦ ((mem_segment hC hQ).mp h).1
  weight := fun q ↦ W (q/Q)/q
  nonneg := fun _ _ ↦ div_nonneg (hW _) (Nat.cast_nonneg _)
  ν := ν
  finite := inferInstance

def expanded (s : Shape) (b : Fin k → ArrayRows) (Φ : ℝ → ℂ) (T C : ℝ) (W : ℝ → ℝ)
    (Q : ℝ) (p : Fin k → ℕ × ℤ) :=
  rowsWeight b p * Φ (-T*s.y p) * switchSum C W Q p

theorem Characters.full_sum (h : Characters ν Φ T)
    (ha : s.Rows a) (k : ℕ) (hC : 0 ≤ C) (hQ : 0 < Q) (hW : ∀ t, 0 ≤ W t) :
    (↑(s.moment (smoothAverage ν hC hQ hW) a 1 (2*k)) : ℂ) =
      ∑ p ∈ s.lists (s.hulls (doubled a k)), s.expanded (doubled a k) Φ T C W Q p := by
  simp only [moment,smoothAverage,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,expanded,switchSum,mul_sum]
  rw [sum_comm (s := s.lists _)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, h.residues_sum ha, mul_sum]
  exact sum_congr rfl fun p _ ↦ by ring

def shared (s : Shape) (b : Fin k → ArrayRows) (Φ : ℝ → ℂ) (T C : ℝ) (W : ℝ → ℝ) (Q : ℝ) :=
  ∑ p ∈ s.lists (s.hulls b) with ¬PairwiseUnit (fun i ↦ (p i).1), s.expanded b Φ T C W Q p

theorem Characters.split (h : Characters ν Φ T)
    (ha : s.Rows a) (k : ℕ) (hC : 0 ≤ C) (hQ : 0 < Q) (hW : ∀ t, 0 ≤ W t) :
    (↑(s.moment (smoothAverage ν hC hQ hW) a 1 (2*k)) : ℂ) =
      (∑ p ∈ s.lists (s.hulls (doubled a k)), s.pairWeight (doubled a k) Φ T p *
        switchSum C W Q p) + s.shared (doubled a k) Φ T C W Q := by
  rw [h.full_sum ha,shared]
  simp only [pairWeight,ite_mul,zero_mul,← sum_filter]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

def switchedPart (s : Shape) (b : Fin (2*k) → ArrayRows) (Φ : ℝ → ℂ)
    (T C : ℝ) (W : ℝ → ℝ) (Q : ℝ) :=
  ∑ p ∈ s.lists (s.hulls b), s.pairWeight b Φ T p * shiftedSum C W Q p

/-- Uniform error in replacing just the pairwise contribution. -/
theorem Profile.reduction {c ε : ℝ} (h : Profile Φ M c) (hw : Cutoff C W)
    (hW : ∀ t, 0 ≤ W t) (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ)
      (hq : 1/2 ≤ Q), 1 ≤ T → s.Rows a →
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], Characters ν Φ T →
      ‖(↑(s.moment (smoothAverage ν hw.pos.le (show 0 < Q by linarith) hW) a 1 (2*k)) : ℂ) -
        (s.switchedPart (doubled a k) Φ T C W Q + s.shared (doubled a k) Φ T C W Q)‖ ≤
        M * B * s.scale Q T ^ ε * s.budget Q T k := by
  obtain ⟨B,hb,hc⟩ := h.compare hw hk he
  refine ⟨B,hb,?_⟩
  intro s a Q T hq ht ha ν _ hν
  rw [hν.split ha, add_sub_add_right_eq_sub]
  exact hc s Q T hq ht _ (ha.doubled k)

end Shape

end
end
end Axes
