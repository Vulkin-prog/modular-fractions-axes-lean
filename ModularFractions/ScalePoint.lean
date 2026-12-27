module

public import ModularFractions.BlockControl
public import ModularFractions.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A scale depending on the real frequency eliminates the tail truncation -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {a : ArrayRows} {f : Fin k → ℕ → ℂ} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

theorem ndvd_of_residue (hx : x ∈ residues q) : ¬ (q:ℤ) ∣ x := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  exact fun h ↦ not_le.mpr hu (Int.le_of_dvd (by omega) h)

theorem product_point (s : Shape) (hd : 0 < D) (hs : 0 < S)
    (hq : q ∈ dyad D) (hx : x ∈ residues q) (u : ℝ) :
    Point s (s.scale D S * (1+|u|)) 2 q x (S*u) := by
  have hn := s.Npos
  have hh := s.Hpos
  have hy := s.scale_two hd hs
  have hy' := s.scale_pos hd hs
  have hyu : s.scale D S ≤ s.scale D S * (1 + |u|) :=
    le_mul_of_one_le_right hy'.le (le_add_of_nonneg_right (abs_nonneg _))
  have hg := hy.trans hyu
  obtain ⟨hq0,hq1⟩ := (mem_dyad hd.le).mp hq
  have hD : D ≤ s.scale D S := by unfold scale; linarith
  have hS : S ≤ s.scale D S := by unfold scale; linarith
  refine ⟨hg,by norm_num,le_trans (by unfold scale; linarith) hyu,
    Nat.cast_pos.mp (hd.trans hq0),?_,ndvd_of_residue hx,?_⟩
  · rw [rpow_two,sq]
    exact hq1.trans (mul_le_mul hg (hD.trans hyu) hd.le (by linarith))
  · rw [abs_mul,abs_of_pos hs,rpow_two]
    have h₀ : |u| ≤ 1 + |u| := le_add_of_nonneg_left zero_le_one
    exact (mul_le_mul hS h₀ (abs_nonneg u) hy'.le).trans (by nlinarith)

theorem full_point (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (D S : ℝ), 0 < D → 0 < S →
      ∀ q ∈ dyad D, ∀ x ∈ residues q, ∀ a, s.Rows a → ∀ u,
      ‖s.F a q x (S*u) 1‖ ≤ B * s.scale D S^ε * s.N * (1 + |u|) := by
  obtain ⟨C,hC,h⟩ := point_estimate (by norm_num : (1:ℝ) ≤ 2) he
  refine ⟨2*C,by positivity,?_⟩
  intro s D S hd hs q hq x hx a ha u
  have hn := s.Npos
  have hy := s.scale_pos hd hs
  have hc := h s _ a q x _ (s.product_point hd hs hq hx u) ha 1 one_pos
  rw [← mass_eq, Nat.cast_one, div_one, mul_rpow hy.le (by positivity)] at hc
  refine ((s.F_le_mass a q x _ 1).trans hc).trans ?_
  have hu := Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (abs_nonneg u)) he'
  rw [Real.rpow_one] at hu
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity)) hC.le)
    (show s.Z + s.N ≤ 2*s.N by linarith [s.length]) (add_nonneg s.Zpos.le hn.le)
    (by positivity)).trans_eq (by ring)

end Shape

end
end
end Axes
