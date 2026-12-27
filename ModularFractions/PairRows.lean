module

public import ModularFractions.PairMobius
public import ModularFractions.Coprime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a label assignment to a product of restricted row sums -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open Graph

variable {k j n r p₀ : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {a : ArrayRows} {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q t : ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {q : ℕ} {x : ℤ}

def ceiling (s : Shape) := ⌊2*s.N⌋₊

def labels (s : Shape) := Icc 1 s.ceiling

theorem upper_label (h : n ∈ dyad s.N) : n ≤ s.ceiling :=
  Nat.le_floor (den_upper h)

theorem one_label (s : Shape) : 1 ∈ s.labels := by
  rw [labels,mem_Icc]
  exact ⟨le_rfl, Nat.le_floor (by norm_num; linarith [s.None])⟩

theorem label_pos (hn : n ∈ s.labels) : 0 < n := (mem_Icc.mp hn).1

theorem F_gate (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :
    s.F (twist a (gate r)) q x t 1 = s.F a q x t r := by
  rw [F_eq,F_eq]
  simp only [one_dvd,filter_true,sum_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases h : r ∣ n <;> simp [Arow,term,wave,twist,gate,h]

theorem F_above (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ)
    (h : s.ceiling < r) : s.F a q x t r = 0 := by
  rw [F_eq]
  refine sum_eq_zero fun n hn ↦ ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hn
  exact False.elim (not_le.mpr h ((Nat.le_of_dvd (den_pos hu) hv).trans (upper_label hu)))

theorem F_sieved (h : s.RoughRows p₀ a) (q : ℕ) (x : ℤ) (t : ℝ) (hr : r ≠ 1)
    (hr' : r ≤ p₀) : s.F a q x t r = 0 := by
  rw [F_eq]
  refine sum_eq_zero fun n hn ↦ ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hn
  have hp := Nat.minFac_prime hr
  have he : ¬rough p₀ n := fun he ↦ not_le.mpr
    (he _ hp (dvd_trans (Nat.minFac_dvd r) hv))
    ((Nat.minFac_le (Nat.pos_of_dvd_of_pos hv (den_pos hu))).trans hr')
  simp [Arow,term,wave,h n hu he]

theorem F_doubled_norm (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ)
    (r k : ℕ) (i : Fin (2*k)) :
    ‖s.F (doubled a k i) q x t r‖ = ‖s.F a q x t r‖ := by
  unfold doubled
  split
  · exact rfl
  rw [F_reflect,Complex.norm_conj]

def joint (s : Shape) (b : Fin k → ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ)
    (z : Edge (Fin k) → ℕ) :=
  ∏ i, s.F (b i) q x t (common z i)

theorem joint_expansion (hb : ∀ i, s.Rows (b i)) (q : ℕ) (x : ℤ) (t : ℝ)
    (z : Edge (Fin k) → ℕ) :
    s.joint b q x t z =
      ∑ p ∈ s.lists (s.hulls b),
        (∏ i, gate (common z i) (p i).1) * rowsWeight b p * (modular q x p * phase (t*s.y p)) := by
  rw [← power_expansion hb (fun i ↦ gate (common z i)) q x t]
  simp only [joint,F_gate]

end Shape

end
end
end Axes
