module

public import ModularFractions.TailAverage
public import ModularFractions.TwoSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial moment control of the measure and a uniform point scale -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

def growth (T : ℝ) (m : ℕ) (t : ℝ) := (1+|t|/T)^m

theorem growth_one (ht : 0 < T) (m : ℕ) (t : ℝ) : 1 ≤ growth T m t :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

structure Moderate (M : Average) (Q T C B : ℝ) (m : ℕ) : Prop where
  size : 1 ≤ C
  bound : ∀ q ∈ M.moduli, (q:ℝ) ≤ C*Q
  integrable : M.Fits (fun _ _ ↦ growth T m)
  mass : M.mean (fun _ _ ↦ growth T m) ≤ B*Q

theorem Moderate.compare (h : Moderate M Q T C B m) {f : ℕ → ℤ → ℝ → ℝ}
    (hf : M.Fits f) (hL : 0 ≤ L)
    (he : ∀ q ∈ M.moduli, ∀ x ∈ residues q, ∀ t, f q x t ≤ L * growth T m t) :
    M.mean f ≤ L*(B*Q) := by
  refine (Average.mono hf (h.integrable.times L) he).trans ?_
  rw [Average.times]
  exact mul_le_mul_of_nonneg_left h.mass hL

theorem Moderate.at_scale (h : Moderate M Q T C B m) (s : Shape)
    (hq : 0 < Q) (ht : 0 < T) (hu : q ∈ M.moduli) (hx : x ∈ residues q) (t : ℝ) :
    Point s (C*s.scale Q T*(1+|t|/T)) 1 q x t := by
  have hc := zero_lt_one.trans_le h.size
  have hn := s.Npos
  have hh := s.Hpos
  have hy := s.scale_pos hq ht
  have hc' : s.scale Q T ≤ C*s.scale Q T := le_mul_of_one_le_left hy.le h.size
  have hw : C*s.scale Q T ≤ C*s.scale Q T*(1+|t|/T) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have hs : T ≤ s.scale Q T := by unfold scale; linarith
  refine ⟨(s.scale_two hq ht).trans (hc'.trans hw),le_rfl,
    le_trans (by unfold scale; linarith) (hc'.trans hw),M.positive _ hu,?_,
    ndvd_of_residue hx,?_⟩
  · rw [rpow_one]
    exact (h.bound _ hu).trans ((mul_le_mul_of_nonneg_left
      (show Q ≤ s.scale Q T by unfold scale; linarith) hc.le).trans hw)
  rw [rpow_one]
  refine le_trans (b := T * (1+|t|/T)) ?_
    (mul_le_mul_of_nonneg_right (hs.trans hc') (by positivity))
  rw [mul_add,mul_one,mul_div_cancel₀ _ ht.ne']
  exact le_add_of_nonneg_left ht.le

theorem loss_factor (hc : 1 ≤ C) (hy : 0 < Y) (ht : 0 < T) (t : ℝ) (hd : δ ≤ 1) :
    (C*Y*(1+|t|/T))^δ ≤ C * Y^δ * (1+|t|/T) := by
  have hc' := zero_lt_one.trans_le hc
  have hu : 1 ≤ 1+|t|/T := le_add_of_nonneg_right (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc'.le hy.le]
  have h₁ := Real.rpow_le_rpow_of_exponent_le hc hd
  have h₂ := Real.rpow_le_rpow_of_exponent_le hu hd
  rw [rpow_one] at h₁ h₂
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
    (by positivity) (by positivity)

end Shape

end
end
end Axes
