module

public import ModularFractions.WindowMeasure
public import ModularFractions.Reassemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All polynomial moments of the scaled measure -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

open scoped SchwartzMap InnerProductSpace
variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

variable {φ : 𝓢(ℝ,ℝ)} {ψ : 𝓢(ℝ,ℂ)}

def windowMass (φ : 𝓢(ℝ,ℝ)) (m : ℕ) := ∫ u, φ u * (1+|u|)^m

theorem windowMass_nn (hφ : ∀ u, 0 ≤ φ u) (m : ℕ) : 0 ≤ windowMass φ m :=
  integral_nonneg (fun u ↦ mul_nonneg (hφ u) (by positivity))

theorem window_int (φ : 𝓢(ℝ,ℝ)) (m : ℕ) :
    Integrable (fun u ↦ φ u * (1+|u|)^m) := by
  have hc : Continuous (fun u ↦ φ u * (1+|u|)^m) := by fun_prop
  have hi := (φ.integrable (μ := volume)).norm.add (SchwartzMap.integrable_pow_mul volume φ m)
  refine Integrable.mono' (hi.const_mul ((2:ℝ)^m)) hc.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+|u|)^m),Pi.add_apply,Real.norm_eq_abs u]
  have hu : (1+|u|)^m ≤ (2:ℝ)^m * (1+|u|^m) := by
    rcases le_total |u| 1 with h|h
    · exact (pow_le_pow_left₀ (by positivity) (show 1+|u| ≤ 2 by linarith) m).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    refine (pow_le_pow_left₀ (by positivity) (show 1+|u| ≤ 2*|u| by linarith) m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring)

theorem growth_cont (T : ℝ) (m : ℕ) : Continuous (growth T m) := by
  unfold growth
  fun_prop

theorem scale_growth (ht : 0 < T) (m : ℕ) (u : ℝ) :
    growth T m (T*u) = (1+|u|)^m := by
  rw [growth,abs_mul,abs_of_pos ht,mul_div_cancel_left₀ _ ht.ne']

theorem window_growth (hφ : ∀ u, 0 ≤ φ u) (ht : 0 < T) (m : ℕ) :
    Integrable (growth T m) (windowMeasure φ T) ∧
      (∫ t, growth T m t ∂windowMeasure φ T) = windowMass φ m := by
  rw [window_iff hφ (growth_cont T m),window_integral hφ (growth_cont T m)]
  simp only [scale_growth ht,smul_eq_mul,windowMass]
  exact ⟨window_int φ m,trivial⟩

theorem cutoff_bound (hc : Cutoff C W) :
    ∃ B, 0 ≤ B ∧ ∀ x, W x ≤ B := by
  have hh : HasCompactSupport W := by
    apply HasCompactSupport.intro (K := Set.Icc C⁻¹ C) isCompact_Icc
    intro x h
    exact by_contra fun he ↦ h ⟨(hc.support x he).1.le,(hc.support x he).2.le⟩
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuous hc.smooth.continuous
  exact ⟨B,(norm_nonneg _).trans (hB 0),fun x ↦ (le_abs_self _).trans (hB x)⟩

theorem window_moderate (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hφ : ∀ u, 0 ≤ φ u) (m : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ {Q T}, ∀ (hC : 0 ≤ C) (hq : 0 < Q), 0 < T →
      Moderate (smoothAverage (windowMeasure φ T) hC hq hW) Q T C B m := by
  obtain ⟨D,hD,hd⟩ := cutoff_bound hc
  have hn := windowMass_nn hφ m
  have hc' := zero_le_one.trans hc.size
  refine ⟨C*(D*windowMass φ m),by positivity,?_⟩
  intro Q T hC hq ht
  obtain ⟨hi,he⟩ := window_growth hφ ht m
  refine ⟨hc.size,fun q h ↦ ((mem_segment hC hq).mp h).2,fun _ _ _ _ ↦ hi,?_⟩
  simp only [Average.mean,smoothAverage,he,sum_const,nsmul_eq_mul]
  refine (sum_le_sum (g := fun _ ↦ D * windowMass φ m) fun q _ ↦ ?_).trans ?_
  · have hh := Nat.cast_le (α := ℝ) |>.mpr (count_residues q)
    have h := div_le_one_of_le₀ hh (Nat.cast_nonneg _)
    calc
      _ = ((residues q).card / (q:ℝ)) * (W (q/Q) * windowMass φ m) := by ring
      _ ≤ 1 * (D * windowMass φ m) := mul_le_mul h
        (mul_le_mul_of_nonneg_right (hd _) hn) (mul_nonneg (hW _) hn) (by norm_num)
      _ = _ := one_mul _
  rw [sum_const,nsmul_eq_mul,segment_card]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hC hq.le))
    (mul_nonneg hD hn)).trans_eq (by ring)

end Shape

end
end
end Axes
