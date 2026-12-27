module

public import ModularFractions.WindowGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two measures in Proposition 4.1 -/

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

def windowValue (φ : 𝓢(ℝ,ℝ)) (T : ℝ) (g : ℝ → ℝ) :=
  1/T * ∫ t : ℝ, φ (t/T) * g t

theorem window_eq (hφ : ∀ u, 0 ≤ φ u) (ht : 0 < T) {g : ℝ → ℝ} (hg : Continuous g) :
    windowValue φ T g = ∫ t, g t ∂windowMeasure φ T := by
  have hh := Measure.integral_comp_mul_left (fun t ↦ φ (t/T) * g t) T
  simp only [abs_of_pos (inv_pos.mpr ht),mul_div_cancel_left₀ _ ht.ne',smul_eq_mul] at hh
  rw [windowValue,window_integral hφ hg,one_div]
  exact hh.symm

def testPacket (s : Shape) (a : ArrayRows) (C Q : ℝ) (W : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ q ∈ segment C Q, W (q/Q)/q * s.residueSum a 1 (2*k) q t

theorem testPacket_cont (s : Shape) (a : ArrayRows) (C Q : ℝ) (W : ℝ → ℝ) (k : ℕ) :
    Continuous (s.testPacket a C Q W k) := by
  unfold testPacket residueSum
  exact continuous_finsetSum _ fun q _ ↦ continuous_const.mul (continuous_finsetSum _
    fun x _ ↦ (s.continuous_F a 1 q x).norm.pow _)

theorem testPacket_int (s : Shape) (a : ArrayRows) (C Q : ℝ) (W : ℝ → ℝ) (k : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (s.testPacket a C Q W k) ν :=
  integrable_finsetSum _ fun q _ ↦ (s.integrable_residueSum a 1 ν (2*k) q).const_mul _

theorem packet_int_window (s : Shape) (a : ArrayRows) (I : Finset ℕ) (k : ℕ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (s.packet a I k) ν :=
  integrable_finsetSum _ fun q _ ↦ (s.integrable_residueSum a 1 ν (2*k) q).div_const _

theorem smooth_integral (s : Shape) (a : ArrayRows) (k : ℕ)
    (hφ : ∀ u, 0 ≤ φ u) (hW : ∀ t, 0 ≤ W t) (hC : 0 ≤ C) (hq : 0 < Q) (ht : 0 < T) :
    windowValue φ T (s.testPacket a C Q W k) =
      s.moment (smoothAverage (windowMeasure φ T) hC hq hW) a 1 (2*k) := by
  rw [window_eq hφ ht (s.testPacket_cont _ _ _ _ _)]
  unfold testPacket
  rw [integral_finsetSum _ (fun q _ ↦
      (s.integrable_residueSum a 1 (windowMeasure φ T) (2*k) q).const_mul (W (q/Q)/q))]
  simp only [moment,smoothAverage,integral_const_mul]

theorem compare_windows (s : Shape) (a : ArrayRows) (k : ℕ)
    (hφ : ∀ u, 0 ≤ φ u) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (h₁ : ∀ x ∈ Set.Icc (1:ℝ) 2, W x = 1) (hq : 0 < Q) (ht : 0 < T) :
    windowValue φ T (s.packet a (dyad Q) k) ≤ windowValue φ T (s.testPacket a C Q W k) := by
  rw [window_eq hφ ht (s.packet_cont _ _ _),window_eq hφ ht (s.testPacket_cont _ _ _ _ _)]
  refine integral_mono (s.packet_int_window _ _ _ _) (s.testPacket_int _ _ _ _ _ _) ?_
  have hd (q : ℕ) (h : q ∈ dyad Q) : W (q/Q) = 1 := by
    obtain ⟨hl,hu⟩ := (mem_dyad hq.le).mp h
    exact h₁ _ ⟨(one_le_div hq).mpr hl.le,(div_le_iff₀ hq).mpr hu⟩
  have hh : dyad Q ⊆ segment C Q :=
    fun q h ↦ hc.in_segment hq (by rw [hd q h]; norm_num)
  intro t
  refine le_trans (b := ∑ q ∈ dyad Q, W (q/Q)/q * s.residueSum a 1 (2*k) q t) ?_
    (sum_le_sum_of_subset_of_nonneg hh (fun q _ _ ↦ mul_nonneg
      (div_nonneg (hW _) (Nat.cast_nonneg _)) (s.residueSum_nonneg _ _ _ _ _)))
  exact le_of_eq (sum_congr rfl fun q h ↦ by rw [hd q h,one_div,div_eq_inv_mul])

theorem box_of_window (s : Shape) (a : ArrayRows) (Q : ℝ) (k : ℕ) (ht : 0 < T)
    (hφ : ∀ u, 0 ≤ φ u) (h₁ : ∀ u, |u| ≤ 1 → 1 ≤ φ u) :
    s.onBox a Q T k ≤ windowValue φ T (s.packet a (dyad Q) k) := by
  have hc := s.packet_cont a (dyad Q) k
  have hi := (window_iff hφ hc T).mp (s.packet_int_window _ _ _ _)
  rw [window_eq hφ ht hc,window_integral hφ hc,onBox,← integral_indicator
    (show MeasurableSet (slab 1) from measurableSet_Icc)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun u ↦ ?_) hi
    (Eventually.of_forall fun u ↦ ?_)
  · exact Set.indicator_nonneg (fun _ _ ↦ s.packet_nn _ _ _ _) u
  by_cases hu : u ∈ slab 1
  · rw [Set.indicator_of_mem hu]
    exact le_mul_of_one_le_left (s.packet_nn _ _ _ _) (h₁ u (abs_le.mpr hu))
  rw [Set.indicator_of_notMem hu]
  exact mul_nonneg (hφ u) (s.packet_nn _ _ _ _)

end Shape

end
end
end Axes
