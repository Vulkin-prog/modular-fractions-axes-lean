module

public import ModularFractions.TwoVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A quartic weight from quadratic bounds on symmetric intervals -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {A : ℝ} {g : ℝ → ℝ}

def layer (i : ℕ) (g : ℝ → ℝ) (u : ℝ) :=
  (((i:ℝ)+1)^4)⁻¹ * (slab (i+1)).indicator g u

theorem layer_nn (h : ∀ u, 0 ≤ g u) (i : ℕ) (u : ℝ) : 0 ≤ layer i g u :=
  mul_nonneg (by positivity) (Set.indicator_nonneg (fun a _ ↦ h a) u)

theorem layer_int (hc : Continuous g) (i : ℕ) : Integrable (layer i g) :=
  ((ContinuousOn.integrableOn_compact (slab_compact ((i:ℝ)+1))
    hc.continuousOn).integrable_indicator measurableSet_Icc).const_mul _

theorem cover (h : ∀ u, 0 ≤ g u) (N : ℕ) (u : ℝ) (hu : u ∈ slab N) :
    decay 4 u * g u ≤ ∑ i ∈ range (N+1), layer i g u := by
  have ha : |u| ≤ (N:ℝ) := abs_le.mpr hu
  let i := ⌊|u|⌋₊
  have hi : (i:ℝ) ≤ |u| := Nat.floor_le (abs_nonneg _)
  have he : u ∈ slab (i+1) := abs_le.mp (Nat.lt_floor_add_one |u|).le
  have hN : i ≤ N := by exact_mod_cast hi.trans ha
  refine le_trans ?_ (single_le_sum (f := fun i ↦ layer i g u)
    (fun n _ ↦ layer_nn h n u) (mem_range.mpr (Nat.lt_succ_of_le hN)))
  rw [layer,Set.indicator_of_mem he,decay]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 4)) (h u)

theorem reciprocal_step (x : ℝ) (hx : 1 ≤ x) :
    (x^4)⁻¹ * x^2 ≤ 2 * (x⁻¹ - (x+1)⁻¹) := by
  have hx0 : 0 < x := by linarith
  field_simp
  linarith

theorem layer_bound (hA : 0 ≤ A) (hb : ∀ i : ℕ,
    ∫ u in slab (i+1), g u ≤ ((i:ℝ)+1)^2 * A) (i : ℕ) :
    ∫ u, layer i g u ≤ 2 * (((i:ℝ)+1)⁻¹ - ((↑(i+1:ℕ):ℝ)+1)⁻¹) * A := by
  unfold layer
  rw [integral_const_mul,integral_indicator (show MeasurableSet (slab ((i:ℝ)+1)) from measurableSet_Icc)]
  push_cast
  refine (mul_le_mul_of_nonneg_left (hb i) (by positivity : 0 ≤ (((i:ℝ)+1)^4)⁻¹)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (reciprocal_step _ (by simp)) hA

theorem finite_layers (hA : 0 ≤ A) (hc : Continuous g) (h : ∀ u, 0 ≤ g u)
    (hi : Integrable fun u ↦ decay 4 u * g u) (hb : ∀ i : ℕ,
    ∫ u in slab (i+1), g u ≤ ((i:ℝ)+1)^2 * A) (N : ℕ) :
    ∫ u in slab N, decay 4 u * g u ≤ 2*A := by
  have ha := integrable_finsetSum (range (N+1)) (f := fun i ↦ layer i g)
    (fun i _ ↦ layer_int hc i)
  refine (setIntegral_mono_on hi.integrableOn ha.integrableOn
    (show MeasurableSet (slab N) from measurableSet_Icc) (cover h N)).trans ?_
  refine (setIntegral_le_integral ha (ae_of_all _ fun u ↦
    sum_nonneg (fun i _ ↦ layer_nn h i u))).trans ?_
  rw [integral_finsetSum _ (fun i _ ↦ layer_int hc i)]
  refine (sum_le_sum (fun i _ ↦ layer_bound hA hb i)).trans ?_
  rw [← sum_mul,← mul_sum,sum_range_sub' (fun i ↦ ((i:ℝ)+1)⁻¹)]
  refine mul_le_mul_of_nonneg_right ?_ hA
  simp only [Nat.cast_zero,zero_add,inv_one]
  linarith [show 0 ≤ ((↑(N+1:ℕ):ℝ)+1)⁻¹ by positivity]

theorem weighted_of_slabs (hA : 0 ≤ A) (hc : Continuous g) (h : ∀ u, 0 ≤ g u)
    (hi : Integrable fun u ↦ decay 4 u * g u) (hb : ∀ i : ℕ,
    ∫ u in slab (i+1), g u ≤ ((i:ℝ)+1)^2 * A) :
    ∫ u, decay 4 u * g u ≤ 2*A := by
  have hm : Monotone (fun i : ℕ ↦ slab i) := by
    intro i j hij u hu
    exact abs_le.mp ((abs_le.mpr hu).trans (Nat.cast_le.mpr hij))
  have hU : (⋃ i : ℕ, slab i) = Set.univ := by
    refine Set.eq_univ_of_forall (fun u ↦ ?_)
    obtain ⟨i,hi⟩ := exists_nat_gt |u|
    exact Set.mem_iUnion.mpr ⟨i,abs_le.mp hi.le⟩
  have ht := tendsto_setIntegral_of_monotone (s := fun i : ℕ ↦ slab i) (fun _ ↦ measurableSet_Icc) hm hi.integrableOn
  rw [hU,Measure.restrict_univ] at ht
  exact le_of_tendsto ht (Eventually.of_forall (finite_layers hA hc h hi hb))

end Signals

end
end
end Axes
