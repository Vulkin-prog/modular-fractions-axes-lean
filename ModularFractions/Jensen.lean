module

public import ModularFractions.Mean
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite weighted power inequalities for the positive average -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Average

variable {ι : Type*} {I : Finset ι} {w c : ι → ℝ} {M : Average} {k : ℕ}
    {f : ι → ℕ → ℤ → ℝ → ℝ} {H : ℝ}

theorem power_compare (k : ℕ) {u : ι → ℝ} (hI : I.Nonempty)
    (hw : ∀ i ∈ I, 0 < w i) (hc : ∀ i ∈ I, 0 < c i)
    (hu : ∀ i ∈ I, 0 ≤ u i) :
    (∑ i ∈ I, w i * u i)^k ≤
      (∑ i ∈ I, w i*c i)^k *
      ∑ i ∈ I, ((w i*c i / (∑ i ∈ I, w i*c i)) / c i^k) * u i^k := by
  let L := ∑ i ∈ I, w i*c i
  have hl : 0 < L := sum_pos (fun i hi ↦ mul_pos (hw _ hi) (hc _ hi)) hI
  have hw' (i) (hi : i ∈ I) : 0 ≤ w i*c i / L :=
    div_nonneg (mul_pos (hw _ hi) (hc _ hi)).le hl.le
  have hm : ∑ i ∈ I, w i*c i / L = 1 := by rw [← sum_div]; exact div_self hl.ne'
  have hj := (convexOn_pow k).map_sum_le hw' hm (p := fun i ↦ u i/c i)
    (fun i hi ↦ div_nonneg (hu i hi) (hc i hi).le)
  simp only [smul_eq_mul,div_pow] at hj
  have he : (∑ i ∈ I, w i*u i) / L =
      ∑ i ∈ I, w i*c i / L * (u i/c i) := by
    rw [sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    have := hc i hi
    field_simp
  rw [← he,div_pow,div_le_iff₀ (by positivity),mul_comm _ (L^k)] at hj
  refine hj.trans_eq ?_
  unfold L
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

theorem weighted (hk : 0 < k) (hw : ∀ i ∈ I, 0 < w i) (hc : ∀ i ∈ I, 0 < c i)
    (hf : ∀ i ∈ I, ∀ q x t, 0 ≤ f i q x t)
    (hi : ∀ i ∈ I, M.Fits (fun q x t ↦ f i q x t ^ k))
    (hs : M.Fits (fun q x t ↦ (∑ i ∈ I, w i * f i q x t)^k))
    (hb : ∀ i ∈ I, M.mean (fun q x t ↦ f i q x t ^ k) ≤ H * c i^k) :
    M.mean (fun q x t ↦ (∑ i ∈ I, w i * f i q x t)^k) ≤
      (∑ i ∈ I, w i*c i)^k * H := by
  rcases I.eq_empty_or_nonempty with h|hI
  · subst I
    simp [mean,hk.ne']
  let L := ∑ i ∈ I, w i*c i
  let v (i : ι) := (w i*c i / L) / c i^k
  let F (i : ι) := fun q x t ↦ v i * f i q x t ^ k
  have hl : 0 < L := sum_pos (fun i hi ↦ mul_pos (hw _ hi) (hc _ hi)) hI
  have hF (i) (h : i ∈ I) : M.Fits (F i) := (hi _ h).times (v i)
  refine (mono hs ((Fits.finite I hF).times (L^k)) ?_).trans ?_
  · intro q _ x _ t
    exact power_compare k hI hw hc (u := fun i ↦ f i q x t) (fun i h ↦ hf i h q x t)
  rw [times,finite_sum I hF]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl.le _)
  refine (sum_le_sum (g := fun i ↦ (w i*c i/L)*H) ?_).trans_eq ?_
  · intro i h
    have := hc i h
    have := hw i h
    have hv : 0 ≤ v i := by unfold v; positivity
    unfold F
    rw [times]
    exact (mul_le_mul_of_nonneg_left (hb i h) hv).trans_eq (by unfold v; field_simp)
  rw [← sum_mul,← sum_div,show (∑ i ∈ I, w i*c i) / L = 1 from div_self hl.ne',one_mul]

end Average

end
end
end Axes
