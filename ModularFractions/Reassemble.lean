module

public import ModularFractions.LongLabel
public import ModularFractions.RoughBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoration of arbitrary rows by a single convergent sum -/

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

theorem fits_finite_norms (M : Average) (s : Shape) (b : ℕ → ArrayRows)
    (I : Finset ℕ) (j : ℕ) :
    M.Fits (fun q x t ↦ (∑ r ∈ I, ‖s.F (b r) q x t r‖)^j) := by
  intro q _ x _
  have hh : Continuous (fun t ↦ ∑ r ∈ I, ‖s.F (b r) q x t r‖) :=
    continuous_finsetSum _ fun r _ ↦ (s.continuous_F (b r) r q x).norm
  refine Integrable.of_bound (hh.pow j).aestronglyMeasurable
    ((∑ r ∈ I, ∑ n ∈ s.denominators q r, ∑ u ∈ s.primitive n, ‖b r n u‖)^j)
    (Eventually.of_forall fun t ↦ ?_)
  have hz : 0 ≤ ∑ r ∈ I, ‖s.F (b r) q x t r‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg (pow_nonneg hz _)]
  exact pow_le_pow_left₀ hz (sum_le_sum fun r _ ↦ s.F_bound (b r) r q x t) _

theorem reassemble {b : ℕ → ArrayRows} {d : ℕ → ℝ} (hj : 0 < j) (hd : ∀ i ∈ I, 0 < d i)
    (he : ∀ q x t, s.F a q x t 1 = ∑ r ∈ I, s.F (b r) q x t r)
    (hh : ∀ r ∈ I, s.moment M (b r) r j ≤ H * d r^j) :
    s.moment M a 1 j ≤ (∑ r ∈ I, d r)^j * H := by
  have hf := fits_finite_norms M s b I j
  rw [Average.moment]
  refine (Average.mono (Average.Fits.power M s a 1 j) hf ?_).trans ?_
  · intro q _ x _ t
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
  have ht := Average.weighted (M := M) (H := H) (w := fun _ ↦ 1)
    (f := fun r q x t ↦ ‖s.F (b r) q x t r‖) hj (fun _ _ ↦ zero_lt_one) hd
    (fun _ _ _ _ _ ↦ norm_nonneg _) (fun r _ ↦ Average.Fits.power M s (b r) r j)
    (by simpa only [one_mul] using hf)
    (fun r hr ↦ by rw [← Average.moment]; exact hh r hr)
  simpa only [one_mul] using ht

theorem short_label (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (he : 0 < η) (hK : 0 ≤ K)
    (h : NormBound M Q T (s.scale Q T) K η p₀ k)
    (ha : s.Rows a) (hs : Short s r) (hd : shrinkWeight η r ≤ D * (r:ℝ)^(-η)) :
    s.moment M (sieved p₀ r a) r (2*k) ≤ (K*D)^(2*k) * s.cost Q T η k^(2*k) *
      ((r:ℝ)^(-η))^(2*k) := by
  have hh := hs.shrink_of_rough hk hq ht hK he.le h le_rfl (ha.sieved p₀ r)
    (fun f _ ↦ sieved_rough hs p₀ f a)
  have he' := hh.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hK (s.cost_pos hq ht _ _).le))
  rw [← s.momentNorm_pow M _ _ (by omega : 0 < 2*k)]
  refine (pow_le_pow_left₀ (s.momentNorm_nonneg _ _ _ _) he' _).trans_eq ?_
  simp only [mul_pow]
  ring

theorem Profile.all_rows (h : Profile Φ A c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hk : 0 < k) (ih : Hybrid (k-1)) (he : 0 < η) (hB : 0 ≤ B) :
    ∃ D, 0 ≤ D ∧ ∀ (Q T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν],
      1/2 ≤ Q → 1 ≤ T → Characters ν Φ T → ∀ (hC : 0 ≤ C) (hq : 0 < Q),
      Moderate (smoothAverage ν hC hq hW) Q T C B (2*k) →
      ∀ (s : Shape) (a : ArrayRows), s.Rows a →
        s.moment (smoothAverage ν hC hq hW) a 1 (2*k) ≤ D * s.cost Q T η k^(2*k) := by
  obtain ⟨p₀,K,hK,hh⟩ := h.rough_bound hp hw hc hW hk ih he hB
  obtain ⟨D,hD,hd⟩ := shrink_sum_factor η
  obtain ⟨L,hL,hl⟩ := long_label hk hc.size he hB
  obtain ⟨R,hR,hr⟩ := smooth_total p₀ he
  let G := max ((K*D)^(2*k)) L
  have hG : 0 ≤ G := hL.trans (le_max_right _ _)
  refine ⟨R^(2*k) * G,by positivity,?_⟩
  intro Q T ν _ hq' ht' hν hC hq hm s a ha
  have ht := zero_lt_one.trans_le ht'
  have hy := s.cost_pos hq ht η k
  have hK' := hh Q T ν hq' ht' hν hC hq hm (s.scale Q T)
  let M := smoothAverage ν hC hq hW
  have hc' (r) (h : r ∈ s.smoothLabels p₀) : 0 < (r:ℝ)^(-η) :=
    Real.rpow_pos_of_pos (by exact_mod_cast label_pos (mem_filter.mp h).1) _
  have hb (r) (h : r ∈ s.smoothLabels p₀) :
      s.moment M (sieved p₀ r a) r (2*k) ≤ G * s.cost Q T η k^(2*k) * ((r:ℝ)^(-η))^(2*k) := by
    have hu := (mem_filter.mp h).1
    have hpos := label_pos hu
    rcases le_or_gt (r:ℝ) (s.N/s.Z) with hs|hs
    · have hshort : Short s r := ⟨hpos,hs⟩
      exact (short_label hk hq ht he hK hK' ha hshort (hd r hpos)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (by positivity)) (by positivity))
    exact (hl M Q T hq ht hm s _ (ha.sieved _ r) r hu hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity)) (by positivity))
  rw [mul_assoc]
  exact (reassemble (b := fun r ↦ sieved p₀ r a) (by omega : 0 < 2*k) hc'
    (s.smooth_expansion p₀ a) hb).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun i hi ↦ (hc' i hi).le)) (hr s) _) (by positivity))

theorem power_to_budget (s : Shape) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T)
    (he : 0 < ε) :
    s.cost Q T (ε/(2*(↑(2*k:ℕ):ℝ))) k^(2*k) ≤ s.scale Q T^ε * s.budget Q T k := by
  have hn := s.Npos
  have hh := s.Hpos
  have hy := s.scale_pos hq ht
  have hk' : (0:ℝ) < (↑(2*k:ℕ):ℝ) := by positivity
  rw [cost_power s hk hq ht]
  apply mul_le_mul_of_nonneg_right _ (s.budget_pos hq ht _).le
  have hl : s.scale Q T * s.N ≤ s.scale Q T ^ (2:ℝ) := by
    rw [Real.rpow_two,sq]
    exact mul_le_mul_of_nonneg_left (show s.N ≤ s.scale Q T by unfold scale; linarith) hy.le
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) hl (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul hy.le]
  congr 1
  field_simp

theorem Profile.induction_step (h : Profile Φ A c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hW : ∀ t, 0 ≤ W t)
    (hk : 0 < k) (ih : Hybrid (k-1)) (he : 0 < ε) (hB : 0 ≤ B) :
    ∃ D, 0 ≤ D ∧ ∀ (Q T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν],
      1/2 ≤ Q → 1 ≤ T → Characters ν Φ T → ∀ (hC : 0 ≤ C) (hq : 0 < Q),
      Moderate (smoothAverage ν hC hq hW) Q T C B (2*k) →
      ∀ (s : Shape) (a : ArrayRows), s.Rows a →
        s.moment (smoothAverage ν hC hq hW) a 1 (2*k) ≤ D * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨D,hD,hd⟩ := h.all_rows hp hw hc hW hk ih
    (by positivity : 0 < ε/(2*(↑(2*k:ℕ):ℝ))) hB
  refine ⟨D,hD,?_⟩
  intro Q T ν _ hq' ht' hν hC hq hm s a ha
  rw [mul_assoc]
  exact (hd Q T ν hq' ht' hν hC hq hm s a ha).trans
    (mul_le_mul_of_nonneg_left (s.power_to_budget hk hq (zero_lt_one.trans_le ht') he) hD)

end Shape

end
end
end Axes
