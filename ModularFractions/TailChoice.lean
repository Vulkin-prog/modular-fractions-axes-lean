module

public import ModularFractions.TailSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choose the small coefficient and the roughness threshold before the scale -/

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

def squareMoment (s : Shape) (M : Average) (a : ArrayRows) (k : ℕ) (I : Finset ℕ) :=
  M.mean (fun q x t ↦ s.squareSum a (2*k) I q x t ^ k)

theorem short_moment (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T)
    (hK : NormBound M Q T Y₀ K η p₀ k) (hb : 0 ≤ K) (he : 0 < η) (hy : s.scale Q T ≤ Y₀)
    (ha : s.Rows a) (hr : s.RoughRows p₀ a) (hI : I ⊆ s.shortLabels) :
    s.squareMoment M a k I ≤ (∑ r ∈ I, seriesTerm (2*k) η r)^k *
      (K * s.cost Q T η k)^(2*k) := by
  refine square_of_norm (2*k) hk
    (fun r hg ↦ label_pos ((s.shortLabels_sub) (hI hg))) ?_
  intro r hg
  have hs : Short s r := ⟨label_pos (s.shortLabels_sub (hI hg)),(mem_filter.mp (hI hg)).2⟩
  exact hs.shrink_of_rough hk hq ht hb he.le hK hy ha (fun _ _ ↦ hs.new_rough hr _)

theorem tiny_coefficient (m : ℕ) (hk : 0 < k) (he : 0 < η) (hB : 0 < B) :
    ∃ p₀ : ℕ, ∀ I : Finset ℕ, (∀ r ∈ I, p₀ < r) →
      B * (∑ r ∈ I, seriesTerm m η r)^k ≤ 1/8 := by
  let d := min 1 ((1/8) / B)
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  obtain ⟨p,hp⟩ := series_tail m he hd
  refine ⟨p,fun I hi ↦ ?_⟩
  have h := hp I hi
  have hs := sum_nonneg (s := I) (fun r _ ↦ seriesTerm_nn m η r)
  apply (le_div_iff₀' hB).mp
  exact (pow_le_of_le_one hs (h.trans (min_le_left _ _)) hk.ne').trans
    (h.trans (min_le_right _ _))

theorem small_coefficient (k : ℕ) (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ I : Finset ℕ, ε * (∑ r ∈ I, seriesTerm (2*k) η r)^k ≤ 1/8 := by
  obtain ⟨B,hB,h⟩ := series_total (2*k) he
  have hb : 0 < B := by linarith
  refine ⟨(1/8)/B^k,by positivity,fun I ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg (fun _ _ ↦ seriesTerm_nn _ _ _)) (h I) k)
    (by positivity : 0 ≤ (1/8)/B^k)).trans_eq (div_mul_cancel₀ _ (by positivity))

end Shape

end
end
end Axes
