module

public import ModularFractions.BlockLoss
public import ModularFractions.HybridBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complementary product for arbitrary signed rows -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m : ℕ} {s : Shape} {b : Fin (2*k) → ArrayRows}
    {a : ArrayRows} {f : Fin (2*k) → ℕ → ℂ} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε δ R Y w u P : ℝ} {L : Finset ℕ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ}

def expense (j : ℕ) := (j-1)*j+3

theorem product_cost {A G V : ℝ} (hA : 0 < A) (hB : 0 < B) (hP : 0 < P)
    (j : ℕ) (h : s.N^2 * G ≤ M * V) :
    (P^(j-1))^j * ((A*P*s.N)^2 * ((j:ℝ)*(B*P*G))) ≤
      (A^2*j*B*M) * P^expense j * V := by
  have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A^2*j*B*P^expense j)
  rw [← pow_mul]
  unfold expense at *
  rw [pow_add P ((j-1)*j) 3] at he ⊢
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

theorem Hybrid.product (h : Hybrid (k-1)) (hk : 0 < k) (hm : 1 ≤ M)
    (he : 0 < δ) (he' : δ ≤ 1) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (b : Fin (2*k) → ArrayRows), (∀ i, s.Rows (b i)) →
      ∀ Q T P, 1/2 ≤ Q → 1 ≤ T → s.Room (2*k) M Q T δ P →
      ∀ f : Fin (2*k) → ℕ → ℂ, (∀ i n, 0 < n → ‖f i n‖ ≤ tau n ^ (2*k-1)) →
        s.ProductEstimate b f Q T (B * P^expense (2*k) * s.budget Q T k) M 6 := by
  obtain ⟨A,hA,hp⟩ := full_point he he'
  obtain ⟨B,hB,hb⟩ := h.weighted he he'
  have hm' := zero_lt_one.trans_le hm
  refine ⟨A^2*((2*k:ℕ):ℝ)*B*M, by positivity, ?_⟩
  intro s b hr Q T P hq ht hP f hf D hd hu L hL w
  let S := time D (s.switchScale (2*k) Q)
  have hs : 1 ≤ S := Block.one _ _
  have hs' := zero_lt_one.trans_le hs
  have ht' := zero_lt_one.trans_le ht
  have hp' := hP.allowed.pos
  have hN := s.Npos
  have hS : s.scale D S^δ ≤ P := hP.use hu hq hd he
  refine le_trans (normalized_product (S := S) (B := A*P*s.N)
    (R := B*P*s.budget D S (k-1)) hr (by positivity) (hP.factors hm hq ht hf) hk w ?_ ?_)
    (product_cost hA hB hp' (2*k) (s.block_budget hk (by linarith) hu))
  · intro q hq x hx a ha u
    exact (hp s D S hu.lower hs' q (hL hq) x hx a ha u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS hA.le) hN.le) (by positivity))
  · intro a ha
    exact (hb s a D S hd hs ha L hL).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS hB.le) (s.budget_pos hu.lower hs' (k-1)).le)

end Shape

end
end
end Axes
