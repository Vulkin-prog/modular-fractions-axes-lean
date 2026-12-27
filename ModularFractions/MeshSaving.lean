module

public import ModularFractions.BlockMesh
public import ModularFractions.SamplePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the mesh powers, the moment cost and the power saving -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

theorem Mesh.balance (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k) :
    penalty p l w ^ 2 * (band p l * N) * (Q*M) ≤ factor p * w^6 * X := by
  have hn := h.npos
  have hm := h.mpos
  have hq := h.qpos
  have hh := mul_le_mul_of_nonneg_right g.price (by positivity : 0 ≤ Q*M*N)
  convert hh using 1
  · ring
  · rw [mul_assoc (factor p * (w:ℝ)^6),h.len_mul]

theorem Window.remaining (h : Window X M N Q U k) (hw : Padding p w k X U ε) :
    X^ε * (w:ℝ)^(8*k) * (Q*M)^(k-1) * Q^2 ≤ X^k := by
  have hm := h.mpos
  have hq := h.qpos
  have hk := h.order
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw.reserve (by positivity : 0 ≤ (Q*M)^(k-1)))
      (sq_nonneg Q)).trans ?_
  refine le_trans (le_of_eq ?_) h.budget
  rw [show k+1 = (k-1)+2 by omega,pow_add,mul_pow]
  ring

theorem ledger (hk : 2 ≤ k) (X M N Q B H T ε W : ℝ) :
    (W*T)^(2*k) * (B * X^ε * (Q*M)^(2*k-1) * Q^2 * (H*N)^k) =
      B * (T^2*(H*N)*(Q*M))^k * (W^(2*k) * X^ε * (Q*M)^(k-1) * Q^2) := by
  rw [show 2*k-1 = k+(k-1) by omega,pow_add]
  simp only [mul_pow,← pow_mul]
  ring

theorem ledger_end (h : Window X M N Q U k) (hw : Padding p w k X U ε) (hB : 0 < B) :
    B * (factor p * w^6 * X)^k * ((w:ℝ)^(2*k) * X^ε * (Q*M)^(k-1) * Q^2) ≤
      B * factor p ^ k * X^(2*k) := by
  have hf := factor_pos p
  have hx := h.positive
  have hh := mul_le_mul_of_nonneg_left (h.remaining hw)
    (by positivity : 0 ≤ B * (factor p)^k * X^k)
  convert hh using 1
  · rw [show 8*k = 6*k+2*k by omega,pow_add]
    simp only [mul_pow,← pow_mul]
    ring
  · rw [show 2*k = k+k by omega,pow_add]
    ring

theorem Mesh.power (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) (hB : 0 < B) (hp : PowerBound k ε B)
    (hI : Piece M I) (hQ : I ⊆ base Q) (ha : Admissible Q α) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    (w*penalty p l w * sampled Q N I α β (band p l) k)^(2*k) ≤
      B * factor p ^ k * X^(2*k) := by
  have hh := hp h hI hQ ha hβ (Nat.one_le_cast.mpr (band_pos p g.positive)) (g.short h hw)
  have hn := h.npos
  have hm := h.mpos
  have hq := h.qpos
  have hx := h.positive
  have ht := penalty_nn p l w
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [ledger h.order]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (g.balance h) k) hB.le)
      (by positivity)).trans (ledger_end h hw hB)

def singleCost (B : ℝ) (p k : ℕ) := B * factor p ^ k + 1

theorem singleCost_one (hB : 0 < B) (p k : ℕ) : 1 ≤ singleCost B p k :=
  le_add_of_nonneg_left (mul_nonneg hB.le (pow_nonneg (factor_pos p).le k))

theorem Mesh.weighted_samples (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) (hB : 0 < B) (hp : PowerBound k ε B)
    (hI : Piece M I) (hQ : I ⊆ base Q) (ha : Admissible Q α) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    penalty p l w * sampled Q N I α β (band p l) k ≤ singleCost B p k * X/w := by
  have hk := h.order
  have hx := h.positive
  have hw' := hw.positive
  have hc := singleCost_one hB p k
  rw [le_div_iff₀ (by positivity),mul_comm _ (w:ℝ),← mul_assoc]
  apply le_of_pow_le_pow_left₀ (by omega : 2*k ≠ 0) (by positivity)
  refine (g.power h hw hB hp hI hQ ha hβ).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (show B * factor p ^ k ≤ singleCost B p k by unfold singleCost; linarith).trans ?_
  simpa only [pow_one] using pow_le_pow_right₀ hc (show 1 ≤ 2*k by omega)

end Bilinear

end
end
end Axes
