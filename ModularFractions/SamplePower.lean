module

public import ModularFractions.BilinearRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hölder and the closed modular moment over sampled pairs -/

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

def sampled (Q N : ℝ) (I : Finset ℕ) (α : ℕ → ℕ) (β : ℕ → ℂ) (b k : ℕ) :=
  ∑ u ∈ pairs Q I, maximum N b k β u.1 (label u.1 (α u.1) u.2)

theorem sampled_nn (Q N : ℝ) (I : Finset ℕ) (α : ℕ → ℕ) (β : ℕ → ℂ) (b k : ℕ) :
    0 ≤ sampled Q N I α β b k :=
  sum_nonneg fun _ _ ↦ maximum_nn ..

theorem sampled_holder (h : Window X M N Q U k) (hI : Piece M I)
    (hQ : I ⊆ base Q) (ha : Admissible Q α) (β : ℕ → ℂ) (b : ℕ) :
    sampled Q N I α β b k ^ (2*k) ≤ (4*Q*M)^(2*k-1) *
      (2*Q*peakSum N b Q k (closed N (shortRow b β))) := by
  let f (q : ℕ) (z : ℤ) := maximum N b k β q z
  have hf (q : ℕ) (z : ℤ) : 0 ≤ f q z := maximum_nn ..
  have H := pow_sum_le_card_mul_sum_pow (s := pairs Q I)
    (f := fun u ↦ f u.1 (label u.1 (α u.1) u.2)) (fun _ _ ↦ hf ..) (2*k-1)
  have hk := h.order
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at H
  have hm := h.mpos
  have hq := h.qpos
  refine H.trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (card_pairs hq.le hm.le hI) _) ?_
    (sum_nonneg fun _ _ ↦ pow_nonneg (hf ..) _) (by positivity))
  exact sample_moment hq.le hQ ha (f := fun q z ↦ f q z^(2*k))
    (fun q z ↦ pow_nonneg (hf q z) _)

def PowerBound (k : ℕ) (ε B : ℝ) : Prop :=
  ∀ {X M N Q U : ℝ} {I : Finset ℕ} {α : ℕ → ℕ} {β : ℕ → ℂ} {b : ℕ},
      Window X M N Q U k → Piece M I → I ⊆ base Q → Admissible Q α →
      (∀ i, ‖β i‖ ≤ 1) → 1 ≤ (b:ℝ) → (b:ℝ) ≤ N →
      sampled Q N I α β b k ^ (2*k) ≤
        B * X^ε * (Q*M)^(2*k-1) * Q^2 * ((b:ℝ)*N)^k

theorem power_bound (hk : 2 ≤ k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ PowerBound k ε B := by
  obtain ⟨B,hB,h⟩ := closed_maxima (by omega : 0 < k) he
  refine ⟨4^(2*k-1)*4*B*6^ε,by positivity,?_⟩
  intro X M N Q U I α β b hw hI hQ ha hβ hb hn
  have hq := hw.qpos
  have hm := hw.mpos
  have hn' := hw.npos
  have hx := hw.positive
  have hs := hw.size_bound hn he
  have ht := h hb hn (by linarith [hw.qscale] : 1/2 ≤ Q) (shortRow_panel hβ N b)
    (fun n _ ↦ shortRow_variation hβ b n)
  have ht' := ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hB.le)
    (hw.price_bound b) (by unfold price; positivity) (by positivity))
  refine (sampled_holder hw hI hQ ha β b).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (by positivity))
      (by positivity)).trans_eq ?_)
  rw [mul_assoc (4:ℝ) Q M,mul_pow 4]
  ring

end Bilinear

end
end
end Axes
