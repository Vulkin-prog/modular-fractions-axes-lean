module

public import ModularFractions.ClassMaximum
public import ModularFractions.SavingRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bilinear theorem with a variable saving exponent -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε c x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

open Filter

theorem power_root (hx : 0 ≤ X) (hk : 0 < k) : (X^((1:ℝ)/k))^k = X := by
  rw [← Real.rpow_mul_natCast hx,div_mul_cancel₀ _ (by positivity),Real.rpow_one]

theorem budget_equiv (hk : 2 ≤ k) (hx : 0 < X) (hm : 0 < M) (hq : 0 < Q) (σ : ℝ) :
    M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) ↔
      M^(k-1)*Q^(k+1)*(X^σ)^(k-1) ≤ X^k := by
  have hk' : 0 < k-1 := by omega
  rw [Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    ← show (((k-1:ℕ):ℝ)) = k-1 by rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]]
  have ha := power_root (show 0 ≤ X^k/Q^(k+1) by positivity) hk'
  constructor
  · intro hm'
    have hh := pow_le_pow_left₀ (by positivity) hm' (k-1)
    rw [ha,mul_pow,le_div_iff₀ (by positivity)] at hh
    exact (le_of_eq (by ring)).trans hh
  intro hh
  refine le_of_pow_le_pow_left₀ hk'.ne' (by positivity) ?_
  rw [ha,mul_pow,le_div_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans hh

theorem input_window (hk : 2 ≤ k) (hs : 0 < σ) (hx : 1 ≤ X) (hq : √X ≤ Q)
    (hm : 1 ≤ M) (hm' : M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ))
    (hn : 1 ≤ N) (hn' : N ≤ Q^((1:ℝ)/k)) :
    Window X M N Q (X^σ) k := by
  have hx' := zero_lt_one.trans_le hx
  have hq' := (Real.sqrt_pos.mpr hx').trans_le hq
  exact ⟨hk,hx,one_le_rpow hx hs.le,hm,hn,(Real.sqrt_le_iff.mp hq).2,
    (pow_le_pow_left₀ (zero_le_one.trans hn) hn' k).trans_eq (power_root hq'.le (by omega)),
    (budget_equiv hk hx' (zero_lt_one.trans_le hm) hq' σ).mp hm'⟩

theorem variable_saving (hk : 2 ≤ k) (hs : 0 < σ) (hc : 0 < c) (hu : c < limit k σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      Window X M N Q (X^σ) k → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-c) := by
  obtain ⟨η,ε,hη,he,p,hp⟩ := exponent_choice hk hs hc hu
  obtain ⟨B,hB,h⟩ := power_bound hk he
  let δ := (η-c)/2
  have hd : 0 < δ := by unfold δ; linarith
  have ht := groupCost_pos hB p k
  refine ⟨2*(1+2/δ)^2*groupCost B p k,by positivity,?_⟩
  filter_upwards [hp] with X hw
  intro M N Q β hf hβ
  exact (hf.maximal_bound hw hB h hβ).trans
    (smooth_loss hf.scale (hc.trans hη) hd (by unfold δ; ring) ht)

theorem bilinear_saving (hk : 2 ≤ k) (hs : 0 < σ) (hc : 0 < c) (hu : c < limit k σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      √X ≤ Q → 1 ≤ M → M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) →
      1 ≤ N → N ≤ Q^((1:ℝ)/k) → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-c) := by
  obtain ⟨B,hB,h⟩ := variable_saving hk hs hc hu
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hb hx
  intro M N Q β hq hm hm' hn hn' hβ
  exact hb (input_window hk hs hx hq hm hm' hn hn') hβ

/-- Theorem 9.1, with the exponent printed in the article. -/
theorem bilinear_progressions (hk : 2 ≤ k) (hs : 0 < σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      √X ≤ Q → 1 ≤ M → M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) →
      1 ≤ N → N ≤ Q^((1:ℝ)/k) → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-σ/200) :=
  bilinear_saving hk hs (by positivity) (by linarith [one_sixteenth hk hs])

/-- A single admissible saving for all moment orders. -/
theorem seventeenth (hk : 2 ≤ k) (hs : 0 < σ) :
    ∃ B, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N Q : ℝ} {β : ℕ → ℂ},
      √X ≤ Q → 1 ≤ M → M ≤ (X^k/Q^(k+1))^((1:ℝ)/(k-1:ℝ))*X^(-σ) →
      1 ≤ N → N ≤ Q^((1:ℝ)/k) → (∀ i, ‖β i‖ ≤ 1) →
      bilinear X M N Q β ≤ B * X^(1-σ/17) :=
  bilinear_saving hk hs (by positivity) (by linarith [one_sixteenth hk hs])

end Bilinear

end
end
end Axes
