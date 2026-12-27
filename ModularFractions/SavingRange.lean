module

public import ModularFractions.SmoothingExponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponent range after both logarithmic losses -/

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

def limit (k : ℕ) (σ : ℝ) := σ*((k-1:ℕ):ℝ)/(8*k:ℝ)

theorem one_sixteenth (hk : 2 ≤ k) (hs : 0 < σ) : σ/16 ≤ limit k σ := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [limit,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,le_div_iff₀ (by positivity)]
  nlinarith

theorem limit_lt (hk : 2 ≤ k) (hs : 0 < σ) : 2*limit k σ < σ := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [limit,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  nlinarith

theorem exponent_choice (hk : 2 ≤ k) (hs : 0 < σ) (hc : 0 < c) (hu : c < limit k σ) :
    ∃ η ε : ℝ, c < η ∧ 0 < ε ∧ ∃ p,
      ∀ᶠ X : ℝ in atTop, Padding p (width η X) k X (X^σ) ε := by
  obtain ⟨η,hη,hη'⟩ := exists_between hu
  have hl : 2*η < σ := by linarith [limit_lt hk hs]
  have ht := (lt_div_iff₀ (by positivity : 0 < (8*k:ℝ))).mp hη'
  refine ⟨η,_,hη,sub_pos.mpr ht,choose_padding (hc.trans hη) hl ?_⟩
  linarith

theorem log_cost (hx : 1 ≤ X) (hδ : 0 < δ) :
    (1+2*log X)^2 ≤ (1+2/δ)^2*X^(2*δ) := by
  have hx' := zero_lt_one.trans_le hx
  have hl := Real.log_le_rpow_div hx'.le hδ
  rw [show 2*δ = δ*((2:ℕ):ℝ) by push_cast; ring,Real.rpow_mul_natCast hx'.le,← mul_pow]
  apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hx])
  have he : 2/δ * X^δ = 2*(X^δ/δ) := by ring
  rw [add_mul,one_mul,he]
  linarith [one_le_rpow hx hδ.le]

theorem smooth_loss (hx : 1 ≤ X) (hη : 0 < η) (hδ : 0 < δ)
    (hc : 2*δ+1-η = 1-c) (hC : 0 < C) :
    (1+2*log X)^2*(C*X/(width η X:ℝ)) ≤ 2*(1+2/δ)^2*C*X^(1-c) := by
  have hx' := zero_lt_one.trans_le hx
  have hw := zero_lt_one.trans_le (width_one hx hη)
  have he : C*X/(width η X:ℝ) ≤ 2*C*X/X^η := by
    rw [div_le_div_iff₀ hw (by positivity)]
    exact (mul_le_mul_of_nonneg_left (width_large hx hη) (by positivity : 0 ≤ C*X)).trans_eq (by ring)
  refine (mul_le_mul (log_cost hx hδ) he (by positivity) (by positivity)).trans_eq ?_
  rw [← hc,Real.rpow_sub hx',Real.rpow_add hx',Real.rpow_one]
  ring

end Bilinear

end
end
end Axes
