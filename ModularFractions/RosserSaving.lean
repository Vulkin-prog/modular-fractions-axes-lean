module

public import ModularFractions.ErrorTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A power saving for the full Rosser remainder over the bilinear range -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

open Separation Axes.Tree
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open Bilinear
variable {Q C D U σ c ε : ℝ} {r l : ℕ} {α β : ℕ → ℂ}
    {f : ℕ → ℕ → ℂ}

open Filter

theorem polylog (d : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, C * baseCost X ^ d ≤ X^ε := by
  let δ : ℝ := ε/(d+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : ε = δ + δ*(d:ℝ) := by
    have := div_mul_cancel₀ ε (by positivity : (d+1:ℝ) ≠ 0)
    unfold δ
    linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (|C| * (2+2/δ)^d))] with X hx hl
  have hx' := zero_lt_one.trans_le hx
  have hc : baseCost X ≤ (2+2/δ) * X^δ := by
    have hh := Real.log_le_rpow_div hx'.le hd
    rw [add_mul,show 2/δ * X^δ = 2*(X^δ/δ) by ring,baseCost]
    linarith [one_le_rpow hx hd.le]
  have hb : 0 ≤ baseCost X := zero_le_one.trans (cost_one hx)
  calc
    _ ≤ |C| * ((2+2/δ) * X^δ)^d :=
      mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hb hc d) (pow_nonneg hb _) (abs_nonneg _)
    _ = (|C| * (2+2/δ)^d) * X^(δ*(d:ℝ)) := by
      rw [mul_pow,mul_assoc,Real.rpow_mul_natCast hx'.le]
    _ ≤ X^δ * X^(δ*(d:ℝ)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = X^ε := by rw [← Real.rpow_add hx',← heq]

theorem Bounds.mono (h : Bounds low y z X Q C) (hle : C ≤ D) :
    Bounds low y z X Q D := by
  obtain ⟨E,hE,hs,he⟩ := h
  exact ⟨E,hE,hs.trans hle,he⟩

theorem price_saving {b : ℝ} (l : ℕ) (B : ℝ) (hc : c < b) :
    ∀ᶠ X : ℝ in atTop, price l X * (B*X^(1-b)) ≤ X^(1-c) := by
  filter_upwards [polylog (31+6*l) ((words l).card*B) (sub_pos.mpr hc),
    eventually_gt_atTop (0:ℝ)] with X he hx
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ X^(1-b))).trans_eq ?_)
  · unfold price
    ring
  rw [← Real.rpow_add hx]
  ring_nf

/-- All reduced classes and real endpoints simultaneously, with no imported
well-factorability hypothesis. The number of large primes is bounded by `l`. -/
theorem error_saving (hk : 2 ≤ k) (hs : 0 < σ) (hc : 0 < c)
    (hu : c < limit k σ) (l : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {M N Q y z T : ℝ} {low : Bool},
      Bilinear.Window X M N Q (X^σ) k → Room low y z T M N l →
      Bounds low y z X Q (X^(1-c)) := by
  let b := (c+limit k σ)/2
  have hcb : c < b := by unfold b; linarith
  obtain ⟨B,hB,h⟩ := variable_saving hk hs (hc.trans hcb) (by unfold b; linarith)
  filter_upwards [h,price_saving l B hcb] with X hw he
  intro M N Q y z T low hW hR
  have hx := hW.positive
  exact (hR.transfer hW (D := B*X^(1-b)) (by positivity)
    (fun _ hβ ↦ hw hW hβ)).mono he

end Rosser

end
end
end Axes
