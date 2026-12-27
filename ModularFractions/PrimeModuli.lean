module

public import ModularFractions.PrimeBounds
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A power saving even relative to the primes in the dyadic block -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

-- The dyadic prime count is adapted from PrimeResidues.PrimeWindow.
-- Brice Pouly, Apache 2.0. See NOTICE for the original revision.
variable {U V : ℝ}
def window (U V : ℝ) := Nat.primesLE ⌊V⌋₊ \ Nat.primesLE ⌊U⌋₊

theorem window_card (hu : U ≤ V) :
    ((window U V).card:ℝ) =
      (⌊V⌋₊.primeCounting:ℝ) - (⌊U⌋₊.primeCounting:ℝ) := by
  have he := Nat.primesLE_mono (Nat.floor_mono hu)
  rw [window,card_sdiff_of_subset he,Nat.cast_sub (card_le_card he),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

theorem pnt (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, (1-ε)*(Y/log Y) ≤ (⌊Y⌋₊.primeCounting:ℝ) ∧
      (⌊Y⌋₊.primeCounting:ℝ) ≤ (1+ε)*(Y/log Y) := by
  filter_upwards [Nat.isEquivalent_primeCounting.isLittleO.def he,
    eventually_gt_atTop 1] with Y h hy
  have hy' := zero_lt_one.trans hy
  have hl := log_pos hy
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < Y/log Y)] at h
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor <;> linarith

theorem prime_dyad :
    ∀ᶠ Y : ℝ in atTop, Y/(4*log Y) ≤ ((window Y (2*Y)).card:ℝ) ∧
      ((window Y (2*Y)).card:ℝ) ≤ 3*Y/log Y := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (pnt (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop Z,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 8)] with Y h hy hl
  have hp := zero_lt_one.trans hy
  have hg := log_pos hy
  have he : log (2*Y) ≤ 5/4 * log Y := by
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he' := log_le_log hp (by linarith : Y ≤ 2*Y)
  have he'' := hg.trans_le he'
  have hw : (8/5)*(Y/log Y) ≤ 2*Y/log (2*Y) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hg he'']
    nlinarith
  have hw' : 2*Y/log (2*Y) ≤ 2*(Y/log Y) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hg he'
  rw [window_card (by linarith : Y ≤ 2*Y)]
  obtain ⟨h₁,h₂⟩ := hZ Y h
  obtain ⟨h₃,h₄⟩ := hZ (2*Y) (by linarith)
  rw [show Y/(4*log Y) = (1/4)*(Y/log Y) by ring,mul_div_assoc]
  constructor <;> linarith [show 0 ≤ Y / log Y by positivity]




def primeBlock (Q : ℝ) := (dyad Q).filter Nat.Prime

theorem block_eq (Q : ℝ) : primeBlock Q = window Q (2*Q) := by
  ext p
  rw [primeBlock,mem_filter,dyad,mem_Ioc,window,Finset.mem_sdiff,
    Nat.mem_primesLE,Nat.mem_primesLE]
  grind

theorem prime_lower :
    ∀ᶠ Y : ℝ in atTop, Y/(4*log Y) ≤ ((primeBlock Y).card:ℝ) := by
  filter_upwards [prime_dyad] with Y h
  rw [block_eq]
  exact h.1

theorem relative_prime (hw : 0 < ω) (hu : ω ≤ 1) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, 8*X^ω*X^(-δ) ≤ ((primeBlock (X^ω)).card:ℝ)*X^(-(δ/2)) := by
  filter_upwards [Rosser.polylog 1 16 (by positivity : 0 < δ/2),
    (tendsto_rpow_atTop hw).eventually prime_lower,eventually_gt_atTop (1:ℝ)] with X hh hl hx
  have hx' := zero_lt_one.trans hx
  have hp := Real.one_lt_rpow hx hw
  have hlog := Real.log_pos hp
  have h₁ := Real.log_le_log (zero_lt_one.trans hp) (Real.rpow_le_self_of_one_le hx.le hu)
  rw [pow_one,Separation.baseCost] at hh
  have h₂ : 8*(4*log (X^ω)) ≤ X^(δ/2) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = 8*(4*log (X^ω))*(X^ω*X^(-δ)) := by ring
    _ ≤ X^(δ/2)*(X^ω*X^(-δ)) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hx']; ring_nf

theorem prime_fraction (h : Branch k ω) (hd : 0 < δ) {E : ℝ → Finset ℕ}
    (he : ∀ᶠ X : ℝ in atTop, ((E X).card:ℝ) ≤ 8*X^ω*X^(-δ)) :
    Tendsto (fun X ↦ (((E X) ∩ primeBlock (X^ω)).card:ℝ) / (primeBlock (X^ω)).card)
      atTop (𝓝 0) := by
  have hw : 0 < ω := by linarith [h.half]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_rpow_neg_atTop (by positivity : 0 < δ/2))
  filter_upwards [he,relative_prime hw h.lt.le hd,eventually_gt_atTop (0:ℝ)] with X hh hc hx
  have hh' := (Nat.cast_le (α := ℝ)).mpr (card_le_card
    (inter_subset_left (s₁ := E X) (s₂ := primeBlock (X^ω))))
  have hp : (0:ℝ) < (primeBlock (X^ω)).card :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hc) (by positivity)
  exact (div_le_iff₀ hp).mpr ((hh'.trans (hh.trans hc)).trans_eq (mul_comm ..))

end BrunTitchmarsh

end
end
end Axes
