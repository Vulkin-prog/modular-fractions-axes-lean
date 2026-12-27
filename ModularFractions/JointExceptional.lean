module

public import ModularFractions.JointExcess
public import ModularFractions.RosserSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a single excess bound to a common exceptional set of moduli -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

open Filter
open scoped Topology
variable {k d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ : ℝ} {low : Bool}

open Bilinear Axes.Tree ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {I : Set ℝ}

variable {H D δ : ℝ} {E : ℕ → ℝ}

def GoodModulus (X z A B H : ℝ) (q : ℕ) :=
  ∀ {r : ℕ} {u v : ℝ} {I : Set ℝ}, r.Coprime q → Interval X u v I → H ≤ v-u →
    ((primes q r I).ncard:ℝ) ≤ A*mass X q u v ∧
    B*mass X q u v ≤ ((rough q r I z).ncard:ℝ)

def AlmostAll (X Q z A B H D : ℝ) :=
  ∃ S : Finset ℕ, S ⊆ dyad Q ∧ (S.card:ℝ) ≤ D ∧
    ∀ q ∈ dyad Q, q ∉ S → GoodModulus X z A B H q

theorem markov (hE : ∀ q, 0 ≤ E q) (h : (∑ q ∈ dyad Q, E q) ≤ Y)
    (ht : 0 < t) (hd : Y ≤ D*t) :
    ∃ S : Finset ℕ, S ⊆ dyad Q ∧ (S.card:ℝ) ≤ D ∧
      ∀ q ∈ dyad Q, q ∉ S → E q ≤ t := by
  let S := (dyad Q).filter (fun q ↦ t < E q)
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · apply le_of_mul_le_mul_right _ ht
    calc
      _ = ∑ _ ∈ S, t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ S, E q := sum_le_sum fun _ hq ↦ (mem_filter.mp hq).2.le
      _ ≤ ∑ q ∈ dyad Q, E q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ hE q
      _ ≤ _ := h.trans hd
  exact fun q hq hn ↦ le_of_not_gt fun hh ↦ hn (mem_filter.mpr ⟨hq,hh⟩)

theorem charge (hx : 1 < X) (hq : 0 < q) (hq' : (q:ℝ) ≤ 2*Q) (he : 0 ≤ ε)
    (ht : 0 ≤ t) (hl : t*(2*Q*log X) ≤ ε*H) (hv : H ≤ v-u) :
    t ≤ ε*mass X q u v := by
  have hf := Nat.totient_pos.mpr hq
  have hp := Real.log_pos hx
  rw [mass,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he' : (q.totient:ℝ) ≤ 2*Q := (Nat.cast_le.mpr (Nat.totient_le q)).trans hq'
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' hp.le) ht).trans
    (hl.trans (mul_le_mul_of_nonneg_left hv he))

theorem Joint.exceptional (h : Joint X Q z A B Y) (hx : 1 < X) (hq : 1 ≤ Q)
    (he : 0 ≤ ε) (ht : 0 < t) (hd : 8*Y ≤ D*t) (hl : t*(2*Q*log X) ≤ ε*H) :
    AlmostAll X Q z (A+ε) (B-ε) H D := by
  obtain ⟨F,hF,hs,hb⟩ := h
  obtain ⟨S,hS,hc,hu⟩ := markov hF hs ht hd
  refine ⟨S,hS,hc,?_⟩
  intro q hq' hn r u v I hr hI hi
  obtain ⟨h₁,h₂⟩ := (mem_dyad (zero_le_one.trans hq)).mp hq'
  have hp := Nat.cast_pos.mp ((zero_lt_one.trans_le hq).trans h₁)
  have he' := (hu q hq' hn).trans (charge hx hp h₂ he ht.le hl hi)
  have hw := hb q hq'
  constructor
  · linarith [hw.upper hr hI]
  linarith [hw.lower hr hI]

theorem charge_eventual (he : 0 < ε) (hc : 2*δ < c) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q : ℝ}, 0 < Q →
      X^(1-c+δ)/Q * (2*Q*log X) ≤ ε*X^(1-δ) := by
  filter_upwards [polylog 1 (1/ε) (sub_pos.mpr hc),eventually_ge_atTop (1:ℝ)] with X hl hx
  intro Q hQ
  have hx' := zero_lt_one.trans_le hx
  rw [pow_one,one_div,inv_mul_le_iff₀ he,Separation.baseCost] at hl
  have ht : 2*log X ≤ ε*X^(c-2*δ) := by linarith
  calc
    _ = X^(1-c+δ)*(2*log X) := by field_simp
    _ ≤ X^(1-c+δ)*(ε*X^(c-2*δ)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ε*X^(1-δ) := by
      rw [mul_left_comm,← Real.rpow_add hx']
      ring_nf

theorem exceptional_eventual (he : 0 < ε) (hc : 2*δ < c) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q z A B : ℝ}, 1 ≤ Q → Joint X Q z A B (X^(1-c)) →
      AlmostAll X Q z (A+ε) (B-ε) (X^(1-δ)) (8*Q*X^(-δ)) := by
  filter_upwards [charge_eventual he hc,eventually_gt_atTop (1:ℝ)] with X hh hx
  intro Q z A B hq h
  have hx' := zero_lt_one.trans hx
  have hq' := zero_lt_one.trans_le hq
  refine h.exceptional hx hq he.le (by positivity) ?_ (hh hq')
  apply le_of_eq
  rw [Real.rpow_add hx',Real.rpow_neg hx'.le]
  field_simp

end Rosser

end
end
end Axes
