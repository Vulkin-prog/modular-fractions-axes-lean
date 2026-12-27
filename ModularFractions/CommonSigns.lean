module

public import ModularFractions.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One deterministic choice of block signs, common to every modulus and residue -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

theorem power_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) :
    a^k + b^k ≤ (a+b)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) _) ha)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) _) hb)

theorem power_sign (hk : 0 < k) (x y : ℂ) :
    2*(‖x‖^(2*k) + ‖y‖^(2*k)) ≤ ‖x+y‖^(2*k) + ‖x-y‖^(2*k) := by
  simp only [pow_mul]
  have h := add_pow_le (sq_nonneg ‖x+y‖) (sq_nonneg ‖x-y‖) k
  rw [parallelogram_law_with_norm ℂ,mul_pow,show (2:ℝ)^k = 2^(k-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel hk],mul_assoc] at h
  exact (mul_le_mul_of_nonneg_left (power_add (sq_nonneg _) (sq_nonneg _) hk)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_mul_le_mul_left h (by positivity))

theorem plus (Q : ℝ) (f g : Field) :
    total Q (fun q x ↦ f q x + g q x) = total Q f + total Q g := by
  simp only [total,sum_add_distrib,add_div]

theorem good_sign (hk : 0 < k) (Q : ℝ) (f g : Signal) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ moment Q (2*k) f + moment Q (2*k) g ≤
      moment Q (2*k) (fun q x ↦ f q x + z*g q x) := by
  have hh := mono (Q := Q) (f := fun q x ↦ 2*(‖f q x‖^(2*k)+‖g q x‖^(2*k)))
    (g := fun q x ↦ ‖f q x+g q x‖^(2*k)+‖f q x-g q x‖^(2*k))
    (fun q _ x _ ↦ power_sign hk _ _)
  rw [times,plus,plus] at hh
  unfold moment
  by_cases h : total Q (fun q x ↦ ‖f q x‖^(2*k)) + total Q (fun q x ↦ ‖g q x‖^(2*k)) ≤
      total Q (fun q x ↦ ‖f q x+g q x‖^(2*k))
  · exact ⟨1,by simp,by simpa only [one_mul] using h⟩
  refine ⟨-1,by simp,?_⟩
  simp only [neg_one_mul,← sub_eq_add_neg]
  linarith

theorem signs (hk : 0 < k) (Q : ℝ) (S : Finset ι) (f : ι → Signal) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ ∑ i ∈ S, moment Q (2*k) (f i) ≤
      moment Q (2*k) (fun q x ↦ ∑ i ∈ S, z i * f i q x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1,by simp,by rw [sum_empty]; apply moment_nn⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨w,hw,hh⟩ := good_sign hk Q (fun q x ↦ ∑ j ∈ S, z j * f j q x) (f i)
    refine ⟨Function.update z i w,fun j ↦ ?_,?_⟩
    · by_cases he : j = i
      · simpa only [he,Function.update_self] using hw
      simpa only [Function.update_of_ne he] using hz j
    rw [sum_insert hi,add_comm]
    refine (add_le_add_left h _).trans (hh.trans_eq ?_)
    congr 1
    funext q x
    rw [sum_insert hi,Function.update_self,add_comm]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

end Maxima

end
end
end Axes
