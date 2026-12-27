module

public import ModularFractions.ListOrder
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic slices beginning at one half, including the final truncated block -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

def indexScale (j : ℕ) : ℝ := 2^j/2

theorem indexScale_lower (j : ℕ) : 1/2 ≤ indexScale j :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num)

theorem indexScale_pos (j : ℕ) : 0 < indexScale j :=
  lt_of_lt_of_le (by norm_num) (indexScale_lower _)

theorem indexScale_mem {q : ℕ} (hq : 0 < q) :
    q ∈ dyad (indexScale (Nat.clog 2 q)) := by
  rw [mem_dyad (indexScale_pos _).le, indexScale,mul_div_cancel₀ _ (by norm_num)]
  refine ⟨?_,by exact_mod_cast Nat.le_pow_clog (show 1 < 2 by decide) q⟩
  rcases eq_or_lt_of_le (show 1 ≤ q from hq) with h|h
  · subst q
    norm_num
  have ht := Nat.clog_pos (by decide : 1 < (2:ℕ)) h
  have he : (2:ℝ)^(Nat.clog 2 q-1) < q := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 h
  rwa [show (2:ℝ) ^ Nat.clog 2 q = 2^(Nat.clog 2 q-1) * 2 by
    rw [← pow_succ, Nat.sub_add_cancel ht],mul_div_cancel_right₀ _ (by norm_num)]

def slices (U : Finset ℕ) (j : ℕ) := U.filter (fun q ↦ Nat.clog 2 q = j)

theorem slices_sub {U : Finset ℕ} (hu : ∀ q ∈ U, 0 < q) (j : ℕ) :
    slices U j ⊆ dyad (indexScale j) := by
  intro q hq
  obtain ⟨hm,rfl⟩ := mem_filter.mp hq
  exact indexScale_mem (hu q hm)

theorem sum_slices {U : Finset ℕ} {n : ℕ} (hu : ∀ q ∈ U, q ≤ n)
    (a : ℕ → ℂ) :
    ∑ q ∈ U, a q = ∑ j ∈ range (Nat.clog 2 n+1), ∑ q ∈ slices U j, a q := by
  simp only [slices,sum_filter]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun q hq ↦ ?_
  have hm := mem_range.mpr (Nat.lt_succ_of_le (Nat.clog_mono_right 2 (hu q hq)))
  simp [sum_ite_eq,hm]

theorem dyadic_bound {U : Finset ℕ} {n : ℕ} (hu : ∀ q ∈ U, q ≤ n)
    (a : ℕ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j, (slices U j).Nonempty → ‖∑ q ∈ slices U j, a q‖ ≤ B) :
    ‖∑ q ∈ U, a q‖ ≤ (Nat.clog 2 n+1:ℝ)*B := by
  rw [sum_slices hu]
  refine (norm_sum_le _ _).trans ?_
  have he (j : ℕ) : ‖∑ q ∈ slices U j, a q‖ ≤ B := by
    rcases (slices U j).eq_empty_or_nonempty with h0|h1
    · simpa only [h0,sum_empty,norm_zero] using hb
    · exact h j h1
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    sum_le_sum (s := range (Nat.clog 2 n+1)) (fun j _ ↦ he j)

theorem clog_count {n : ℕ} {Y P L : ℝ} (h : Allowance Y P L) (hn : (n:ℝ) ≤ Y) :
    (Nat.clog 2 n+1:ℝ) ≤ 2*L := by
  rcases le_or_gt n 1 with hm|hm
  · rw [Nat.clog_of_right_le_one hm, Nat.cast_zero]
    linarith [h.one]
  have ht := Nat.clog_pos (by decide : 1 < (2:ℕ)) hm
  have he : (2:ℝ)^(Nat.clog 2 n-1) < n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 hm
  have hg := Real.log_le_log (by positivity) (he.le.trans (hn.trans
    (by linarith [h.scale] : Y ≤ 2*Y)))
  rw [Real.log_pow,Nat.cast_sub ht,Nat.cast_one] at hg
  have hl : 1/2 ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at this
    linarith
  have hp : (1:ℝ) ≤ Nat.clog 2 n := Nat.one_le_cast.mpr ht
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp), h.logarithm]

end Signals

end
end
end Axes
