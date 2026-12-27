module

public import ModularFractions.TreeCover
public import ModularFractions.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A moment estimate for arbitrary interval choices on a common grid -/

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

open Axes.Tree

theorem depth (hy : 1 ≤ Y) (hs : Y ≤ 2*Y₀) (h : Allowance Y₀ 2 L) :
    ∃ i : ℕ, Y ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 2*Y ∧ (i:ℝ)+1 ≤ 2*L := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hy (by norm_num : (1:ℝ) < 2)
  refine ⟨j+1,hj'.le,by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hj (by norm_num),?_⟩
  have hh := Real.log_le_log (by positivity) (hj.trans hs)
  rw [Real.log_pow] at hh
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at ht
  push_cast
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith)
    (Nat.cast_nonneg (α := ℝ) j),h.logarithm]

theorem norm_power (S : Finset ι) (f : ι → ℂ) (hm : 0 < m) :
    ‖∑ j ∈ S, f j‖^m ≤ (S.card:ℝ)^(m-1) * ∑ j ∈ S, ‖f j‖^m := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa only [Nat.sub_add_cancel hm] using
    pow_sum_le_card_mul_sum_pow (s := S) (f := fun i ↦ ‖f i‖) (fun _ _ ↦ norm_nonneg _) (m-1)

theorem grid_power (hy : 0 ≤ Y) (hI : Segment Y I) (hd : Y ≤ (2:ℝ)^i) (hm : 0 < m)
    (f : ℕ → ℂ) :
    ‖∑ n ∈ I, f n‖^m ≤ ((i:ℝ)+1)^(m-1) *
      ∑ l ∈ range (i+1), (2:ℝ)^(m-1) * ∑ j ∈ axis l, ‖∑ n ∈ cell Y l j, f n‖^m := by
  rw [decompose hy hI.sub hd]
  refine (norm_power _ _ hm).trans ?_
  rw [card_range,Nat.cast_add,Nat.cast_one]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ ↦ ?_) (by positivity)
  refine (norm_power _ _ hm).trans ?_
  have h : ((nodes Y I l).card:ℝ) ≤ 2 := by exact_mod_cast nodes_card hy hI l
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h _)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity))
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)

theorem grid_max (hy : 0 ≤ Y) (hd : Y ≤ (2:ℝ)^i) (hm : 0 < m) (hB : 0 ≤ B)
    {f : ℕ → Signal} {J : ℕ → ℤ → Finset ℕ}
    (hJ : ∀ q ∈ dyad Q, ∀ x ∈ residues q, Segment Y (J q x))
    (hb : ∀ l ∈ range (i+1), ∑ j ∈ axis l,
      moment Q m (fun q x ↦ ∑ n ∈ cell Y l j, f n q x) ≤ B) :
    moment Q m (fun q x ↦ ∑ n ∈ J q x, f n q x) ≤ (2*((i:ℝ)+1))^m * B := by
  let G (l j : ℕ) : Field := fun q x ↦ ‖∑ n ∈ cell Y l j, f n q x‖^m
  let U (l : ℕ) : Field := fun q x ↦ (2:ℝ)^(m-1) * ∑ j ∈ axis l, G l j q x
  unfold moment
  refine (mono (g := fun q x ↦ ((i:ℝ)+1)^(m-1) * ∑ l ∈ range (i+1), U l q x)
    (fun q hq x hx ↦ grid_power hy (hJ q hq x hx) hd hm (fun n ↦ f n q x))).trans ?_
  rw [times,commute]
  have hu (l) (hl : l ∈ range (i+1)) : total Q (U l) ≤ 2^(m-1)*B := by
    unfold U
    rw [times,commute]
    exact mul_le_mul_of_nonneg_left (hb l hl) (by positivity)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hu) (by positivity)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,mul_pow]
  have hh : (2:ℝ)^(m-1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hB)
    (by positivity)).trans_eq (by ring)

end Maxima

end
end
end Axes
