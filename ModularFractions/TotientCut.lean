module

public import ModularFractions.MainConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact normalization at a reduced modulus and the contribution of the omitted primes -/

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

def remPrimes (q : ℕ) (z : ℝ) := q.primeFactors.filter (fun p : ℕ ↦ z ≤ (p:ℝ))
def density (q : ℕ) (z : ℝ) := (q.totient : ℝ)/q * (Rk q z/R z)

theorem euler_prod (hq : 0 < q) :
    (q.totient : ℝ)/q = ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
  have he := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at he
  rw [div_eq_iff (by positivity : (q:ℝ) ≠ 0),mul_comm]
  exact he

theorem density_eq (hq : 0 < q) (z : ℝ) :
    density q z = ∏ p ∈ remPrimes q z, (1 - (p:ℝ)⁻¹) := by
  have ha := prod_filter_mul_prod_filter_not (primesLT z) (fun p : ℕ ↦ p ∣ q)
    (fun p : ℕ ↦ 1 - (p:ℝ)⁻¹)
  have hc : (primesLT z).filter (fun p : ℕ ↦ p ∣ q) =
      q.primeFactors.filter (fun p : ℕ ↦ (p:ℝ) < z) := by
    ext p
    rw [mem_filter,mem_filter,mem_primesLT,Nat.mem_primeFactors]
    exact ⟨fun h ↦ ⟨⟨h.1.1,h.2,hq.ne'⟩,h.1.2⟩,fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩⟩
  rw [hc] at ha
  have hb := prod_filter_mul_prod_filter_not q.primeFactors (fun p : ℕ ↦ (p:ℝ) < z)
    (fun p : ℕ ↦ 1 - (p:ℝ)⁻¹)
  simp only [not_lt] at hb
  rw [density,euler_prod hq,← hb,← mul_div_assoc,div_eq_iff (R_pos z).ne',remPrimes,Rk,
    primesLTk,R,← ha]
  ring

theorem factor_nn (hp : Nat.Prime p) : 0 ≤ 1 - (p:ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))

theorem density_le (hq : 0 < q) (z : ℝ) : density q z ≤ 1 := by
  rw [density_eq hq]
  exact prod_le_one₀ (fun _ hp ↦ factor_nn (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
    (fun p _ ↦ sub_le_self _ (by positivity))

theorem density_nn (hq : 0 < q) (z : ℝ) : 0 ≤ density q z := by
  rw [density_eq hq]
  exact prod_nonneg fun _ hp ↦ factor_nn (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

theorem prod_lower (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (hz : 0 < z) (h : ∀ p ∈ S, z ≤ (p:ℝ)) :
    1 - S.card/z ≤ ∏ p ∈ S, (1 - (p:ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self ..)
    have h₁ := ih (fun i hi ↦ hs i (mem_insert_of_mem hi)) (fun i hi ↦ h i (mem_insert_of_mem hi))
    have h₂ : (p:ℝ)⁻¹ ≤ 1/z := by
      rw [← one_div]
      exact one_div_le_one_div_of_le hz (h p (mem_insert_self ..))
    rw [prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (factor_nn hp'))
    nlinarith [show 0 ≤ (p:ℝ)⁻¹*(S.card/z) by positivity]

theorem large_factors (hq : 0 < q) (hz : 1 ≤ z) (hl : (q:ℝ) < z^l) :
    (remPrimes q z).card < l := by
  let S := remPrimes q z
  have hd : (∏ p ∈ S, p) ≤ q :=
    Nat.le_of_dvd hq ((prod_dvd_prod_of_subset S _ id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd q))
  by_contra! h
  apply hl.not_ge
  calc
    _ ≤ z^S.card := pow_le_pow_right₀ hz h
    _ = ∏ _p ∈ S, z := by simp
    _ ≤ ∏ p ∈ S, (p:ℝ) :=
      prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans hz) (fun _ hp ↦ (mem_filter.mp hp).2)
    _ ≤ q := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hd

theorem density_limit (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ 2*X →
      1 - ε ≤ density q (X^a) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2/a)
  have he' : (2:ℝ) < a*l := by rwa [mul_comm,← div_lt_iff₀ ha]
  filter_upwards [eventually_gt_atTop (2:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop ((l:ℝ)/ε))] with X hx hle
  intro q hq hq'
  have hx' : 1 < X := by linarith
  have hz := one_le_rpow hx'.le ha.le
  have hh : (q:ℝ) < (X^a)^l := by
    refine hq'.trans_lt ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact lt_trans (show 2*X < X^(2:ℝ) by rw [Real.rpow_two]; nlinarith)
      (Real.rpow_lt_rpow_of_exponent_lt hx' he')
  have hc := large_factors hq hz hh
  have hs : ((remPrimes q (X^a)).card:ℝ) / X^a ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (Nat.cast_le.mpr hc.le).trans ((div_le_iff₀ he).mp hle)
  rw [density_eq hq]
  exact (sub_le_sub_left hs _).trans (prod_lower _
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    (zero_lt_one.trans_le hz) (fun _ hp ↦ (mem_filter.mp hp).2))

end Rosser

end
end
end Axes
