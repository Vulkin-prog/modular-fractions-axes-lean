module

public import ModularFractions.Quadrature
public import ModularFractions.Primitive
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coprime quadrature by Möbius inversion -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {C B K M : ℝ} {d P : ℕ} {f : ℝ → ℝ}

def sampleUnit (C B : ℝ) (P : ℕ) (f : ℝ → ℝ) :=
  ∑ m ∈ segment C B with P.Coprime m, f (m/B) / B

theorem mem_segment_mul (hc : 0 ≤ C) (hb : 0 < B) (hd : 0 < d) {m : ℕ} :
    d*m ∈ segment C B ↔ m ∈ segment C (B/d) := by
  rw [mem_segment hc hb, mem_segment hc (by positivity), Nat.cast_mul, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_comm (m:ℝ)]
  simp [Nat.mul_pos_iff_of_pos_left hd]

theorem sum_segment_mul {E : Type*} [AddCommMonoid E] (hc : 0 ≤ C) (hb : 0 < B)
    (hd : 0 < d) (g : ℕ → E) :
    ∑ m ∈ segment C B with d ∣ m, g m = ∑ n ∈ segment C (B/d), g (d*n) := by
  symm
  refine sum_bij (fun n _ ↦ d*n)
    (fun n hn ↦ mem_filter.mpr ⟨(mem_segment_mul hc hb hd).mpr hn,dvd_mul_right _ _⟩)
    (fun _ _ _ _ he ↦ mul_left_cancel₀ hd.ne' he) ?_ (fun _ _ ↦ rfl)
  intro m hm
  obtain ⟨he,n,rfl⟩ := mem_filter.mp hm
  exact ⟨n,(mem_segment_mul hc hb hd).mp he,rfl⟩

theorem mobius_real (hp : 0 < P) (m : ℕ) :
    ∑ d ∈ P.divisors with d ∣ m, (μ d:ℝ) = if P.Coprime m then 1 else 0 := by
  apply Complex.ofReal_injective
  simpa only [mob,Complex.ofReal_sum,Complex.ofReal_intCast,Int.natCast_dvd_natCast,
    Int.natAbs_natCast,Nat.coprime_comm (n := m),apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] using mob_sum hp m

theorem sampleUnit_eq (hc : 0 ≤ C) (hb : 0 < B) (hp : 0 < P) (f : ℝ → ℝ) :
    sampleUnit C B P f = ∑ d ∈ P.divisors, (μ d:ℝ)/d * gridSample C (B/d) f := by
  have he (m : ℕ) :
      (if P.Coprime m then f (m/B) / B else 0) =
        ∑ d ∈ P.divisors, (if d ∣ m then (μ d:ℝ) * (f (m/B)/B) else 0) := by
    rw [← sum_filter, ← sum_mul, mobius_real hp]
    split <;> simp
  simp only [sampleUnit,sum_filter,he]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [← sum_filter, sum_segment_mul hc hb hd', gridSample, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Nat.cast_mul, div_div_eq_mul_div (m:ℝ), mul_comm (m:ℝ)]
  field_simp

theorem fraction_of_units (hp : 0 < P) :
    (∑ d ∈ P.divisors, (μ d:ℝ)/d) = (P.totient:ℝ)/P := by
  have he : segment 1 P = Ico 1 (1+P) := by
    simp only [segment, one_mul, Nat.floor_natCast]
    ext x
    rw [mem_Icc,mem_Ico]
    omega
  have h := sampleUnit_eq (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_pos.mpr hp) hp (fun _ ↦ 1)
  have hc (d : ℕ) (hd : d ∈ P.divisors) : gridSample 1 ((P:ℝ)/d) (fun _ ↦ 1) = 1 := by
    have hu := Nat.pos_of_mem_divisors hd
    have hx : (⌊1 * ((P:ℝ)/d)⌋₊:ℝ) = (P:ℝ)/d := by
      rw [one_mul, ← Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity), Nat.floor_natCast]
    rw [gridSample, sum_const, segment_card, nsmul_eq_mul, hx, mul_one_div, div_self (by positivity)]
  rw [sampleUnit, he, sum_const, Nat.filter_coprime_Ico_eq_totient, nsmul_eq_mul,
    mul_one_div] at h
  exact (sum_congr rfl fun d hd ↦ ((congrArg (fun z ↦ (μ d:ℝ)/d * z) (hc d hd)).trans
    (mul_one _)).symm).trans h.symm

theorem gridError_nonneg (hf : GridTest C K M f) : 0 ≤ gridError C K M := by
  have hc := hf.length
  have hm := hf.height
  have hk := hf.slope
  unfold gridError
  positivity

theorem unit_error_scalar (hf : GridTest C K M f) (hb : 0 < B) (hd : 0 < d) :
    |(μ d:ℝ)/d * (gridSample C (B/d) f - ∫ x in (0:ℝ)..C, f x)| ≤
        gridError C K M * min 1 (1/B) := by
  have h₀ := gridError_nonneg hf
  have hm : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (d:ℝ))]
  refine (mul_le_mul (div_le_div_of_nonneg_right hm (by positivity))
    (hf.full (by positivity)) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h₀
  refine le_min ?_ ?_
  · simpa only [mul_one] using (mul_le_mul_of_nonneg_left
      (min_le_left (1:ℝ) (1/(B/d))) (show 0 ≤ 1/(d:ℝ) by positivity)).trans
        (by rw [mul_one,div_le_one (by positivity)]; exact_mod_cast hd : (1/(d:ℝ)) * 1 ≤ 1)
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : (0:ℝ) ≤ 1/d)).trans_eq ?_
    field_simp

theorem sampleUnit_error (hf : GridTest C K M f) (hb : 0 < B) (hp : 0 < P) :
    |sampleUnit C B P f - P.totient / (P:ℝ) * (∫ x in (0:ℝ)..C, f x)| ≤
      P.divisors.card * (gridError C K M * min 1 (1/B)) := by
  rw [sampleUnit_eq hf.length.le hb hp, ← fraction_of_units hp, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd ↦ ?_
  rw [← mul_sub]
  exact unit_error_scalar hf hb (Nat.pos_of_mem_divisors hd)

end
end
end Axes
