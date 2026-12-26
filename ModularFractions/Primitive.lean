module

public import ModularFractions.Shape
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Opening the coprimality condition on the numerators -/

namespace Axes
open Finset PrimeVariance ArithmeticFunction
open scoped ArithmeticFunction.Moebius

@[expose] public section
noncomputable section

def mob (n : ℕ) := (μ n : ℂ)

theorem mob_bound (n : ℕ) : ‖mob n‖ ≤ 1 := by
  rw [mob,Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem mob_sum {n : ℕ} (hn : 0 < n) (i : ℤ) :
    ∑ f ∈ n.divisors with (↑(f : ℕ) : ℤ) ∣ i, mob f =
      if i.natAbs.Coprime n then 1 else 0 := by
  have he : n.divisors.filter (fun f : ℕ ↦ (f : ℤ) ∣ i) = (i.natAbs.gcd n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Int.natCast_dvd, Nat.dvd_gcd_iff,
      hn.ne', (Nat.gcd_pos_of_pos_right _ hn).ne', ne_eq, not_false_eq_true,
      true_and, and_comm]
  have hs : ∑ f ∈ (i.natAbs.gcd n).divisors, μ f =
      if i.natAbs.gcd n = 1 then 1 else 0 := by
    rw [← coe_zeta_mul_apply,coe_zeta_mul_moebius,ArithmeticFunction.one_apply]
  unfold mob
  rw [he,← Int.cast_sum,hs]
  simp [Nat.Coprime]

theorem mob_filter {n : ℕ} (hn : 0 < n) (S : Finset ℤ) (g : ℤ → ℂ) :
    ∑ i ∈ S with i.natAbs.Coprime n, g i =
      ∑ f ∈ n.divisors, mob f * ∑ i ∈ S with (f : ℤ) ∣ i, g i := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have he := congrArg (fun z : ℂ ↦ z * g i) (mob_sum hn i)
  simpa only [sum_filter, sum_mul, ite_mul, mul_ite, mul_zero, zero_mul, one_mul] using he.symm

theorem mem_box_scaling {f : ℕ} (hf : 0 < f) (H : ℝ) (i : ℤ) :
    i ∈ box (H/f) ↔ (f:ℤ)*i ∈ box H := by
  rw [mem_box,mem_box,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos (by positivity : 0 < (f:ℝ)), le_div_iff₀ (by positivity), mul_comm]

theorem sum_box_multiples {f : ℕ} (hf : 0 < f) (H : ℝ) (g : ℤ → ℂ) :
    ∑ i ∈ box H with (f : ℤ) ∣ i, g i =
      ∑ j ∈ box (H/f), g (f*j) := by
  symm
  apply sum_bij (fun i _ ↦ (f : ℤ)*i)
  · exact fun i hi ↦ mem_filter.mpr ⟨(mem_box_scaling hf H _).mp hi,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he ↦ mul_left_cancel₀ (by positivity : (f:ℤ) ≠ 0) he
  · intro j hj
    obtain ⟨he,k,rfl⟩ := mem_filter.mp hj
    exact ⟨k,(mem_box_scaling hf H _).mpr he,rfl⟩
  · exact fun _ _ ↦ rfl

namespace Shape

def uncut (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (f n : ℕ) :=
  wave (box (s.H / f)) (stride f (a n)) (f * s.freq q x t n)

/-- Exact formula retaining the complex coefficients. -/
theorem term_mob (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) {n : ℕ}
    (hn : 0 < n) :
    s.term a q x t n = ∑ f ∈ n.divisors, mob f * s.uncut a q x t f n := by
  rw [term,wave,primitive,mob_filter hn]
  refine sum_congr rfl fun f hf ↦ ?_
  rw [sum_box_multiples (Nat.pos_of_mem_divisors hf),uncut,wave]
  apply congrArg (mob f * ·)
  exact sum_congr rfl fun j _ ↦ by
    rw [Int.cast_mul,Int.cast_natCast, stride, mul_comm (f:ℝ), mul_assoc]

theorem term_le (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) {n : ℕ}
    (hn : 0 < n) :
    ‖s.term a q x t n‖ ≤ ∑ f ∈ n.divisors, ‖s.uncut a q x t f n‖ := by
  rw [s.term_mob a q x t hn]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mob_bound f)

end Shape

end
end
end Axes
