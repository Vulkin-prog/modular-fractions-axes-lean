module

public import ModularFractions.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact logarithmic cost for comparing two integers -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Separation

variable {I J : Finset ℕ} {C D H X Y : ℝ} {a b k i j m n d e : ℕ}
    {f g : ℕ → ℕ → ℂ} {P Q : ℕ → ℕ → Prop}

theorem eq_phase (hb : 0 < b) (hm : m < b) (hn : n < b) :
    bit (m=n) = ∑ r ∈ range b, (b:ℂ)⁻¹ *
      phase ((m:ℝ)*(0-r/(b:ℝ))) * phase (-((n:ℝ)*(0-r/(b:ℝ)))) := by
  let h := (m:ℤ)-n
  have hh : |h| < (b:ℤ) := by unfold h; rw [abs_lt]; omega
  have he (r : ℕ) : (b:ℂ)⁻¹ * phase ((m:ℝ)*(0-r/(b:ℝ))) *
      phase (-((n:ℝ)*(0-r/(b:ℝ)))) = (b:ℂ)⁻¹ * phase ((h:ℝ)*(0-r/(b:ℝ))) := by
    rw [mul_assoc,← phase_add]
    unfold h
    push_cast
    ring_nf
  simp only [he,← mul_sum,Bilinear.lattice_frequency hb hh]
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hi : h = 0 ↔ m = n := by unfold h; omega
  by_cases hmn : m = n <;> simp [hi,bit,hmn]

theorem rep_eq (hb : 0 < b) {u v : ℕ → ℕ} (hu : ∀ i ∈ I, u i < b)
    (hv : ∀ j ∈ J, v j < b) :
    Rep I J 1 (fun i j ↦ bit (u i = v j)) := by
  refine ⟨ℕ,range b,fun _ ↦ (b:ℂ)⁻¹,fun r i ↦ phase ((u i:ℝ)*(0-r/(b:ℝ))),
    fun r j ↦ phase (-((v j:ℝ)*(0-r/(b:ℝ)))),?_,
    fun _ _ _ ↦ (phase_norm _).le,fun _ _ _ ↦ (phase_norm _).le,?_⟩
  · rw [sum_const,card_range,nsmul_eq_mul,norm_inv,Complex.norm_natCast,
      mul_inv_cancel₀ (by positivity)]
  exact fun i hi j hj ↦ eq_phase hb (hu i hi) (hv j hj)

theorem bit_step (m n : ℕ) :
    bit (m < n) = bit (m/2 < n/2) + bit (m/2 = n/2) *
      (bit (m%2 = 0) * bit (n%2 = 1)) := by
  rw [← bit_and,← bit_and]
  by_cases h : m/2 < n/2
  · rw [bit_true (by omega : m < n),bit_true h,bit_false (by omega),add_zero]
  rw [bit_false h,zero_add]
  exact congrArg bit (propext (by omega))

theorem rep_lt (d : ℕ) {u v : ℕ → ℕ} (hu : ∀ i ∈ I, u i < 2^d)
    (hv : ∀ j ∈ J, v j < 2^d) :
    Rep I J d (fun i j ↦ bit (u i < v j)) := by
  induction d generalizing u v with
  | zero =>
    refine ⟨Unit,∅,fun _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ 0,by simp,by simp,by simp,?_⟩
    intro i hi j hj
    have := hu i hi
    have := hv j hj
    rw [sum_empty]
    exact bit_false (by simp at *; omega)
  | succ d ih =>
    have hu' (i : ℕ) (hi : i ∈ I) : u i / 2 < 2^d := by
      have hh := hu i hi
      rw [pow_succ] at hh
      omega
    have hv' (j : ℕ) (hj : j ∈ J) : v j / 2 < 2^d := by
      have hh := hv j hj
      rw [pow_succ] at hh
      omega
    rw [Nat.cast_succ,← one_mul (1:ℝ)]
    have he := rep_eq (b := 2^d) (u := fun i ↦ u i/2) (v := fun j ↦ v j/2)
      (by positivity) hu' hv'
    exact ((ih (u := fun i ↦ u i/2) (v := fun j ↦ v j/2) hu' hv').add
      (he.mul (Rep.atom I J (fun i ↦ bit_norm (u i%2=0)) (fun j ↦ bit_norm (v j%2=1))))).congr
        (fun _ _ _ _ ↦ (bit_step _ _).symm)

end Separation

end
end
end Axes
