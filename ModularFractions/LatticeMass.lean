module

public import ModularFractions.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization of the finite trigonometric kernel and its constant coefficient -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

def mass (p l : ℕ) := ∑ m ∈ range (band p l), pulse p l (0-m/(band p l:ℝ))

theorem mass_lower (p : ℕ) (hl : 0 < l) : (l:ℝ)^(2*(p+1)) ≤ mass p l := by
  have hh : pulse p l 0 = (l:ℝ)^(2*(p+1)) := by
    simp [pulse,comb]
  rw [← hh]
  have hz : (0:ℕ) ∈ range (band p l) := mem_range.mpr (band_pos p hl)
  have he (m : ℕ) (_ : m ∈ range (band p l)) : 0 ≤ pulse p l (0-m/(band p l:ℝ)) :=
    pow_nonneg (norm_nonneg _) _
  simpa only [mass,Nat.cast_zero,zero_div,sub_zero] using single_le_sum he hz

theorem mass_pos (p : ℕ) (hl : 0 < l) : 0 < mass p l :=
  lt_of_lt_of_le (by positivity) (mass_lower p hl)

theorem lattice_frequency (hb : 0 < b) (hh : |h| < (b:ℤ)) (x : ℝ) :
    (∑ m ∈ range b, phase (h*(x-m/(b:ℝ)))) =
      (b:ℂ) * (if h = 0 then 1 else 0) := by
  have he (m : ℕ) : phase (h*(x-m/(b:ℝ))) =
      phase (h*x)*phase (m*((↑(-h):ℝ)/b)) := by
    rw [← phase_add,Int.cast_neg]
    congr 1
    ring
  simp only [he,← mul_sum]
  rw [phase_sum (N := b) (x := (↑(-h):ℝ)/b) ⟨-h,mul_div_cancel₀ _ (by positivity)⟩]
  by_cases h₀ : h = 0
  · simp [h₀]
  have hg : ¬phase ((↑(-h):ℝ)/b) = 1 := by
    rw [phase_dvd hb]
    intro hd
    have hu := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [abs_lt] at hh; omega)
    omega
  rw [ite_eq_right hg,ite_eq_right h₀,mul_zero,mul_zero]

def zeroCount (p l : ℕ) : ℂ := ∑ ξ ∈ paths p l, ∑ j ∈ range l, ∑ i ∈ range l,
  if tone ξ - j + i = 0 then 1 else 0

theorem sum_lattice (p : ℕ) (hl : 0 < l) (x : ℝ) :
    (↑(∑ m ∈ range (band p l), pulse p l (x-m/(band p l:ℝ))):ℂ) =
      (band p l:ℂ) * zeroCount p l := by
  simp only [Complex.ofReal_sum,pulse_expansion,zeroCount,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ξ hξ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun i hi ↦ lattice_frequency (band_pos p hl) (tone_span hl hξ hi hj) x

theorem sum_mass (p : ℕ) (hl : 0 < l) (x : ℝ) :
    (∑ m ∈ range (band p l), pulse p l (x-m/(band p l:ℝ))) = mass p l :=
  Complex.ofReal_injective ((sum_lattice p hl x).trans (sum_lattice p hl 0).symm)

theorem constant_term (p : ℕ) (hl : 0 < l) :
    (mass p l:ℂ) / (band p l:ℂ) = zeroCount p l := by
  have hb := band_pos p hl
  rw [div_eq_iff (by positivity),mul_comm]
  exact sum_lattice p hl 0

def kernel (p l : ℕ) (x : ℝ) := pulse p l x / mass p l

theorem kernel_nonneg (p l : ℕ) (x : ℝ) : 0 ≤ kernel p l x := by
  unfold kernel pulse mass
  simp only [pulse]
  positivity

theorem kernel_full (p : ℕ) (hl : 0 < l) (x : ℝ) :
    ∑ j ∈ range (band p l), kernel p l (x-j/(band p l:ℝ)) = 1 := by
  simp only [kernel,← sum_div,sum_mass p hl,div_self (mass_pos p hl).ne']

end Bilinear

end
end
end Axes
