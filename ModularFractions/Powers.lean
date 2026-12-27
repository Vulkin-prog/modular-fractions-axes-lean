module

public import ModularFractions.PairCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Powers of a finite geometric sum and integer frequencies -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

abbrev Path (p : ℕ) := Fin p → ℕ × ℕ

def paths (p l : ℕ) := Fintype.piFinset (fun _ : Fin p ↦ range l ×ˢ range l)

def tone (ξ : Path p) : ℤ := ∑ i, (((ξ i).1:ℤ)-(ξ i).2)

def comb (l : ℕ) (x : ℝ) := ∑ i ∈ range l, phase (i*x)

def band (p l : ℕ) := (p+1)*l

def pulse (p l : ℕ) (x : ℝ) := ‖comb l x‖^(2*(p+1))

theorem paths_card (p l : ℕ) : (paths p l).card = l^(2*p) := by
  simp [paths,Fintype.card_piFinset,pow_mul,sq]

theorem tone_bound {ξ : Path p} (hξ : ξ ∈ paths p l) :
    |tone ξ| ≤ (p:ℤ)*((l:ℤ)-1) := by
  unfold tone
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ ↦ (l:ℤ)-1) ?_).trans_eq ?_
  · intro j _
    have hh := Fintype.mem_piFinset.mp hξ j
    simp only [mem_product,mem_range] at hh
    rw [abs_le]
    omega
  simp
  ring

theorem band_pos (p : ℕ) (hl : 0 < l) : 0 < band p l := by unfold band; positivity

theorem tone_span (_hl : 0 < l) {ξ : Path p} (hξ : ξ ∈ paths p l)
    (hi : i ∈ range l) (hj : j ∈ range l) :
    |tone ξ - j + i| < (band p l:ℤ) := by
  have hh := abs_le.mp (tone_bound hξ)
  rw [band,Nat.cast_mul,Nat.cast_add,Nat.cast_one,abs_lt]
  rw [mem_range] at hi hj
  constructor <;> nlinarith

theorem comb_sq (l : ℕ) (x : ℝ) :
    (↑(‖comb l x‖^2):ℂ) =
      ∑ y ∈ range l ×ˢ range l, phase (((y.1:ℤ) - y.2 : ℤ)*x) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',comb,sum_product]
  simp only [map_sum,sum_mul,mul_sum,Int.cast_sub,Int.cast_natCast,sub_mul,phase_sub]
  rw [sum_comm]

theorem power_expansion (p l : ℕ) (x : ℝ) :
    (↑(‖comb l x‖^(2*p)):ℂ) = ∑ ξ ∈ paths p l, phase (tone ξ*x) := by
  rw [pow_mul,Complex.ofReal_pow,comb_sq,
    ← Fin.prod_const (n := p),prod_univ_sum]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [tone,Int.cast_sum,sum_mul,phase_finset]

theorem pulse_expansion (p l : ℕ) (x : ℝ) :
    (pulse p l x:ℂ) = ∑ ξ ∈ paths p l, ∑ j ∈ range l, ∑ i ∈ range l,
      phase (((tone ξ - j + i:ℤ):ℝ)*x) := by
  rw [pulse,Nat.mul_add,Nat.mul_one,pow_add,Complex.ofReal_mul,power_expansion,comb_sq,
    sum_product,sum_mul]
  refine sum_congr rfl fun ξ _ ↦ ?_
  rw [sum_comm (s := range l) (t := range l)]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [← phase_add]
  congr 1
  push_cast
  ring

end Bilinear

end
end
end Axes
