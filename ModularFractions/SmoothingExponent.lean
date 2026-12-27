module

public import ModularFractions.BlockLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the integer padding and the order of the finite kernel -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε c x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

open Filter

def width (η X : ℝ) := ⌊X^η⌋₊

theorem width_one (hx : 1 ≤ X) (hη : 0 < η) : 1 ≤ (width η X:ℝ) :=
  Nat.one_le_cast.mpr (Nat.floor_pos.mpr (Real.one_le_rpow hx hη.le))

theorem width_large (hx : 1 ≤ X) (hη : 0 < η) : X^η ≤ 2*(width η X:ℝ) :=
  (Nat.lt_floor_add_one (X^η)).le.trans (by linarith [width_one hx hη] : (width η X:ℝ)+1 ≤ _)

theorem width_small (hx : 1 ≤ X) (η : ℝ) : (width η X:ℝ) ≤ X^η :=
  Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) _)

theorem high_power (hη : 0 < η) (hp : 4 ≤ η*(p+1:ℝ)) (hx : 1 ≤ X)
    (ht : 2*2^ (p+1) ≤ X) :
    2*X^3 ≤ (width η X:ℝ)^(p+1) := by
  have hx' := zero_lt_one.trans_le hx
  have he : X^4 ≤ (X^η)^(p+1) := by
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_natCast X 4]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; exact hp)
  have he' := he.trans (pow_le_pow_left₀ (by positivity) (width_large hx hη) _)
  rw [mul_pow] at he'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(p+1))
  refine le_trans ?_ he'
  convert mul_le_mul_of_nonneg_right ht (pow_nonneg hx'.le 3) using 1 <;> ring

theorem short_width (hx : 1 ≤ X) (h : 2*(p+1:ℝ) ≤ X^(σ-2*η)) :
    2*(p+1:ℝ)*(width η X:ℝ)^2 ≤ X^σ := by
  have hx' := zero_lt_one.trans_le hx
  refine (mul_le_mul h (pow_le_pow_left₀ (by positivity) (width_small hx η) 2)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
  push_cast
  ring_nf

theorem reserve_width (hx : 1 ≤ X) (he : ε + η*(8*k:ℝ) ≤ σ*((k-1:ℕ):ℝ)) :
    X^ε*(width η X:ℝ)^(8*k) ≤ (X^σ)^(k-1) := by
  have hx' := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (width_small hx η) (8*k)) (by positivity : 0 ≤ X^ε)).trans ?_
  rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx',← Real.rpow_mul_natCast hx'.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; exact he)

theorem choose_padding (hη : 0 < η) (hs : 2*η < σ)
    (he : ε + η*(8*k:ℝ) ≤ σ*((k-1:ℕ):ℝ)) :
    ∃ p, ∀ᶠ X : ℝ in atTop, Padding p (width η X) k X (X^σ) ε := by
  obtain ⟨p,hp⟩ := exists_nat_gt (4/η)
  have ht : 4 ≤ η*(p+1:ℝ) := by
    have := (div_lt_iff₀ hη).mp hp
    nlinarith
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((2:ℝ)*2^(p+1)),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (↑((p+1)^2:ℕ):ℝ)),
    (tendsto_rpow_atTop (sub_pos.mpr hs)).eventually (eventually_ge_atTop (2*(p+1:ℝ)))]
      with X hx hX hp' hs'
  exact ⟨(Nat.le_floor_iff (by positivity)).mpr hp',high_power hη ht hx hX,
    short_width hx hs',reserve_width hx he⟩

end Bilinear

end
end
end Axes
