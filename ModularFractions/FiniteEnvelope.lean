module

public import ModularFractions.LatticeSqueeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Centering the two finite polynomials at an arbitrary endpoint -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

structure Accurate (p l w : ℕ) (X : ℝ) : Prop extends Ready p l w where
  size : 1 ≤ X
  short : (band p l:ℝ) ≤ X
  accuracy : 2*X^3 ≤ (w:ℝ)^(p+1)

def centered (p l : ℕ) (s : ℤ) (x y : ℝ) :=
  ∑ j ∈ padded (band p l) s y, (grain p l x j - (band p l:ℝ)⁻¹)

theorem centered_eq (p l : ℕ) (s : ℤ) (x y : ℝ) :
    centered p l s x y = approxCount p l s x y -
      ((padded (band p l) s y).card:ℝ)/band p l := by
  rw [centered,approxCount,sum_sub_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem Accurate.tiny (h : Accurate p l w X) (hA : A ≤ 2*X^2) :
    A * error p w ≤ 1/(band p l:ℝ) := by
  have hw := h.padding
  have hb := h.band_positive
  rw [error,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul hA h.short (by positivity) (by positivity)).trans
    ((le_of_eq (by ring : 2*X^2 * X = 2*X^3)).trans h.accuracy)

theorem lower_card (b w : ℕ) (hy : 0 ≤ y) :
    ((padded b (-(w:ℤ)) y).card:ℝ) ≤ b*y := by
  rw [padded,Int.card_Ioc,← Int.cast_natCast]
  rcases le_total (0:ℤ) (⌊(b:ℝ)*y⌋ + -(w:ℤ) - - -(w:ℤ)) with h|h
  · rw [Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le ((b:ℝ)*y),Nat.cast_nonneg (α := ℝ) w]
  rw [Int.toNat_of_nonpos h]
  push_cast
  positivity

theorem Accurate.envelope (h : Accurate p l w X) (x : ℝ) (hy : 0 ≤ y) (hy' : y ≤ X) :
    centered p l (-(w:ℤ)) x y - 4*w/(band p l:ℝ) ≤ count x y - y ∧
    count x y - y ≤ centered p l w x y + 4*w/(band p l:ℝ) := by
  have hb := h.band_positive
  have hw : (1:ℝ) ≤ w := Nat.one_le_cast.mpr h.padding
  have hx := zero_lt_one.trans_le h.size
  have hl := h.toReady.count_lower x y
  have hu := h.toReady.count_upper x y
  have hn := h.tiny ((lower_card (band p l) w hy).trans
    ((mul_le_mul h.short hy' hy hx.le).trans (by nlinarith : X*X ≤ 2*X^2)))
  have ht := h.tiny (mul_le_mul (show count x y ≤ 2*X by
    linarith [(abs_le.mp (count_error x hy)).2,h.size]) h.short (by positivity)
    (by positivity) |>.trans_eq (by ring : 2*X * X = 2*X^2))
  have hs (s : ℤ) (hh : |s| ≤ (w:ℤ)) :
      |((padded (band p l) s y).card:ℝ)/band p l - y| ≤ (2*w+1)/(band p l:ℝ) := by
    have hc := size_padding (band p l) hy hh
    rw [show ((padded (band p l) s y).card:ℝ)/band p l - y =
      (((padded (band p l) s y).card:ℝ)-band p l*y)/band p l by field_simp,
      abs_div,abs_of_pos (by positivity : 0 < (band p l:ℝ))]
    exact div_le_div_of_nonneg_right hc (by positivity)
  have he : (2*(w:ℝ)+1)/(band p l:ℝ) + 1/(band p l:ℝ) ≤ 4*w/(band p l:ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [centered_eq,centered_eq]
  constructor
  · linarith only [hl,hn,he,(abs_le.mp (hs (-w) (by simp))).1]
  linarith only [hu,ht,he,(abs_le.mp (hs w (by simp))).2]

end Bilinear

end
end
end Axes
