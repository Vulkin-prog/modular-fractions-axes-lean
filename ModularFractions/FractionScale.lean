module

public import ModularFractions.FractionProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real frequency, the numerator and the switching parameter -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {Q : ℝ} {q : ℕ}

namespace Shape

def switchScale (s : Shape) (k : ℕ) (Q : ℝ) := s.H * s.N^(k-1)/Q

def DenRange (s : Shape) (p : Fin k → ℕ × ℤ) := ∀ i, (p i).1 ∈ dyad s.N

theorem DenRange.lower (h : s.DenRange p) (i : Fin k) : s.N < ((p i).1:ℝ) :=
  ((mem_dyad s.Npos.le).mp (h i)).1

theorem DenRange.large (h : s.DenRange p) (i : Fin k) : 1 < (p i).1 := by
  exact_mod_cast lt_of_le_of_lt s.None (h.lower i)

theorem DenRange.product (h : s.DenRange p) :
    s.N^k ≤ (denProduct p:ℝ) ∧ (denProduct p:ℝ) ≤ (2*s.N)^k := by
  rw [denProduct, Nat.cast_prod]
  constructor
  · simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (f := fun _ ↦ s.N) (g := fun i ↦ ((p i).1:ℝ))
        (fun _ _ ↦ s.Npos.le) (fun i _ ↦ (h.lower i).le)
  · simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (f := fun i ↦ ((p i).1:ℝ)) (g := fun _ ↦ 2*s.N)
        (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ den_upper (h i))

theorem DenRange.y_bound (h : s.DenRange p) (hh : ∀ i, |((p i).2:ℝ)| ≤ s.H) :
    |s.y p| ≤ k := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (i : Fin k) : |s.value (p i)| ≤ 1 := by
    have hn := s.Npos.trans (h.lower i)
    have hH := s.Hpos
    rw [value, abs_div, abs_of_pos (by positivity : 0 < s.H * ((p i).1:ℝ)), abs_mul,
      abs_of_pos s.Npos, div_le_one (by positivity), mul_comm s.H]
    exact mul_le_mul (h.lower i).le (hh i) (abs_nonneg _) hn.le
  simpa using sum_le_sum (s := univ) fun i _ ↦ hb i

theorem DenRange.identity (h : s.DenRange p) :
    (denProduct p : ℝ) * s.y p = s.N / s.H * (topSum p : ℝ) := by
  rw [y, mul_sum, topSum, delta, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hn := s.Npos.trans (h.lower i)
  have hh := s.Hpos
  rw [value, ← denProduct_factor p i]
  push_cast
  field_simp

theorem DenRange.top_ratio (h : s.DenRange p) (hk : 0 < k) (Q : ℝ) :
    (topSum p:ℝ)/Q = s.switchScale k Q * (denProduct p / s.N^k) * s.y p := by
  have hn := s.Npos
  have hh := s.Hpos
  rw [switchScale, div_eq_mul_inv (denProduct p:ℝ), mul_assoc, mul_right_comm (denProduct p:ℝ),
    h.identity, show s.N^k = s.N^(k-1)*s.N by rw [← pow_succ, Nat.sub_add_cancel hk]]
  by_cases hq : Q = 0
  · simp [hq]
  field_simp

theorem DenRange.abs_scale (h : s.DenRange p) (hk : 0 < k) (hq : 0 < Q) :
    s.switchScale k Q * |s.y p| ≤ |(topSum p:ℝ)| / Q ∧
    |(topSum p:ℝ)| / Q ≤ 2^k * s.switchScale k Q * |s.y p| := by
  have hn := s.Npos
  have hh := s.Hpos
  have hu : 0 < s.switchScale k Q := by unfold switchScale; positivity
  have hl := h.product
  rw [show |(topSum p:ℝ)| / Q = |(topSum p:ℝ) / Q| by rw [abs_div, abs_of_pos hq],
    h.top_ratio hk, abs_mul, abs_mul, abs_of_pos hu,
    abs_of_nonneg (by positivity : 0 ≤ (denProduct p:ℝ) / s.N^k)]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hu.le ((one_le_div (by positivity)).mpr hl.1)) (abs_nonneg _)
  · rw [mul_comm _ (s.switchScale k Q)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hu.le) (abs_nonneg _)
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact hl.2

end Shape

end
end
end Axes
