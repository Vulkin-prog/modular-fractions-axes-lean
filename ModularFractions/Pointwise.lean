module

public import ModularFractions.RowExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform row estimate (pt) in Lemma 5.1 -/

namespace Axes
open Finset

@[expose] public section
noncomputable section

namespace Shape

def mass (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :=
  ∑ n ∈ s.denominators q r, ‖s.term a q x t n‖

theorem mass_eq (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :
    s.mass a q x t r = ∑ n ∈ dyad s.N with r ∣ n, ‖s.Arow a q x t n‖ := by
  simp only [mass,Arow,denominators,apply_ite norm,norm_zero,← sum_filter,filter_filter]

theorem F_le_mass (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :
    ‖s.F a q x t r‖ ≤ s.mass a q x t r := norm_sum_le _ _

end Shape

namespace Point

variable {s : Shape} {a : ArrayRows} {q r n : ℕ} {Y A L t : ℝ} {x : ℤ}

theorem upper (h : Point s Y A q x t) (hn : n ∈ dyad s.N) : (n : ℝ) ≤ 2*Y :=
  (Shape.den_upper hn).trans (mul_le_mul_of_nonneg_left h.size (by norm_num))

theorem isolated (h : Point s Y A q x t) (hl : Allowance Y (2*A+2) L) (hr : 0 < r) :
    ∑ n ∈ s.denominators q r, tau n ≤ 2*L*(s.N / r) := by
  have hc : ((s.denominators q r).card : ℝ) ≤ 2*s.N / r := by
    refine count_multiples hr (by have := s.Npos; positivity) ?_
    intro i hi
    obtain ⟨hn,hd,_⟩ := Shape.mem_denominators.mp hi
    exact ⟨Shape.den_pos hn,hd,Shape.den_upper hn⟩
  refine (sum_le_sum (g := fun _ ↦ L) fun i hi ↦
    hl.small (h.upper (Shape.mem_denominators.mp hi).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc hl.pos.le).trans_eq (by ring)

theorem remaining (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) (hr : 0 < r) (hr' : (r:ℝ) ≤ 2*Y) :
    ∑ n ∈ s.denominators q r, ∑ f ∈ n.divisors, s.excess a q x t f n ≤
      2 * L^2 * s.Z + 4 * L^4 * (s.N / r) := by
  have hy := s.Npos.le.trans h.size
  have hp := s.Npos
  have hz := s.Zpos
  have hl0 := hl.pos
  rw [sum_over_divisors hy (g := fun i f ↦ s.excess a q x t f i)
    (fun _ hi ↦ ⟨Shape.den_pos (Shape.mem_denominators.mp hi).1,
      h.upper (Shape.mem_denominators.mp hi).1⟩)]
  refine (sum_le_sum fun f hf ↦ h.sum_excess ha hl hr ((mem_smallRange hy).mp hf).1).trans ?_
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, div_eq_mul_inv]
  have h1 := mul_le_mul_of_nonneg_left hl.harm hz.le
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (reduced_harmonic hl hr hr') (show 0 ≤ 2*s.N by positivity)) hl0.le
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2*L)).trans_eq ?_
  ring

/-- Uniform in the integer representing a nonzero residue and in every positive r. -/
theorem pointwise (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) (hr : 0 < r) :
    s.mass a q x t r ≤ 6 * L^4 * (s.Z + s.N/r) := by
  have hp := s.Npos
  have hz := s.Zpos
  have hl0 := hl.pos
  obtain hem | ⟨i,hi⟩ := (s.denominators q r).eq_empty_or_nonempty
  · rw [Shape.mass,hem,sum_empty]
    positivity
  obtain ⟨hn,hd,_⟩ := Shape.mem_denominators.mp hi
  have hr' := (Nat.cast_le.mpr (Nat.le_of_dvd (Shape.den_pos hn) hd)).trans (h.upper hn)
  refine (sum_le_sum fun n hn' ↦ s.term_excess a q x t
    (Shape.den_pos (Shape.mem_denominators.mp hn').1)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (h.isolated hl hr) (h.remaining ha hl hr hr')).trans ?_
  have h1 : L ≤ L^4 := (pow_one _).symm.le.trans (pow_le_pow_right₀ hl.one (by decide))
  have h2 : L^2 ≤ L^4 := pow_le_pow_right₀ hl.one (by decide)
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ s.N/r by positivity),
    mul_le_mul_of_nonneg_right h2 hz.le,show 0 ≤ L^4*s.Z by positivity]

end Point

/-- The order of quantifiers and the literal sum in equation (pt). -/
theorem point_estimate {A ε : ℝ} (hA : 1 ≤ A) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
      (t : ℝ), Point s Y A q x t → s.Rows a → ∀ r : ℕ, 0 < r →
        ∑ n ∈ dyad s.N with r ∣ n, ‖s.Arow a q x t n‖ ≤
          C * Y^ε * (s.Z + s.N/r) := by
  obtain ⟨B,hb,h⟩ := Allowance.absorb (show 2 ≤ 2*A+2 by linarith)
    (show (0:ℝ) < (↑(4:ℕ) : ℝ) by norm_num) he
  refine ⟨6*B,by linarith,?_⟩
  intro s Y a q x t hp ha r hr
  obtain ⟨L,hl,hb'⟩ := h Y hp.scale
  rw [Real.rpow_natCast] at hb'
  rw [← s.mass_eq,mul_assoc 6]
  exact (hp.pointwise ha hl hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb' (by norm_num)) (by have := s.Npos; have := s.Zpos; positivity))

end
end
end Axes
