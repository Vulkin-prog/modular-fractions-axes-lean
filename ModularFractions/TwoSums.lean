module

public import ModularFractions.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two weighted sums in Lemma 5.1 -/

namespace Axes
open Finset Real

@[expose] public section
noncomputable section

namespace Point

variable {s : Shape} {a : ArrayRows} {q r : ℕ} {Y A L t α : ℝ} {x : ℤ}

theorem mass_total (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) :
    ∑ r ∈ smallRange s.N, s.mass a q x t r ≤ 12 * L^5 * s.N := by
  have he (r : ℕ) : s.mass a q x t r =
      ∑ n ∈ s.denominators q 1 with r ∣ n, ‖s.term a q x t n‖ := by
    simp [Shape.mass,Shape.denominators,filter_filter,and_comm]
  have hg (n) (hn : n ∈ s.denominators q 1) : 0 < n ∧ (n:ℝ) ≤ 2*s.N :=
    ⟨Shape.den_pos (Shape.mem_denominators.mp hn).1,
      Shape.den_upper (Shape.mem_denominators.mp hn).1⟩
  simp_rw [he]
  rw [← sum_over_divisors s.Npos.le hg (fun i _ ↦ ‖s.term a q x t i‖)]
  have he' : s.mass a q x t 1 ≤ 12 * L^4 * s.N := by
    refine (h.pointwise ha hl (by decide : 0 < 1)).trans ?_
    rw [Nat.cast_one, div_one]
    linarith only [mul_le_mul_of_nonneg_left s.length (show 0 ≤ L^4 by positivity)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he' hl.pos.le).trans_eq (by ring))
  rw [Shape.mass,mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hl.small (h.upper (Shape.mem_denominators.mp hn).1))
    (norm_nonneg _)

theorem weighted_total (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) (hα : 0 ≤ α) :
    ∑ r ∈ smallRange s.N, tau r ^ α * ‖s.F a q x t r‖ ≤ 12 * L^α * L^5 * s.N := by
  have h0 := hl.pos
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.mass_total ha hl)
    (show 0 ≤ L^α by positivity)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := ((mem_smallRange s.Npos.le).mp hi).2
  have hu := hl.small (hi'.trans (mul_le_mul_of_nonneg_left h.size (by norm_num)))
  exact mul_le_mul (rpow_le_rpow (tau_nonneg i) hu hα) (s.F_le_mass a q x t i)
    (norm_nonneg _) (by positivity)

theorem long_divisor (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) (hr : s.N/s.Z < (r:ℝ)) :
    ‖s.F a q x t r‖ ≤ 12 * L^4 * s.Z := by
  have hr0 := (div_pos s.Npos s.Zpos).trans hr
  have ht := (div_lt_iff₀ s.Zpos).mp hr
  have he : s.N/r ≤ s.Z := (div_le_iff₀ hr0).mpr (ht.le.trans_eq (mul_comm _ _))
  refine (s.F_le_mass _ _ _ _ _).trans ((h.pointwise ha hl (Nat.cast_pos.mp hr0)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ L^4 by positivity)]

theorem weighted_square (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) (hα : 0 ≤ α) :
    ∑ r ∈ smallRange s.N with s.N/s.Z < (↑(r:ℕ):ℝ), tau r ^ α * ‖s.F a q x t r‖^2 ≤
      144 * L^α * L^9 * (s.Z*s.N) := by
  have hs : 0 ≤ 12 * L^4 * s.Z := by have := s.Zpos; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.weighted_total ha hl hα) hs).trans_eq (by ring))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r : ℕ ↦ s.N/s.Z < (r:ℝ)) (smallRange s.N))
    (fun i _ _ ↦ mul_nonneg hs (mul_nonneg (rpow_nonneg (tau_nonneg _) _) (norm_nonneg _))))
  refine sum_le_sum fun i hi ↦ ?_
  have he := h.long_divisor ha hl (mem_filter.mp hi).2
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he
    (mul_nonneg (rpow_nonneg (tau_nonneg _) _) (norm_nonneg _)))

end Point

/-- Both estimates (bigtwo) with one constant. -/
theorem weighted_estimates {A α ε : ℝ} (hA : 1 ≤ A) (hα : 0 ≤ α) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
      (t : ℝ), Point s Y A q x t → s.Rows a →
        (∑ r ∈ smallRange s.N, tau r ^ α * ‖s.F a q x t r‖ ≤ C * Y^ε * s.N) ∧
        ∑ r ∈ smallRange s.N with s.N/s.Z < (↑(r:ℕ):ℝ), tau r ^ α * ‖s.F a q x t r‖^2 ≤
          C * Y^ε * (s.Z*s.N) := by
  obtain ⟨B,hb,h⟩ := Allowance.absorb (show 2 ≤ 2*A+2 by linarith)
    (show 0 < α + (↑(9:ℕ) : ℝ) by positivity) he
  refine ⟨144*B,by linarith,?_⟩
  intro s Y a q x t hp ha
  obtain ⟨L,hl,hb'⟩ := h Y hp.scale
  rw [rpow_add hl.pos,Real.rpow_natCast] at hb'
  have hu : 144 * L^α * L^9 ≤ 144 * B * Y^ε := by
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb' (by norm_num)
  constructor
  · refine (hp.weighted_total ha hl hα).trans (mul_le_mul_of_nonneg_right
      (le_trans ?_ hu) s.Npos.le)
    have h0 := hl.pos
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (pow_le_pow_right₀ hl.one (by decide)) (by positivity) (by positivity)
  · exact (hp.weighted_square ha hl hα).trans (mul_le_mul_of_nonneg_right hu
      (mul_nonneg s.Zpos.le s.Npos.le))

end
end
end Axes
