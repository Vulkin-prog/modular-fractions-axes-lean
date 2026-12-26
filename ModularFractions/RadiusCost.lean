module

public import ModularFractions.ListCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the singular cost on the full product of rows -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {Q Y L T c : ℝ}
  {I : Fin k → ℕ → Finset ℤ}

theorem scale_switch_pos (s : Shape) (k : ℕ) (hq : 0 < Q) : 0 < s.switchScale k Q := by
  have := s.Npos
  have := s.Hpos
  unfold switchScale
  positivity

theorem DenRange.radius_cost (h : s.DenRange p) (hk : 0 < k) (hq : 0 < Q) :
    s.switchScale k Q * |s.y p| * divisorLoss Q (topSum p) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (h.abs_scale hk hq).1
    (divisorLoss_nonneg hq _)).trans ?_
  by_cases hm : topSum p = 0
  · simp [hm]
  have hm' : (topSum p:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [divisorLoss,ite_eq_right hm]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)

theorem Windows.count_scaled_strip (hi : s.Windows I) (h : Allowance Y 4 L) (hs : s.N ≤ Y)
    (hk : 0 < k) {U : ℝ} (hu : U ≤ Y) (i : ℕ) (he : i ∈ Icc 1 ⌊U⌋₊) :
    (({p ∈ s.lists I | U * |s.y p| ≤ (i:ℝ)}).card:ℝ) ≤
      coeff k L * s.listMass k / U * i + coeff k L * s.N^k := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp he
  have hv : 0 < i := hl
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hl
  have hm : 0 < U := Nat.pos_of_floor_pos (by omega)
  have he' := (Nat.cast_le.mpr hh).trans (Nat.floor_le hm.le)
  have hr := hi.near h hs hk ((one_le_div (by positivity)).mpr he')
    ((div_le_self hm.le hi').trans hu)
  rw [nearLists,one_div, inv_div, div_div_eq_mul_div, mul_div_right_comm] at hr
  convert hr using 3
  ext p
  simp only [mem_filter, le_div_iff₀ hm, mul_comm U]

theorem Windows.loss_sum (hi : s.Windows I) (h : Allowance Y 4 L) (hs : s.N ≤ Y)
    (hk : 0 < k) (hq : 0 < Q) (hu : s.switchScale k Q ≤ Y) :
    ∑ p ∈ s.lists I, divisorLoss Q (topSum p) ≤
      4 * L * coeff k L * (s.listMass k / s.switchScale k Q + s.N^k) := by
  have hU := s.scale_switch_pos k hq
  have := h.pos
  have := s.listMass_pos k
  have := s.Npos
  have hc : 0 ≤ coeff k L := by unfold coeff; positivity
  refine (strip_count h hU hu (by positivity) (by positivity)
    (hi.total h) (hi.count_scaled_strip h hs hk hu)
    (fun p _ ↦ divisorLoss_nonneg hq (topSum p)) ?_ ?_ ?_).trans_eq ?_
  · intro p _
    unfold divisorLoss
    split
    · exact le_rfl
    · exact min_le_left _ _
  · intro p _
    exact mul_nonneg hU.le (abs_nonneg _)
  · intro p hp
    have hh : s.DenRange p := fun i ↦ (mem_lists.mp hp i).1
    exact hh.radius_cost hk hq
  · ring

end Shape

end
end
end Axes
