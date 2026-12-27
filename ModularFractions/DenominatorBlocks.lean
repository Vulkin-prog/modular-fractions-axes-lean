module

public import ModularFractions.MaximalGrid
public import ModularFractions.CommonSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A loss-free moment bound at each denominator level -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

open Axes.Tree

def contribution (s : Shape) (a : ArrayRows) (n : ℕ) : Signal :=
  fun q x ↦ if n ∈ dyad s.N then s.Arow a q x 0 n else 0

def selection (s : Shape) (a : ArrayRows) (J : ℕ → ℤ → Finset ℕ) : Signal :=
  fun q x ↦ ∑ n ∈ J q x, contribution s a n q x

def levelMultiplier (Y : ℝ) (i : ℕ) (z : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ axis i, if n ∈ cell Y i j then z j else 0

theorem level_norm (hy : 0 ≤ Y) (i : ℕ) {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) (n : ℕ) :
    ‖levelMultiplier Y i z n‖ ≤ 1 := by
  unfold levelMultiplier
  by_cases h : ∃ j ∈ axis i, n ∈ cell Y i j
  · obtain ⟨j,hj,hn⟩ := h
    rw [sum_eq_single_of_mem j hj (fun l _ hl ↦ ite_eq_right (fun he ↦ hl (unique hy he hn))),
      ite_eq_left hn]
    exact hz j
  push Not at h
  rw [sum_eq_zero (fun j hj ↦ ite_eq_right (h j hj)),norm_zero]
  exact zero_le_one

theorem dyad_base (s : Shape) : dyad s.N ⊆ base (2*s.N) := by
  intro n hn
  have hh := s.Npos
  rw [mem_base (by positivity)]
  exact ⟨Nat.cast_pos.mpr (Shape.den_pos hn),Shape.den_upper hn⟩

theorem rescale_contribution (s : Shape) (a : ArrayRows) (w : ℕ → ℂ) (q : ℕ) (x : ℤ) :
    s.F (Shape.twist a w) q x 0 1 =
      ∑ n ∈ base (2*s.N), w n * contribution s a n q x := by
  rw [Shape.F_eq]
  simp only [one_dvd,filter_true,contribution,mul_ite,mul_zero,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (dyad_base s)]
  refine sum_congr rfl fun n _ ↦ ?_
  unfold Shape.Arow
  split
  · simp only [Shape.term,wave,Shape.twist,mul_sum,mul_assoc]
  · rw [mul_zero]

theorem block_combination (s : Shape) (a : ArrayRows) (i : ℕ) (z : ℕ → ℂ) (q : ℕ) (x : ℤ) :
    s.F (Shape.twist a (levelMultiplier (2*s.N) i z)) q x 0 1 =
      ∑ j ∈ axis i, z j * ∑ n ∈ cell (2*s.N) i j, contribution s a n q x := by
  rw [rescale_contribution]
  simp only [levelMultiplier,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub_cell _ _ _),mul_sum]

theorem denominator_level (hk : 0 < k) (ha : s.Rows a) (i : ℕ)
    (h : ∀ b : ArrayRows, s.Rows b → moment Q (2*k) (fun q x ↦ s.F b q x 0 1) ≤ B) :
    ∑ j ∈ axis i, moment Q (2*k)
      (fun q x ↦ ∑ n ∈ cell (2*s.N) i j, contribution s a n q x) ≤ B := by
  obtain ⟨z,hz,hh⟩ := signs hk Q (axis i) (fun j q x ↦
    ∑ n ∈ cell (2*s.N) i j, contribution s a n q x)
  have hn := s.Npos
  have ht := ha.twist_rows (f := levelMultiplier (2*s.N) i z)
    (fun n _ ↦ level_norm (by positivity) i hz n)
  refine hh.trans ?_
  simpa only [block_combination] using h _ ht

/-- The factor for all levels can be paid from an arbitrarily small
power of any scale dominating the length, with a factor two to spare. -/
theorem grid_allowance (hm : 0 < m) (he : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ {Y Y₀ : ℝ}, 1 ≤ Y → 2 ≤ Y₀ → Y ≤ 2*Y₀ → ∃ i : ℕ,
      Y ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 2*Y ∧ (2*((i:ℝ)+1))^m ≤ C * Y₀^ε := by
  obtain ⟨B,hB,h⟩ := Allowance.absorb (le_refl (2:ℝ)) (Nat.cast_pos.mpr hm) he
  have hb := zero_lt_one.trans_le hB
  refine ⟨4^m * B,by positivity,?_⟩
  intro Y Y₀ hy hy' hs
  obtain ⟨L,hL,hl⟩ := h Y₀ hy'
  obtain ⟨i,hi,hu,hd⟩ := depth hy hs hL
  refine ⟨i,hi,hu,?_⟩
  rw [Real.rpow_natCast] at hl
  refine (pow_le_pow_left₀ (by positivity) (show 2*((i:ℝ)+1) ≤ 4*L by linarith) m).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem denominator_max (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (a : ArrayRows) (Q : ℝ), 1/2 ≤ Q → s.Rows a →
      ∀ J : ℕ → ℤ → Finset ℕ, (∀ q ∈ dyad Q, ∀ x ∈ residues q, Segment (2*s.N) (J q x)) →
      moment Q (2*k) (selection s a J) ≤ B * s.scale Q 1^ε * s.budget Q 1 k := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hc⟩ := zero_frequency hk (lt_min he' zero_lt_one) (min_le_right _ _)
  obtain ⟨D,hD,hd⟩ := grid_allowance (by omega : 0 < 2*k) he'
  refine ⟨D*C,by positivity,?_⟩
  intro s a Q hq ha J hJ
  have hn := s.Npos
  have hh := s.Hpos
  have hq' : 0 < Q := by linarith
  have hy := s.scale_pos hq' zero_lt_one
  have hb := s.budget_pos hq' zero_lt_one k
  obtain ⟨i,hi,_,hu⟩ := hd (by linarith [s.None] : 1 ≤ 2*s.N) (s.scale_two hq' zero_lt_one)
    (by unfold Shape.scale; linarith)
  refine (grid_max (f := contribution s a) (by positivity) hi (by omega : 0 < 2*k)
    (by positivity : 0 ≤ C * s.scale Q 1 ^ min (ε/2) 1 * s.budget Q 1 k) hJ
    (fun l _ ↦ denominator_level hk ha l (fun b ↦ hc s b Q hq))).trans ?_
  have hw := Real.rpow_le_rpow_of_exponent_le (s.scale_one hq' zero_lt_one)
    (min_le_left (ε/2) 1)
  refine (mul_le_mul hu (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC.le)
    hb.le) (by positivity) (by positivity)).trans_eq ?_
  have hε : s.scale Q 1^(ε/2) * s.scale Q 1^(ε/2) = s.scale Q 1^ε := by
    rw [← Real.rpow_add hy,add_halves]
  rw [← hε]
  ring

end Maxima

end
end
end Axes
