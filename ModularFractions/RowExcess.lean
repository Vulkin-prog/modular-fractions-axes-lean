module

public import ModularFractions.Primitive
public import ModularFractions.Multiples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing one possible isolated numerator

The unit cost is charged once per divisor of n. The remaining
positive part has both a uniform length bound and the geometric
bound, with no case distinction at f = Z.
-/

namespace Axes
open Finset

@[expose] public section
noncomputable section

namespace Shape

def excess (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (f n : ℕ) :=
  max 0 (‖s.uncut a q x t f n‖ - 1)

variable {s : Shape} {a : ArrayRows} {q n f : ℕ}

theorem excess_nn (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (f n : ℕ) :
    0 ≤ s.excess a q x t f n := le_max_left _ _

theorem excess_length (h : s.Rows a) (hn : n ∈ dyad s.N)
    (hf : 0 < f) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.excess a q x t f n ≤ s.Z/f := by
  have hr := h n hn
  have hz : 0 ≤ s.Z/f := div_nonneg s.Zpos.le (Nat.cast_nonneg _)
  have he := (hr.diameter.stride hf).wave_le hz (hr.variation.stride f).at_point
    (box (s.H / f)) (f * s.freq q x t n)
  exact max_le hz (sub_le_iff_le_add'.mpr he)

theorem excess_geom (h : s.Rows a) (hn : n ∈ dyad s.N)
    (hf : 0 < f) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.excess a q x t f n * nearDist (f * s.freq q x t n) ≤ 1 := by
  have hr := (h n hn).stride hf
  have he := hr.variation.wave_gap hr.supported (f * s.freq q x t n)
  have hu : s.excess a q x t f n ≤ ‖s.uncut a q x t f n‖ :=
    max_le (norm_nonneg _) (sub_le_self _ zero_le_one)
  have hd : 0 ≤ nearDist (f * s.freq q x t n) := abs_nonneg _
  refine (mul_le_mul_of_nonneg_right hu hd).trans ?_
  unfold uncut
  linarith only [he]

theorem term_excess (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ)
    (hn : 0 < n) :
    ‖s.term a q x t n‖ ≤ tau n + ∑ f ∈ n.divisors, s.excess a q x t f n := by
  refine (s.term_le a q x t hn).trans ?_
  have he : tau n = ∑ _ ∈ n.divisors, (1:ℝ) := by simp [tau]
  rw [he,← sum_add_distrib]
  exact sum_le_sum fun f _ ↦ sub_le_iff_le_add'.mp (le_max_right _ _)

end Shape

namespace Point

variable {s : Shape} {a : ArrayRows} {q r f u n : ℕ} {Y A L t : ℝ} {x : ℤ}

private theorem strip_scale (h : Point s Y A q x t) (hn : n ∈ dyad s.N)
    (hf : 0 < f) (hu : 0 < u) (hd : f ∣ n) :
    |stripCoord q x (s.theta t) f u n| ≤ 2*Y := by
  rw [strip_abs h.positive hu (Shape.den_pos hn) hf hd]
  have hc : (1:ℝ) ≤ (f:ℝ)*u :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hf) (Nat.one_le_cast.mpr hu)
  refine (mul_le_of_le_one_right (by positivity) ((nearDist_half _).trans (by norm_num))).trans ?_
  exact (div_le_self (Nat.cast_nonneg _) hc).trans ((Shape.den_upper hn).trans
    (mul_le_mul_of_nonneg_left h.size (by norm_num)))

private theorem strip_weight (h : Point s Y A q x t) (ha : s.Rows a)
    (hn : n ∈ dyad s.N) (hf : 0 < f) (hu : 0 < u) (hd : f ∣ n) :
    s.excess a q x t f n * |stripCoord q x (s.theta t) f u n| ≤
      (2*s.N) / ((f:ℝ)*u) := by
  rw [strip_abs h.positive hu (Shape.den_pos hn) hf hd, mul_left_comm]
  exact (mul_le_of_le_one_right (by positivity) (Shape.excess_geom ha hn hf _ _ _)).trans
    (div_le_div_of_nonneg_right (Shape.den_upper hn) (by positivity))

/-- The nontrivial part for a fixed divisor. The factor u is r/gcd(r,f). -/
theorem sum_excess (h : Point s Y A q x t) (ha : s.Rows a)
    (hl : Allowance Y (2*A+2) L) (hr : 0 < r) (hf : 0 < f) :
    ∑ n ∈ s.denominators q r with f ∣ n, s.excess a q x t f n ≤
      2 * L * (s.Z/f + (2*s.N / ((f:ℝ) * reduced r f))*L) := by
  let S := (s.denominators q r).filter (fun n ↦ f ∣ n)
  have hs (i) (hi : i ∈ S) :
      i ∈ dyad s.N ∧ i.Coprime q ∧ f ∣ i ∧ reduced r f ∣ i/f := by
    obtain ⟨h0,hf'⟩ := mem_filter.mp hi
    obtain ⟨hn,hr',hq⟩ := Shape.mem_denominators.mp h0
    exact ⟨hn,hq,hf',reduced_dvd hr hr' hf'⟩
  have hu := reduced_pos hr f
  apply product_grid (S := S) (d := stripCoord q x (s.theta t) f (reduced r f))
    hl (by have := s.Zpos; positivity) (by have := s.Npos; positivity) _ _ _
    (productAt q x (s.theta t) f) (fun i ↦ i/f)
  · exact inj_div (fun _ hi ↦ (hs _ hi).2.2.1)
  · exact fun _ hi ↦ product_multiple (hs _ hi).2.2.1 _ _ _
  · intro i hi
    obtain ⟨hn,hq,hd,_⟩ := hs i hi
    exact ⟨product_nonzero hq h.residue _ _, h.product_size hn hf hd⟩
  · exact fun _ _ _ _ ↦ strip_inj h.positive hu
  · exact fun i hi ↦ h.strip_scale (hs i hi).1 hf hu (hs i hi).2.2.1
  · intro i hi
    obtain ⟨hn,_,hd,_⟩ := hs i hi
    exact ⟨s.excess_nn _ _ _ _ _ _,Shape.excess_length ha hn hf _ _ _,h.strip_weight ha hn hf hu hd⟩
  · intro i hi j hj
    obtain ⟨_,hqi,hfi,hui⟩ := hs i hi
    obtain ⟨_,hqj,hfj,huj⟩ := hs j hj
    exact strip_step h.positive hu hqi hqj hfi hfj hui huj _ _

end Point

end
end
end Axes
