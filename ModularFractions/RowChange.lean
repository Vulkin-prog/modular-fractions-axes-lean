module

public import ModularFractions.Shorten
public import ModularFractions.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact Möbius expansion for one shortened denominator -/

namespace Axes
open Finset PrimeVariance

@[expose] public section
noncomputable section

namespace Short

variable {s : Shape} {r f m q : ℕ} {a : ArrayRows}

private theorem active {b : ℤ → ℂ} (h : Row s.H s.Z b) {i : ℤ}
    (hi : b (f*i) ≠ 0) : (f:ℝ) ≤ s.H := by
  obtain ⟨h0,he⟩ := h.support _ hi
  have hn := right_ne_zero_of_mul h0
  have hu : 1 ≤ |(i:ℝ)| := by
    have hh : (1:ℤ) ≤ |i| := Int.add_one_le_of_lt (abs_pos.mpr hn)
    exact_mod_cast hh
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) f)] at he
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hu).trans he

private theorem scale_piece (h : Short s r) (ha : s.Rows a) (hq : 0 < q)
    (hrq : r.Coprime q) (hmq : m.Coprime q) (hm : r*m ∈ dyad s.N)
    (hf : 0 < f) (x : ℤ) (t : ℝ) (i : ℤ) :
    (if ((f:ℤ)*i).natAbs.Coprime m then
        a (r*m) (f*i) * phase ((↑((f:ℤ)*i):ℝ) * s.freq q x t (r*m)) else 0) =
      if i.natAbs.Coprime m then
        restrictRows r f a m i * phase (i * (h.shape f).freq q (changeX q r f x) t m) else 0 := by
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.coprime_mul_iff_left]
  by_cases hb : a (r*m) (f*i) = 0
  · simp [hb,restrictRows,stride,ite_apply]
  have he := changeX_frequency hq hrq hmq x f (s.theta t)
  rw [← h.theta_eq hf (active (ha _ hm) hb) t] at he
  have hg : phase ((↑((f:ℤ)*i):ℝ) * s.freq q x t (r*m)) =
      phase (i * (h.shape f).freq q (changeX q r f x) t m) := by
    rw [Int.cast_mul,Int.cast_natCast,mul_comm (f:ℝ),mul_assoc]
    exact phase_period he i
  rw [hg]
  simp only [restrictRows, ite_apply, stride, Pi.zero_apply]
  split_ifs <;> first | rfl | exact (zero_mul _).symm | tauto

theorem row_piece (h : Short s r) (ha : s.Rows a) (hq : 0 < q)
    (hrq : r.Coprime q) (hmq : m.Coprime q) (hm : r*m ∈ dyad s.N)
    (hf : 0 < f) (x : ℤ) (t : ℝ) :
    ∑ i ∈ s.primitive m with (f:ℤ) ∣ i, a (r*m) i * phase (i * s.freq q x t (r*m)) =
      (h.shape f).term (restrictRows r f a) q (changeX q r f x) t m := by
  let g (i : ℤ) := if i.natAbs.Coprime m then a (r*m) i * phase (i * s.freq q x t (r*m)) else 0
  have he : ∑ i ∈ s.primitive m with (f:ℤ) ∣ i, a (r*m) i * phase (i * s.freq q x t (r*m)) =
      ∑ i ∈ box s.H with (f:ℤ) ∣ i, g i := by
    unfold g
    rw [← sum_filter,Shape.primitive,filter_filter,filter_filter]
    simp only [and_comm]
  rw [he,sum_box_multiples hf,Shape.term,wave,Shape.primitive,sum_filter]
  have hs : box (s.H / f) ⊆ box (h.shape f).H := by
    intro i hi
    exact mem_box.mpr ((mem_box.mp hi).trans (le_max_right _ _))
  refine Eq.trans (sum_subset hs ?_) (sum_congr rfl fun i _ ↦ h.scale_piece ha hq hrq hmq hm hf x t i)
  intro i _ hi
  have hz : a (r*m) (f*i) = 0 := by
    by_contra hb
    exact hi ((mem_box_scaling hf s.H i).mpr ((ha _ hm).supported _ hb))
  simp [g,hz]

theorem row_change (h : Short s r) (ha : s.Rows a) (hq : 0 < q)
    (hrq : r.Coprime q) (hmq : m.Coprime q) (hm : r*m ∈ dyad s.N)
    (x : ℤ) (t : ℝ) :
    s.term a q x t (r*m) = ∑ f ∈ r.divisors, mob f *
      (h.shape f).term (restrictRows r f a) q (changeX q r f x) t m := by
  have he : s.primitive (r*m) = (s.primitive m).filter (fun i ↦ i.natAbs.Coprime r) := by
    simp only [Shape.primitive,filter_filter,Nat.coprime_mul_iff_right,and_comm]
  rw [Shape.term,wave,he,mob_filter h.positive]
  exact sum_congr rfl fun _ hf ↦ congrArg (_ * ·)
    (h.row_piece ha hq hrq hmq hm (Nat.pos_of_mem_divisors hf) x t)

end Short

end
end
end Axes
