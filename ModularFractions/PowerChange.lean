module

public import ModularFractions.RowChange
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-! # Exact change in F and the power sum over residues -/

namespace Axes
open Finset

@[expose] public section
noncomputable section

def Shape.residueSum (s : Shape) (a : ArrayRows) (r j q : ℕ) (t : ℝ) :=
  ∑ x ∈ residues q, ‖s.F a q x t r‖^j

theorem Shape.residueSum_nonneg (s : Shape) (a : ArrayRows) (r j q : ℕ) (t : ℝ) :
    0 ≤ s.residueSum a r j q t := sum_nonneg fun _ _ ↦ by positivity

namespace Short

variable {s : Shape} {r q : ℕ} {a : ArrayRows}

theorem reindex (h : Short s r) (hr : r.Coprime q) (g : ℕ → ℂ) :
    ∑ n ∈ s.denominators q r, g n =
      ∑ m ∈ (h.shape 1).denominators q 1, g (r*m) := by
  symm
  apply sum_bij (fun i _ ↦ r*i)
  · intro i hi
    obtain ⟨hn,_,hq⟩ := Shape.mem_denominators.mp hi
    exact Shape.mem_denominators.mpr ⟨(h.mem 1).mp hn,Nat.dvd_mul_right _ _,
      Nat.coprime_mul_iff_left.mpr ⟨hr,hq⟩⟩
  · exact fun _ _ _ _ he ↦ mul_left_cancel₀ h.positive.ne' he
  · intro i hi
    obtain ⟨hn,⟨j,rfl⟩,hq⟩ := Shape.mem_denominators.mp hi
    exact ⟨j,Shape.mem_denominators.mpr ⟨(h.mem 1).mpr hn,one_dvd _,
      (Nat.coprime_mul_iff_left.mp hq).2⟩,rfl⟩
  · exact fun _ _ ↦ rfl

theorem F_change (h : Short s r) (ha : s.Rows a) (hq : 0 < q)
    (hr : r.Coprime q) (x : ℤ) (t : ℝ) :
    s.F a q x t r = ∑ f ∈ r.divisors, mob f *
      (h.shape f).F (restrictRows r f a) q (changeX q r f x) t 1 := by
  have hd (f : ℕ) : (h.shape f).denominators q 1 = (h.shape 1).denominators q 1 := rfl
  simp only [Shape.F,mul_sum,hd]
  rw [h.reindex hr, sum_comm (s := r.divisors)]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hn,_,hmq⟩ := Shape.mem_denominators.mp hi
  exact h.row_change ha hq hr hmq ((h.mem 1).mp hn) x t

theorem F_zero (s : Shape) (a : ArrayRows) (hr : ¬r.Coprime q) (x : ℤ) (t : ℝ) :
    s.F a q x t r = 0 := by
  have he : s.denominators q r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨_,hg,hc⟩ := Shape.mem_denominators.mp hn
    exact hr (hc.of_dvd_left hg)
  rw [Shape.F,he,sum_empty]

theorem F_power (h : Short s r) (ha : s.Rows a) (hq : 0 < q)
    (hr : r.Coprime q) (x : ℤ) (t : ℝ) (j : ℕ) :
    ‖s.F a q x t r‖^(j+1) ≤ tau r ^ j * ∑ f ∈ r.divisors,
      ‖(h.shape f).F (restrictRows r f a) q (changeX q r f x) t 1‖^(j+1) := by
  rw [h.F_change ha hq hr]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    (pow_sum_le_card_mul_sum_pow (fun _ _ ↦ norm_nonneg _) j)
  refine (norm_sum_le _ _).trans (sum_le_sum fun f _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mob_bound f)

theorem residue_power (h : Short s r) (ha : s.Rows a) (hq : 0 < q) (t : ℝ) (j : ℕ) :
    s.residueSum a r (j+1) q t ≤ tau r ^ j * ∑ f ∈ r.divisors,
      (h.shape f).residueSum (restrictRows r f a) 1 (j+1) q t := by
  by_cases hr : r.Coprime q
  · refine (sum_le_sum fun x _ ↦ h.F_power ha hq hr x t j).trans_eq ?_
    rw [← mul_sum,sum_comm]
    apply congrArg (tau r ^ j * ·)
    exact sum_congr rfl fun f hf ↦ sum_changeX hr (Nat.mem_divisors.mp hf).1
      (fun z ↦ ‖(h.shape f).F (restrictRows r f a) q z t 1‖^(j+1))
  · have he : s.residueSum a r (j+1) q t = 0 := by
      simp [Shape.residueSum,F_zero s a hr]
    rw [he]
    exact mul_nonneg (pow_nonneg (tau_nonneg _) _)
      (sum_nonneg fun _ _ ↦ Shape.residueSum_nonneg _ _ _ _ _ _)

end Short

end
end
end Axes
