module

public import ModularFractions.FractionProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Additive orthogonality with precisely the zero residue removed -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q : ℕ}

theorem residues_sum_eq {M : Type*} [AddCommGroup M] (hq : 0 < q) (f : ℤ → M) :
    ∑ x ∈ residues q, f x = ∑ n ∈ range q, f n - f 0 := by
  have he : ∑ x ∈ residues q, f x = ∑ x ∈ Ico 1 q, f x := by
    refine sum_bij' (fun x _ ↦ x.toNat) (fun n _ ↦ (n:ℤ)) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro i hi
      simp only [residues, mem_Ico] at *
    all_goals first | omega | congr 1; omega
  rw [he, sum_Ico_eq_sub (fun n ↦ f n) hq, sum_range_one, Nat.cast_zero]

theorem phase_dvd (hq : 0 < q) (m : ℤ) :
    phase (m / (q:ℝ)) = 1 ↔ (q:ℤ) ∣ m := by
  rw [phase_eq_one]
  constructor
  · rintro ⟨z,hz⟩
    rw [div_eq_iff (by positivity), mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z, by push_cast; field_simp⟩

theorem nonzero_sum (hq : 0 < q) (m : ℤ) :
    (∑ x ∈ residues q, phase (x * (m / (q:ℝ)))) =
      (if (q:ℤ) ∣ m then (q:ℂ) else 0) - 1 := by
  rw [residues_sum_eq hq]
  simp only [Int.cast_natCast, Int.cast_zero,zero_mul,phase_zero]
  rw [phase_sum (N := q) (x := m / (q:ℝ)) ⟨m, mul_div_cancel₀ _ (by positivity)⟩]
  simp only [phase_dvd hq]

def nonzeroMean {ι : Type*} [Fintype ι] (p : ι → ℕ × ℤ) (q : ℕ) :=
  (∑ x ∈ residues q, phase (x * (inverseSum p q / (q:ℝ)))) / (q:ℂ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ × ℤ}

/-- The local factor in (secondzero). No primitivity or pairwise assumption. -/
theorem nonzeroMean_eq (hq : 0 < q) (hu : (denProduct p).Coprime q) :
    nonzeroMean p q = ((if (q:ℤ) ∣ topSum p then (1:ℂ) else 0) - 1 / q) := by
  simp only [nonzeroMean, nonzero_sum hq, inverseSum_dvd hu, sub_div]
  split <;> simp [hq.ne']

/-- The factor left by averaging the row product in the original modulus. -/
theorem first_zero (hq : 0 < q) (hp : Reduced p) :
    (if (denProduct p).Coprime q then nonzeroMean p q else 0) =
      (if (q:ℤ) ∣ topSum p then (1:ℂ) else 0) -
        (if (denProduct p).Coprime q then (1:ℂ) / q else 0) := by
  by_cases hu : (denProduct p).Coprime q
  · rw [ite_eq_left hu, nonzeroMean_eq hq hu, ite_eq_left hu]
  · have hh : ¬ (q:ℤ) ∣ topSum p := fun h ↦ hu (hp.unit_of_dvd h)
    simp [hh,hu]

end
end
end Axes
