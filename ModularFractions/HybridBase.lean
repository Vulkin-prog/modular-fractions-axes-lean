module

public import ModularFractions.LowerEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact mass at order zero -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {a : ArrayRows} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

theorem count_dyad (hq : 0 ≤ Q) : ((dyad Q).card : ℝ) ≤ 2*Q := by
  rw [dyad,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

theorem count_residues (q : ℕ) : (residues q).card ≤ q := by
  rw [residues,Int.card_Ico]
  omega

theorem mass_residues (L : Finset ℕ) :
    ∑ q ∈ L, ((residues q).card : ℝ) / q ≤ L.card := by
  refine (sum_le_sum (g := fun _ ↦ (1:ℝ)) fun q _ ↦ ?_).trans_eq (by simp)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (count_residues q)) (by positivity)

theorem mass_box (s : Shape) (a : ArrayRows) (Q T : ℝ) :
    s.onBox a Q T 0 = 2 * ∑ q ∈ dyad Q, ((residues q).card : ℝ) / q := by
  simp only [onBox,packet,residueSum,mul_zero,pow_zero,sum_const,nsmul_eq_mul,mul_one]
  rw [setIntegral_const,slab,Real.volume_real_Icc,smul_eq_mul]
  norm_num

theorem hybrid_zero : Hybrid 0 := by
  intro ε he
  refine ⟨4,by norm_num,?_⟩
  intro s a Q T hq ht _
  have hq' : 0 < Q := by linarith
  have hs := s.scale_two hq' (show 0 < T by linarith)
  have he' : 1 ≤ s.scale Q T^ε := Real.one_le_rpow (by linarith) he.le
  rw [mass_box,budget,ite_eq_left rfl]
  refine (mul_le_mul_of_nonneg_left ((mass_residues _).trans (count_dyad hq'.le))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hq'.le

end Shape

end
end
end Axes
