module

public import ModularFractions.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive sums over nonzero residues -/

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

abbrev Field := ℕ → ℤ → ℝ
abbrev Signal := ℕ → ℤ → ℂ

def total (Q : ℝ) (f : Field) := ∑ q ∈ dyad Q, (∑ x ∈ residues q, f q x) / q

def moment (Q : ℝ) (m : ℕ) (f : Signal) := total Q (fun q x ↦ ‖f q x‖^m)

theorem nonneg {f : Field} (Q : ℝ) (h : ∀ q x, 0 ≤ f q x) :
    0 ≤ total Q f :=
  sum_nonneg fun q _ ↦ div_nonneg (sum_nonneg fun x _ ↦ h q x) (by positivity)

theorem moment_nn (Q : ℝ) (m : ℕ) (f : Signal) : 0 ≤ moment Q m f :=
  nonneg Q fun _ _ ↦ by positivity

theorem mono {f g : Field} (h : ∀ q ∈ dyad Q, ∀ x ∈ residues q, f q x ≤ g q x) :
    total Q f ≤ total Q g :=
  sum_le_sum fun q hq ↦ div_le_div_of_nonneg_right
    (sum_le_sum fun x hx ↦ h q hq x hx) (by positivity)

theorem times (Q C : ℝ) (f : Field) :
    total Q (fun q x ↦ C * f q x) = C * total Q f := by
  simp only [total,← mul_sum, mul_div_assoc]

theorem commute (Q : ℝ) (S : Finset ι) (f : ι → Field) :
    total Q (fun q x ↦ ∑ i ∈ S, f i q x) = ∑ i ∈ S, total Q (f i) := by
  unfold total
  simp_rw [sum_comm (s := residues _) (t := S), sum_div]
  rw [sum_comm (s := dyad Q)]

theorem zero_frequency (hk : 0 < k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (a : ArrayRows) (Q : ℝ), 1/2 ≤ Q → s.Rows a →
      moment Q (2*k) (fun q x ↦ s.F a q x 0 1) ≤ B * s.scale Q 1^ε * s.budget Q 1 k := by
  obtain ⟨C,hC,hc⟩ := Shape.single_frequency hk
  obtain ⟨D,hD,hd⟩ := (Shape.hybrid_all k).weighted he he'
  refine ⟨C*D,by positivity,?_⟩
  intro s a Q hq ha
  have hh := hd s a Q 1 hq le_rfl ha (dyad Q) le_rfl
  unfold moment
  refine (mono (g := fun q x ↦ C*s.singlePower a q x 1 k)
    (fun q _ x _ ↦ hc s a q x)).trans ?_
  rw [times]
  exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring)

end Maxima

end
end
end Axes
