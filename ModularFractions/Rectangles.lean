module

public import ModularFractions.SignedIntervals
public import ModularFractions.Unreduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Intervals of either sign at each modulus and residue -/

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

variable {d e : Bool} {U V : ℕ → ℤ → Finset ℕ}

variable {S : Finset ℤ}

variable {F : ℕ → ℤ → Finset ℤ}

def rectangle (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
    (S : Finset ℤ) (J : Finset ℕ) :=
  ∑ n ∈ J, ∑ h ∈ S, raw N a h n q x

def rowSum (a : ArrayRows) (n q : ℕ) (x : ℤ) (S : Finset ℤ) :=
  ∑ h ∈ S, a n h * phase (h*((x:ℝ)*n.gcdA q/q))

theorem rectangle_eq (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ)
    (S : Finset ℤ) (J : Finset ℕ) :
    rectangle N a q x S J =
      ∑ n ∈ J with n ∈ dyad N ∧ n.Coprime q, rowSum a n q x S := by
  simp only [rectangle,rowSum,raw,sum_filter,sum_ite_irrel,sum_const_zero]

theorem Panel.zero (ha : Panel N H a) (n q : ℕ) (x : ℤ) : raw N a 0 n q x = 0 := by
  unfold raw
  split
  · rename_i h
    have hh : a n 0 = 0 := by_contra (fun he ↦ (ha.support n h.1 0 he).1 rfl)
    rw [hh,zero_mul]
  exact rfl

theorem rectangle_sides (ha : Panel N H a) (hh : 0 ≤ H) (q : ℕ) (x : ℤ)
    (hF : F q x ⊆ box H) (V : ℕ → ℤ → Finset ℕ) :
    rectangle N a q x (F q x) (V q x) =
      side false true N a (fun q x ↦ half true H (F q x)) V q x +
      side false false N a (fun q x ↦ half false H (F q x)) V q x := by
  unfold rectangle
  rw [sum_comm,half_sum hh hF _ (by simp [ha.zero])]
  simp [side,column,atom]

def Cuts (Q H : ℝ) (k : ℕ) (F : ℕ → ℤ → Finset ℤ) : Prop :=
  (∀ q ∈ dyad Q, ∀ x ∈ residues q, F q x ⊆ box H ∧ Consecutive (F q x)) ∧
  (2 ≤ k ∨ ∃ S, Consecutive S ∧ F = fun _ _ ↦ S)

theorem Cuts.halves (hf : Cuts Q H k F) (d : Bool) :
    Admissible Q H k (fun q x ↦ half d H (F q x)) := by
  refine ⟨fun q hq x hx ↦ half_segment d H (hf.1 q hq x hx).2,hf.2.imp_right ?_⟩
  rintro ⟨S,hS,rfl⟩
  exact ⟨_,half_segment d H hS,rfl⟩

theorem rectangles_bound (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows} {F : ℕ → ℤ → Finset ℤ}
      {V : ℕ → ℤ → Finset ℕ}, 1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      Intervals Q (2*N) V → Cuts Q H k F →
      moment Q (2*k) (fun q x ↦ rectangle N a q x (F q x) (V q x)) ≤
        B * size N H Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := pair_max hk he
  refine ⟨B,hB,?_⟩
  intro N H Q a F V hH hN hq ha hv hf
  refine le_trans ?_ (h (U := fun d q x ↦ half d H (F q x)) (V := fun _ ↦ V)
    hH hN hq ha (fun _ ↦ hv) hf.halves)
  exact mono (fun q hq x hx ↦ le_of_eq (by
    dsimp only
    rw [rectangle_sides ha (zero_le_one.trans hH) q x (hf.1 q hq x hx).1 V]))

end Maxima

end
end
end Axes
