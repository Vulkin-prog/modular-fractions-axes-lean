module

public import ModularFractions.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the sharp lower moment to the quartic reduction -/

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

/-- The induction hypothesis is only needed on the sharp real interval. -/
def Hybrid (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T → s.Rows a →
      s.onBox a Q T k ≤ C * s.scale Q T^ε * s.budget Q T k

theorem box_budget (s : Shape) (k : ℕ) (hq : 0 < Q) (ht : 0 < T)
    (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) (hC : 0 ≤ C) :
    d * (C * s.scale Q (T*d)^ε * s.budget Q (T*d) k) ≤
      d^2 * (C * s.scale Q T^ε * s.budget Q T k) := by
  have hd' : 0 < d := by linarith
  have hh := s.scale_pos hq ht
  have hs : s.scale Q (T*d)^ε ≤ d * s.scale Q T^ε := by
    refine (Real.rpow_le_rpow (s.scale_pos hq (by positivity)).le
      (s.scale_dilate hq T hd) he.le).trans ?_
    rw [Real.mul_rpow hd'.le hh.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le hd he'
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hs hC)
    (s.budget_dilate k hq ht hd) (s.budget_pos hq (by positivity) k).le
    (by positivity)) hd'.le).trans_eq (by ring)

theorem Hybrid.weighted (h : Hybrid k) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B, 0 < B ∧ ∀ (s : Shape) (a : ArrayRows) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T →
    s.Rows a → ∀ L ⊆ dyad Q, s.energy a L T k ≤ B * s.scale Q T^ε * s.budget Q T k := by
  obtain ⟨C,hC,hb⟩ := h ε he
  refine ⟨2*C,by positivity,?_⟩
  intro s a Q T hq ht ha L hL
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := by linarith
  have hm := s.scale_pos hq' ht'
  have hn := s.budget_pos hq' ht' k
  refine (s.energy_subset a T k hL).trans ?_
  rw [as_packet, mul_assoc (2:ℝ) C,mul_assoc (2:ℝ)]
  apply weighted_of_slabs (g := fun u ↦ s.packet a (dyad Q) k (T*u)) (by positivity)
    ((s.packet_cont a (dyad Q) k).comp (continuous_const.mul continuous_id))
    (fun u ↦ s.packet_nn a _ _ (T*u)) (s.packet_int a _ _ T)
  intro i
  have hi : 1 ≤ (i:ℝ)+1 := by simp
  rw [box_dilate _ _ _ _ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hb s a Q (T*(i+1)) hq
    (one_le_mul_of_one_le_of_one_le ht hi) ha) (by positivity)).trans
      (s.box_budget k hq' ht' hi he he' hC.le)

end Shape

end
end
end Axes
