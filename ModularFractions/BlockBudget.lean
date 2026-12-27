module

public import ModularFractions.ProductNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All three terms of the budget after the complementary switch -/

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

theorem compare_terms (s : Shape) (k : ℕ) (hq : 0 < Q)
    (h : Block M D (s.switchScale (2*(k+1)) Q) T) :
    let S := time D (s.switchScale (2*(k+1)) Q)
    (s.N / s.Z * D ≤ M * (s.H*s.N^(2*(k+1))/(s.Z*Q*T))) ∧
    (s.N / s.Z * s.N^k ≤ M * s.N^(k+1)) ∧
    (s.N / s.Z * (s.H*s.N^(2*k)/(s.Z*D*S)) ≤ M*Q) := by
  intro S
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  have hd := h.lower
  have ht := zero_lt_one.trans_le h.begin
  have hs : 0 < S := Block.pos _ _
  have hm := zero_lt_one.trans_le h.size
  have hu : s.switchScale (2*(k+1)) Q = s.H * s.N^(2*k) * s.N / Q := by
    rw [switchScale,show 2*(k+1)-1=2*k+1 by omega,pow_succ,mul_assoc]
  constructor
  · have hb := h.active
    rw [hu] at hb
    refine le_trans (show s.N/s.Z*D =
        (s.N/(s.Z*T))*(D*T) by field_simp).le ?_
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s.N/(s.Z*T))).trans_eq ?_
    rw [show 2*(k+1) = 2*k+2 by omega,pow_add]
    field_simp
  constructor
  · refine le_trans (b := s.N * s.N^k) (mul_le_mul_of_nonneg_right
      (div_le_self hn.le s.one) (by positivity)) ?_
    rw [← pow_succ']
    exact le_mul_of_one_le_left (by positivity) h.size
  · have hb : s.H*s.N^(2*k)*s.N ≤ D*S*Q := by
      have hv : s.switchScale (2*(k+1)) Q ≤ D*S := h.lower_scale
      rw [hu] at hv
      exact (div_le_iff₀ hq).mp hv
    refine le_trans (b := (s.H*s.N^(2*k)*s.N)/(D*S)) ?_
      (((div_le_iff₀ (by positivity : 0 < D*S)).mpr (hb.trans_eq (mul_comm _ _))).trans
        (le_mul_of_one_le_left hq.le h.size))
    have hz' := one_le_pow₀ s.one (n := 2)
    have he : s.N / s.Z * (s.H*s.N^(2*k)/(s.Z*D*S)) =
        ((s.H*s.N^(2*k)*s.N)/(D*S))/s.Z^2 := by field_simp
    rw [he]
    exact div_le_self (by positivity) hz'

theorem budget_upper (s : Shape) (k : ℕ) (hq : 0 < Q) (ht : 0 < T) :
    s.budget Q T k ≤ (s.Z*s.N)^k * (Q + s.N^k + s.H*s.N^(2*k)/(s.Z*Q*T)) := by
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  rw [budget]
  split
  next he =>
    subst k
    simp only [pow_zero,mul_zero,one_mul,mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  · exact le_rfl

theorem block_budget_succ (s : Shape) (k : ℕ) (hq : 0 < Q)
    (h : Block M D (s.switchScale (2*(k+1)) Q) T) :
    s.N^2 * s.budget D (time D (s.switchScale (2*(k+1)) Q)) k ≤
      M * s.budget Q T (k+1) := by
  let S := time D (s.switchScale (2*(k+1)) Q)
  have hn := s.Npos
  have hz := s.Zpos
  obtain ⟨hu,hv,hw⟩ := s.compare_terms k hq h
  refine (mul_le_mul_of_nonneg_left (s.budget_upper k h.lower (Block.pos D
    (s.switchScale (2*(k+1)) Q))) (sq_nonneg s.N)).trans ?_
  have hi := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu hv) hw)
    (by positivity : 0 ≤ (s.Z*s.N)^(k+1))
  rw [budget,ite_eq_right (Nat.succ_ne_zero _)]
  refine le_trans (le_of_eq ?_) (hi.trans_eq ?_)
  · rw [← mul_add,← mul_add,← mul_assoc,← mul_assoc,pow_succ]
    congr 1
    field_simp
    ring
  · ring

theorem block_budget (s : Shape) (hk : 0 < k) (hq : 0 < Q)
    (h : Block M D (s.switchScale (2*k) Q) T) :
    s.N^2 * s.budget D (time D (s.switchScale (2*k) Q)) (k-1) ≤ M * s.budget Q T k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact s.block_budget_succ j hq h

end Shape

end
end
end Axes
