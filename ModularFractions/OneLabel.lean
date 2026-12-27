module

public import ModularFractions.PowerCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Individual divisors and the initial bounded-scale estimate -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

theorem label_moment (m : ℕ) (hc : 1 ≤ C) (he : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Average) (Q T B : ℝ), 0 < Q → 0 < T → 0 ≤ B →
      Moderate M Q T C B m → ∀ (s : Shape) (a : ArrayRows), s.Rows a →
        ∀ r : ℕ, 0 < r → s.moment M a r m ≤
          B * D^m * (s.Z+s.N/r)^m * (s.scale Q T^η)^m * Q := by
  obtain ⟨A,hA,h⟩ := point_estimate (le_refl (1:ℝ)) (lt_min he zero_lt_one)
  have hc' := zero_lt_one.trans_le hc
  refine ⟨A*C,by positivity,?_⟩
  intro M Q T B hq ht hb hm s a ha r hr
  have hn := s.Npos
  have hz := s.Zpos
  have hy := s.scale_pos hq ht
  let L := A*C * s.scale Q T^η * (s.Z+s.N/r)
  have hl : 0 < L := by unfold L; positivity
  have hx : ∀ q ∈ M.moduli, ∀ x ∈ residues q, ∀ t,
      ‖s.F a q x t r‖^m ≤ L^m * growth T m t := by
    intro q hu x hx t
    rw [growth,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [s.F_eq]
    refine (norm_sum_le _ _).trans ((h s _ a q x t (hm.at_scale s hq ht hu hx t) ha r hr).trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (loss_factor hc hy ht t (min_le_right η 1)) hA.le) (by positivity)).trans ?_
    have he' := Real.rpow_le_rpow_of_exponent_le (s.scale_one hq ht) (min_le_left η 1)
    unfold L
    rw [show ∀ z : ℝ, A*(C*z*(1+|t|/T))*(s.Z+s.N/r) =
      A*C*z*(s.Z+s.N/r)*(1+|t|/T) from fun z ↦ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he' (by positivity)) (by positivity)) (by positivity)
  rw [Average.moment]
  refine (hm.compare (Average.Fits.power M s a r m) (by positivity) hx).trans_eq ?_
  unfold L
  simp only [mul_pow]
  ring

def PowerBound (M : Average) (Q T Y₀ L η : ℝ) (p₀ k : ℕ) : Prop :=
  ∀ (s : Shape) (a : ArrayRows), s.scale Q T ≤ Y₀ → s.Rows a → s.RoughRows p₀ a →
    s.moment M a 1 (2*k) ≤ L * s.cost Q T η k ^ (2*k)

theorem PowerBound.norm (h : PowerBound M Q T Y₀ L η p₀ k)
    (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (hl : 0 ≤ L) :
    NormBound M Q T Y₀ (root L (2*k)) η p₀ k := by
  intro s a hy ha hr
  have hL : 0 ≤ root L (2*k) := Real.rpow_nonneg hl _
  apply le_of_pow_le_pow_left₀ (by omega : 2*k ≠ 0) (mul_nonneg hL (s.cost_pos hq ht η k).le)
  rw [s.momentNorm_pow M a 1 (by omega : 0 < 2*k),mul_pow,root,
    Real.rpow_inv_natCast_pow hl (by omega)]
  exact h s a hy ha hr

theorem power_start (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (he : 0 < η) (hb : 0 ≤ B)
    (hm : Moderate M Q T C B (2*k)) (Y₀ : ℝ) (p₀ : ℕ) :
    ∃ L, PowerBound M Q T Y₀ L η p₀ k := by
  obtain ⟨D,hD,h⟩ := label_moment (2*k) hm.size he
  refine ⟨B * D^(2*k) * (2*|Y₀|)^(2*k),?_⟩
  intro s a hy ha _
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  have hs := s.scale_pos hq ht
  have hN : s.Z+s.N/(↑(1:ℕ):ℝ) ≤ 2*|Y₀| := by
    rw [Nat.cast_one,div_one]
    unfold scale at hy
    linarith [s.length,le_abs_self Y₀]
  have hQ : Q ≤ s.budget Q T k := by
    exact (le_mul_of_one_le_left hq.le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le s.one s.None))).trans (s.basic_cost k hq ht)
  refine (h M Q T B hq ht hb hm s a ha 1 one_pos).trans ?_
  rw [mul_assoc _ ((s.scale Q T^η)^(2*k))]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN _) (by positivity))
    ?_ (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hQ (by positivity)).trans
    (s.cost_lower hk hq ht he le_rfl le_rfl)

theorem power_descend (hD : 0 ≤ D) (h : ∀ L, 0 ≤ L → PowerBound M Q T Y₀ L η p₀ k →
      PowerBound M Q T Y₀ (D+L/4) η p₀ k)
    (hh : ∃ L, PowerBound M Q T Y₀ L η p₀ k) :
    PowerBound M Q T Y₀ (2*D+2) η p₀ k := by
  have mono : ∀ {U V : ℝ}, U ≤ V → PowerBound M Q T Y₀ U η p₀ k →
      PowerBound M Q T Y₀ V η p₀ k := by
    intro U V huv hu s a hy ha hr
    refine (hu s a hy ha hr).trans (mul_le_mul_of_nonneg_right huv ?_)
    exact Even.pow_nonneg (even_two_mul k) _
  obtain ⟨L,hL⟩ := hh
  obtain ⟨n,hn⟩ := exists_nat_gt L
  suffices ∀ m : ℕ, PowerBound M Q T Y₀ (m+(2*D+2)) η p₀ k →
      PowerBound M Q T Y₀ (2*D+2) η p₀ k from this n (mono (by linarith) hL)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h'
    apply ih
    refine mono ?_ (h _ (by positivity) h')
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]

end Shape

end
end
end Axes
