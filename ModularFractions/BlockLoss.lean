module

public import ModularFractions.BlockScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneously absorbing the divisor, scale and block count losses -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m : ℕ} {s : Shape} {b : Fin (2*k) → ArrayRows}
    {a : ArrayRows} {f : Fin (2*k) → ℕ → ℂ} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε δ R Y w u P : ℝ} {L : Finset ℕ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ}

theorem envelope_power (s : Shape) (j : ℕ) (hm : 1 ≤ M)
    (hq : 1/2 ≤ Q) (ht : 1 ≤ T)
    (hp : ((2*j+2:ℕ):ℝ) * δ * m ≤ ε) (hB : 0 < B) :
    (B * s.envelope j M Q T ^ δ)^m ≤
      (B*(M+4)^δ)^m * s.scale Q T^ε := by
  have ha := s.scale_two (show 0 < Q by linarith) (show 0 < T by linarith)
  have hy : 0 < s.scale Q T := by linarith
  rw [envelope,Real.mul_rpow (by linarith : 0 ≤ M+4) (by positivity),
    ← Real.rpow_natCast_mul hy.le,← mul_assoc,mul_pow,← Real.rpow_mul_natCast hy.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hp)
    (by
      have : 0 < M+4 := by linarith
      positivity)

structure Room (s : Shape) (j : ℕ) (M Q T δ P : ℝ) : Prop where
  allowed : Allowance (s.envelope j M Q T) 2 P
  small : s.envelope j M Q T^δ ≤ P

theorem room (j m : ℕ) (hm : 1 ≤ M) (hj : 0 < m) (he : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < R ∧
      ∀ (s : Shape) (Q T : ℝ), 1/2 ≤ Q → 1 ≤ T →
        ∃ P, s.Room j M Q T δ P ∧ P^m ≤ R*s.scale Q T^ε := by
  let a := ((2*j+2:ℕ):ℝ)
  let δ := min 1 (ε/(a*m))
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have hd' : a*δ*m ≤ ε := by
    rw [mul_comm a, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨B,hB,h⟩ := Allowance.exists_basic (by norm_num : (2:ℝ) ≤ 2) hd
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hm' : 0 < M+4 := by linarith
  refine ⟨δ,(B*(M+4)^δ)^m,hd,min_le_left _ _,by positivity,?_⟩
  intro s Q T hq ht
  have hy := (s.scale_two (show 0 < Q by linarith)
    (show 0 < T by linarith)).trans (s.envelope_size j hm hq ht)
  have hy' : 0 < s.envelope j M Q T := by linarith
  exact ⟨_,⟨h _ hy,le_mul_of_one_le_left (by positivity) hB⟩,
    s.envelope_power j hm hq ht hd' hb⟩

theorem Room.factors (h : s.Room j M Q T δ P)
    (hm : 1 ≤ M) (hq : 1/2 ≤ Q) (ht : 1 ≤ T)
    {f : Fin j → ℕ → ℂ} (hf : ∀ i n, 0 < n → ‖f i n‖ ≤ tau n ^ (j-1)) :
    ∀ i, ∀ n ∈ dyad s.N, ‖f i n‖ ≤ P^(j-1) := by
  intro i n hn
  have hh : s.N ≤ s.scale Q T := by
    unfold scale
    linarith [s.Hpos]
  refine (hf i n (den_pos hn)).trans (pow_le_pow_left₀ (tau_nonneg n)
    (h.allowed.small ((den_upper hn).trans ?_)) _)
  exact mul_le_mul_of_nonneg_left (hh.trans (s.envelope_size j hm hq ht)) (by norm_num)

theorem Room.count (h : s.Room j (extent j C c) Q T δ P)
    (hC : 1 ≤ C) (hc : 1 ≤ c) (hq : 1/2 ≤ Q) (ht : 1 ≤ T) :
    s.modulusCount j C c Q T ≤ 2*P :=
  clog_count h.allowed (s.envelope_floor j (extent_one j hC hc) hq ht)

theorem Room.use (h : s.Room j M Q T δ P)
    (hu : Block M D (s.switchScale j Q) T)
    (hq : 1/2 ≤ Q) (hd : 1/2 ≤ D) (he : 0 < δ) :
    s.scale D (time D (s.switchScale j Q))^δ ≤ P :=
  (Real.rpow_le_rpow (s.scale_pos hu.lower (Block.pos _ _)).le
    (s.envelope_block j hq hd hu) he.le).trans h.small

end Shape

end
end
end Axes
