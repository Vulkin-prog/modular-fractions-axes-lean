module

public import ModularFractions.SmoothWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The same summable weight above the shrinking range -/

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

theorem long_square (hl : s.N/s.Z < (r:ℝ)) (hr : 0 < r) (k : ℕ) :
    (s.Z+s.N/r)^(2*k) ≤ 2^(2*k) * (s.Z*s.N)^k := by
  have hn := s.Npos
  have hz := s.Zpos
  have hh : s.N/r ≤ s.Z := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ hz).mp hl).le)
  refine (pow_le_pow_left₀ (by positivity) (show s.Z+s.N/r ≤ 2*s.Z by linarith) (2*k)).trans ?_
  rw [mul_pow,pow_mul s.Z]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left s.length hz.le) k) (by positivity)

theorem restore_loss (hy : 0 < Y) (he : 0 < η) (hr : r ∈ s.labels) :
    Y^η ≤ 2^η * (Y*s.N)^η * (r:ℝ)^(-η) := by
  have h := label_pos hr
  have hn := s.Npos
  have hh : (r:ℝ) ≤ 2*s.N := ((mem_smallRange hn.le).mp hr).2
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),
    ← Real.mul_rpow hy.le (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hh hy.le) he.le

theorem long_label (hk : 0 < k) (hc : 1 ≤ C) (he : 0 < η) (hB : 0 ≤ B) :
    ∃ D, 0 ≤ D ∧ ∀ (M : Average) (Q T : ℝ), 0 < Q → 0 < T →
      Moderate M Q T C B (2*k) → ∀ (s : Shape) (a : ArrayRows), s.Rows a →
        ∀ r ∈ s.labels, s.N/s.Z < (r:ℝ) →
          s.moment M a r (2*k) ≤ D * s.cost Q T η k^(2*k) * ((r:ℝ)^(-η))^(2*k) := by
  obtain ⟨A,hA,h⟩ := label_moment (2*k) hc he
  refine ⟨B * A^(2*k) * 2^(2*k) * ((2:ℝ)^η)^(2*k),by positivity,?_⟩
  intro M Q T hq ht hm s a ha r hr hl
  have hn := s.Npos
  have hz := s.Zpos
  have hy := s.scale_pos hq ht
  have hu := label_pos hr
  refine (h M Q T B hq ht hB hm s a ha r hu).trans ?_
  have h₁ := long_square hl hu k
  have h₂ := pow_le_pow_left₀ (by positivity) (restore_loss hy he hr) (2*k)
  have h₃ := s.basic_cost k hq ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h₁
    (by positivity)) h₂ (by positivity) (by positivity)) hq.le).trans ?_
  rw [s.cost_power hk hq ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)) (by positivity))
  simp only [mul_pow]
  exact le_of_eq (by ring)

end Shape

end
end
end Axes
