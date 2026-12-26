module

public import ModularFractions.RadiusCost
public import ModularFractions.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the two error terms with the moment bound -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {Q Y L T c : ℝ}
  {I : Fin k → ℕ → Finset ℤ}

theorem power_small (s : Shape) (k : ℕ) : (s.Z*s.N)^k ≤ s.N^(2*k) := by
  rw [pow_mul, sq]
  have := s.Zpos
  have := s.Npos
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right s.length s.Npos.le) _

theorem power_lower (s : Shape) (k : ℕ) : s.N^(2*k) ≤ (s.Z*s.N)^k * s.N^k := by
  have := s.Npos
  rw [pow_mul,sq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left s.Npos.le s.one) s.Npos.le) _

theorem power_small' (s : Shape) (hk : 0 < k) : (s.Z*s.N)^k ≤ s.Z*s.N^(2*k-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [show 2*(r+1)-1 = 2*r+1 by omega, pow_succ,pow_succ s.N, mul_left_comm s.Z]
  have := s.Npos
  have := s.Zpos
  exact mul_le_mul_of_nonneg_right (s.power_small r) (by positivity)

theorem big_radius_term (s : Shape) (hk : 0 < k) (hq : 0 < Q) :
    s.listMass (2*k) / s.switchScale (2*k) Q ≤ (s.Z*s.N)^k * Q := by
  have := s.Npos
  have := s.Zpos
  have := s.Hpos
  rw [listMass,switchScale, div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),
    pow_mul', sq]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.power_small' hk)
    (by positivity : 0 ≤ (s.Z*s.N)^k)) (by positivity))
  field_simp
  exact le_rfl

theorem big_radius (s : Shape) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) :
    s.listMass (2*k) / s.switchScale (2*k) Q + s.N^(2*k) ≤ s.budget Q T k := by
  have := s.Npos
  have := s.Zpos
  have := s.Hpos
  rw [budget,ite_eq_right hk.ne',mul_add,mul_add]
  exact le_add_of_le_of_nonneg (add_le_add (s.big_radius_term hk hq) (s.power_lower k))
    (by positivity)

theorem small_radius_term (s : Shape) (k : ℕ) (hq : 0 < Q) (ht : 0 < T) :
    s.listMass (2*k) / T / Q ≤ (s.Z*s.N)^k * (s.H*s.N^(2*k)/(s.Z*Q*T)) := by
  have := s.Npos
  have := s.Zpos
  have := s.Hpos
  rw [listMass, pow_mul', sq]
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.power_small k) (by positivity : 0 ≤ (s.Z*s.N)^k))
      s.Hpos.le) s.Zpos.le) ht.le) hq.le) ?_
  exact le_of_eq (by ring)

theorem small_radius (s : Shape) (hk : 0 < k) (hq : 1/2 ≤ Q) (ht : 0 < T) (hc : 1 ≤ c) :
    (s.listMass (2*k) * c / T + s.N^(2*k)) / Q ≤ 2*c*s.budget Q T k := by
  have hq' : 0 < Q := by linarith
  have := s.Npos
  have := s.Zpos
  have := s.Hpos
  have hc' : 0 < c := by linarith
  have hb : s.N^(2*k) / Q ≤ 2*c*((s.Z*s.N)^k*s.N^k) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.power_lower k) (by positivity))
    rw [div_le_iff₀ hq', mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  rw [budget,ite_eq_right hk.ne',add_div,mul_add,mul_add,mul_add,mul_add]
  rw [add_comm]
  apply add_le_add (le_add_of_nonneg_of_le (by positivity) hb)
  refine le_trans (le_of_eq (by ring : s.listMass (2*k)*c/T/Q = c*(s.listMass (2*k)/T/Q))) ?_
  exact mul_le_mul (by linarith) (s.small_radius_term k hq' ht)
    (by have := s.listMass_pos (2*k); positivity) (by positivity)

end Shape

end
end
end Axes
