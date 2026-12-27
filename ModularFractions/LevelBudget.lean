module

public import ModularFractions.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform cost of each numerator level, including the second moment at full length -/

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

def price (N H Q : ℝ) (k : ℕ) := (H*N)^k * (Q + N^(2*k)/Q)

def size (N H Q : ℝ) := 2+Q+H+N+1

theorem price_pos (hn : 0 < N) (hh : 0 < H) (hq : 0 < Q) (k : ℕ) :
    0 < price N H Q k := by unfold price; positivity

theorem size_two (hn : 0 < N) (hh : 0 < H) (hq : 0 < Q) :
    2 ≤ size N H Q := by unfold size; linarith

theorem quadratic (N : ℝ) (k : ℕ) (hq : 0 < Q) :
    2*N^k ≤ Q+N^(2*k)/Q := by
  rw [mul_comm 2 k,pow_mul,← sub_le_iff_le_add',le_div_iff₀ hq]
  nlinarith only [sq_nonneg (N^k-Q)]

theorem charge (hZ : 0 < Z) (hz : Z ≤ H) (hL : L*Z ≤ 2*H) (hk : 0 < k) :
    L * Z^k ≤ 2 * H^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ',pow_succ',← mul_assoc,← mul_assoc]
  exact mul_le_mul hL (pow_le_pow_left₀ hZ.le hz _) (by positivity)
    (mul_nonneg (by norm_num) (hZ.le.trans hz))

theorem charge_extra (hZ : 0 < Z) (hz : Z ≤ H) (hL : L*Z ≤ 2*H) (hk : 0 < k)
    (he : 2 ≤ k ∨ Z = H) :
    L * Z^k * H / Z ≤ 2 * H^k := by
  rw [div_le_iff₀ hZ]
  rcases he with hk'|rfl
  · have hh := hZ.trans_le hz
    have hu := mul_le_mul_of_nonneg_right
      (charge hZ hz hL (by omega : 0 < k-1)) (mul_nonneg hZ.le hh.le)
    have h₁ : Z^(k-1)*Z = Z^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have h₂ : H^(k-1)*H = H^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [← h₁,← h₂]
    linarith only [hu]
  exact mul_le_mul_of_nonneg_right (charge hZ hz hL hk) hZ.le

theorem level_budget (s : Shape) (hk : 0 < k) (hle : 2 ≤ k ∨ s.Z = s.H)
    (hq : 0 < Q) (hL : L*s.Z ≤ 2*s.H) :
    L * s.budget Q 1 k ≤ 3 * price s.N s.H Q k := by
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  have h₁ := charge hz s.height hL hk
  have h₂ := charge_extra hz s.height hL hk hle
  have ha := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ s.N^k*(Q+s.N^k))
  have hb := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ s.N^k*(s.N^(2*k)/Q))
  have hc := mul_le_mul_of_nonneg_left (quadratic s.N k hq)
    (by positivity : 0 ≤ s.H^k*s.N^k)
  rw [Shape.budget,ite_eq_right hk.ne',price,mul_one,mul_pow,mul_pow,← mul_assoc L]
  rw [show L * (s.Z^k*s.N^k) * (Q+s.N^k+s.H*s.N^(2*k)/(s.Z*Q)) =
      L * s.Z^k * (s.N^k*(Q+s.N^k)) + L*s.Z^k*s.H/s.Z * (s.N^k*(s.N^(2*k)/Q)) by
        field_simp]
  linarith only [ha,hb,hc]

end Maxima

end
end
end Axes
