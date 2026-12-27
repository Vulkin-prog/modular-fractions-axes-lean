module

public import ModularFractions.NumeratorLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both interval choices for reduced modular fractions -/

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

/-- The numerator interval may be chosen separately for every modulus and
residue at orders at least four. A common interval is enough at order two. -/
def Admissible (Q H : ℝ) (k : ℕ) (U : ℕ → ℤ → Finset ℕ) : Prop :=
  Intervals Q H U ∧ (2 ≤ k ∨ ∃ S, Segment H S ∧ U = fun _ _ ↦ S)

theorem fixed_numerator (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows} {V : ℕ → ℤ → Finset ℕ},
      1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a → Intervals Q (2*N) V →
      ∀ d : Bool, ∀ I, Segment H I →
      moment Q (2*k) (side true d N a (fun _ _ ↦ I) V) ≤ B * size N H Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := denominator_max hk he
  have hb : BlockBound k ε B := h
  refine ⟨B*3,by positivity,?_⟩
  intro N H Q a V hH hN hq ha hv d I hi
  let s : Shape := ⟨N,H,H,hH,hN,le_rfl⟩
  have hh := zero_lt_one.trans_le hH
  have hq' : 0 < Q := by linarith
  have hs := zero_lt_two.trans_le (size_two (hh.trans_le hN) hh hq')
  have ht := hb.cell_sum s ha hq hv d hi (fun i hi' j hj ↦ width_all hh.le i (hi.sub hi') j (hi.sub hj))
  have hl := level_budget s hk (.inr rfl) hq' (by change 1*H ≤ 2*H; linarith)
  rw [one_mul] at hl
  change _ ≤ B * size N H Q^ε * s.budget Q 1 k at ht
  change _ ≤ 3 * price N H Q k at hl
  exact ht.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring))

theorem moving_numerator (hk : 2 ≤ k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows} {U V : ℕ → ℤ → Finset ℕ},
      1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a → Intervals Q (2*N) V →
      Intervals Q H U → ∀ d : Bool,
      moment Q (2*k) (side true d N a U V) ≤ B * size N H Q^ε * price N H Q k := by
  have hk' : 0 < k := by omega
  have he' : 0 < ε/2 := by positivity
  obtain ⟨B,hB,h⟩ := denominator_max hk' he'
  have hb : BlockBound k (ε/2) B := h
  obtain ⟨D,hD,hd⟩ := grid_allowance (by omega : 0 < 2*k) he'
  refine ⟨D*(3*B),by positivity,?_⟩
  intro N H Q a U V hH hN hq ha hv hu d
  have hh := zero_lt_one.trans_le hH
  have hn := hh.trans_le hN
  have hq' : 0 < Q := by linarith
  have hy := size_two hn hh hq'
  have hy' := zero_lt_two.trans_le hy
  have hp := price_pos hn hh hq' k
  obtain ⟨i,hi,hi',hl⟩ := hd hH hy (by unfold size; linarith)
  have ht (l) (h : l ∈ range (i+1)) : 2^l ≤ (2:ℝ)*H :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_of_lt_succ (mem_range.mp h))).trans hi'
  refine (grid_max (f := column true d N a V) hh.le hi (by omega : 0 < 2*k)
    (by positivity : 0 ≤ 3 * B * size N H Q^(ε/2) * price N H Q k) hu
    (fun l h ↦ hb.numerator_level hk hB hH hN hq ha hv d (ht l h))).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  have hε : size N H Q^(ε/2) * size N H Q^(ε/2) = size N H Q^ε := by
    rw [← Real.rpow_add hy',add_halves]
  rw [← hε]
  ring

theorem reduced_max (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows} {U V : ℕ → ℤ → Finset ℕ},
      1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a → Intervals Q (2*N) V →
      Admissible Q H k U → ∀ d : Bool,
      moment Q (2*k) (side true d N a U V) ≤ B * size N H Q^ε * price N H Q k := by
  by_cases hk' : 2 ≤ k
  · obtain ⟨B,hB,h⟩ := moving_numerator hk' he
    exact ⟨B,hB,fun {_ _ _ _ _ _} hH hN hq ha hv hu ↦ h hH hN hq ha hv hu.1⟩
  obtain ⟨B,hB,h⟩ := fixed_numerator hk he
  refine ⟨B,hB,?_⟩
  intro N H Q a U V hH hN hq ha hv hu d
  obtain ⟨I,hi,rfl⟩ := hu.2.resolve_left hk'
  exact h hH hN hq ha hv d I hi

end Maxima

end
end
end Axes
