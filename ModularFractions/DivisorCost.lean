module

public import ModularFractions.SplitGCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of a fixed greatest common divisor in each signed sum -/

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

theorem price_div (k : ℕ) (hn : 0 < N) (hh : 0 < H) (hq : 0 < Q) (hr : 0 < r) :
    price (N/r) (H/r) Q k ≤ price N H Q k * ((r:ℝ)⁻¹)^(2*k) := by
  have he : N/r ≤ N := div_le_self hn.le (Nat.one_le_cast.mpr hr)
  have hl := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) he (2*k)) hq.le
  unfold price
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hl Q) (by positivity)).trans_eq ?_
  rw [pow_mul]
  simp only [div_eq_mul_inv,mul_pow,← pow_mul]
  ring

theorem size_div (hn : 0 < N) (hh : 0 < H) (hr : 0 < r) :
    size (N/r) (H/r) Q ≤ size N H Q := by
  have he : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
  unfold size
  linarith [div_le_self hn.le he,div_le_self hh.le he]

def SideBound (e : Bool) (k : ℕ) (ε B : ℝ) : Prop :=
  ∀ {N H Q : ℝ} {a : ArrayRows} {U V : ℕ → ℤ → Finset ℕ},
      1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a → Intervals Q (2*N) V →
      Admissible Q H k U → ∀ d : Bool,
      moment Q (2*k) (side e d N a U V) ≤ B * size N H Q^ε * price N H Q k

theorem SideBound.component_bound (h : SideBound true k ε B) (he : 0 < ε) (hB : 0 < B)
    (hH : 1 ≤ H) (hN : H ≤ N)
    (hq : 1/2 ≤ Q) (ha : Panel N H a) (hv : Intervals Q (2*N) V) (hu : Admissible Q H k U) (d : Bool) (hr : r ∈ base H) :
    moment Q (2*k) (component d N a U V r) ≤
      B * size N H Q^ε * price N H Q k * ((r:ℝ)⁻¹)^(2*k) := by
  have hh := zero_lt_one.trans_le hH
  have hn := hh.trans_le hN
  have hq' : 0 < Q := by linarith
  have hp := (mem_Ioc.mp hr).1
  have hr' : 0 < (r:ℝ) := by positivity
  have hh' : 1 ≤ H/r := (one_le_div hr').mpr ((mem_base hh.le).mp hr).2
  have hv' : Intervals Q (2*(N/r)) (pull r V) := by
    rw [← mul_div_assoc]
    exact hv.pull_down (by positivity) hp
  have hb := h hh' (div_le_div_of_nonneg_right hN hr'.le) hq (ha.contract_rows hn.le hp)
    hv' (hu.pull_down hh.le hp) d
  refine le_trans ?_ (hb.trans ?_)
  · unfold moment
    refine mono fun q _ x _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ _
    unfold component
    split
    · exact le_rfl
    · rw [norm_zero];exact norm_nonneg _
  have hy := zero_lt_two.trans_le (size_two hn hh hq')
  have hy' := size_two (by positivity : 0 < N/r) (by positivity : 0 < H/r) hq'
  have ht := Real.rpow_le_rpow (by linarith : 0 ≤ size (N/r) (H/r) Q)
    (size_div hn hh hp) he.le
  rw [mul_assoc (B * size N H Q^ε)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht hB.le) (price_div k hn hh hq' hp)
    (price_pos (by positivity) (by positivity) hq' _).le (by positivity)

end Maxima

end
end
end Axes
