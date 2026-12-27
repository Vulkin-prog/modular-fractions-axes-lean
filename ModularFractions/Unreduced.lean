module

public import ModularFractions.DivisorCost
public import ModularFractions.TotalPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Maximal estimates without a numerator–denominator coprimality condition -/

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

theorem full_max (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ SideBound false k ε B := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨B,hB,h⟩ := reduced_max hk he'
  have hb : SideBound true k (ε/2) B := h
  obtain ⟨D,hD,hd⟩ := harmonic_loss (by omega : 0 < 2*k) he'
  refine ⟨D*B,by positivity,?_⟩
  intro N H Q a U V hH hN hq ha hv hu d
  have hh := zero_lt_one.trans_le hH
  have hn := hh.trans_le hN
  have hq' : 0 < Q := by linarith
  have hy := size_two hn hh hq'
  have hy' := zero_lt_two.trans_le hy
  have hp := price_pos hn hh hq' k
  have ht (r) (hr : r ∈ base H) := hb.component_bound he' hB hH hN hq ha hv hu d hr
  refine (power_sum (g := component d N a U V) (w := fun r ↦ (r:ℝ)⁻¹)
    (by omega : 0 < 2*k) (fun r hr ↦ inv_pos.mpr (Nat.cast_pos.mpr (mem_Ioc.mp hr).1))
    ?_ (fun r hr ↦ ht r hr)).trans ?_
  · intro q hq x hx
    have hq'' := Nat.cast_pos.mp (hq'.trans ((mem_dyad hq'.le).mp hq).1)
    exact full_side d a V x hn.le hq'' (hu.1 q hq x hx).sub
  refine (mul_le_mul_of_nonneg_right (hd hy (by unfold size; linarith : H ≤ size N H Q))
    (by positivity)).trans_eq ?_
  have hε : size N H Q^(ε/2) * size N H Q^(ε/2) = size N H Q^ε := by
    rw [← Real.rpow_add hy',add_halves]
  rw [← hε]
  ring

theorem addition (Q : ℝ) (m : ℕ) (f g : Signal) :
    moment Q m (fun q x ↦ f q x + g q x) ≤ 2^(m-1) * (moment Q m f + moment Q m g) := by
  unfold moment
  rw [← plus,← times]
  exact mono (fun q _ x _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) m).trans
    (add_pow_le (norm_nonneg _) (norm_nonneg _) m))

theorem pair_max (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows} {U V : Bool → ℕ → ℤ → Finset ℕ},
      1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      (∀ d, Intervals Q (2*N) (V d)) → (∀ d, Admissible Q H k (U d)) →
      moment Q (2*k) (fun q x ↦ side false true N a (U true) (V true) q x +
        side false false N a (U false) (V false) q x) ≤ B * size N H Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := full_max hk he
  refine ⟨2^(2*k-1)*(B+B),by positivity,?_⟩
  intro N H Q a U V hH hN hq ha hv hu
  refine (addition Q (2*k) _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (h hH hN hq ha (hv true) (hu true) true)
    (h hH hN hq ha (hv false) (hu false) false)) (by positivity)).trans_eq (by ring)

end Maxima

end
end
end Axes
