module

public import ModularFractions.ListWeight
public import ModularFractions.DivisorSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the entire switched range before separating the variables -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {Q : ℝ} {q : ℕ}
variable {Φ : ℝ → ℂ} {W : ℝ → ℝ} {C A L T S U d D : ℝ}

def extent (k : ℕ) (C c : ℝ) := C * 2^k * c

variable {c : ℝ}

theorem extent_one (k : ℕ) (hC : 1 ≤ C) (hc : 1 ≤ c) : 1 ≤ extent k C c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (by norm_num))) hc

theorem shift_pos (s : Shape) (k : ℕ) (hq : 0 < Q) : 0 < s.switchScale k Q :=
  div_pos (mul_pos s.Hpos (pow_pos s.Npos _)) hq

theorem DenRange.limit (h : s.DenRange p) (hk : 0 < k) (hq : 0 < Q)
    (hc : 0 ≤ C) (hy : |s.y p| ≤ c/T) :
    C*((topSum p).natAbs/(Q:ℝ)) ≤ extent k C c * (s.switchScale k Q/T) := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact ((mul_le_mul_of_nonneg_left (h.abs_scale hk hq).2 hc).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
    (mul_nonneg (by positivity) (s.shift_pos k hq).le)) hc)).trans_eq (by unfold extent; ring)

theorem DenRange.switch_extend (h : s.DenRange p) (hk : 0 < k) (hq : 0 < Q)
    (hw : Cutoff C W) (hy : |s.y p| ≤ c/T) :
    shiftedSum C W Q p =
      ∑ m ∈ segment (extent k C c) (s.switchScale k Q/T),
        (W (|(topSum p:ℝ)|/Q/m):ℂ) *
          (if (denProduct p).Coprime m then nonzeroMean p m else 0) := by
  let B : ℝ := (topSum p).natAbs/Q
  have hb : 0 ≤ B := by unfold B; positivity
  have he (m : ℕ) : turned W (m/B) = W (|(topSum p:ℝ)|/Q/m) := by
    rw [turned,inv_div, show B = |(topSum p:ℝ)|/Q by
      unfold B
      rw [Nat.cast_natAbs, Int.cast_abs]]
  simp only [shiftedSum,switchSum,← he]
  apply sum_subset
  · exact Icc_subset_Icc le_rfl (Nat.floor_mono (h.limit hk hq hw.pos.le hy))
  intro m _ hn
  suffices hh : turned W (m/B) = 0 by rw [hh,Complex.ofReal_zero,zero_mul]
  by_contra hw'
  rcases hb.eq_or_lt with h0|h0
  · have := (hw.reciprocal.support _ hw').1
    rw [← h0,div_zero] at this
    exact (not_lt.mpr (inv_pos.mpr hw.pos).le) this
  · exact hn (hw.reciprocal.in_segment h0 hw')

theorem block_of_segment (s : Shape) (k : ℕ) (hq : 0 < Q) (ht : 1 ≤ T)
    (hC : 1 ≤ C) (hc : 1 ≤ c) (hd : 0 < D) (hm : D ≤ (q:ℝ))
    (hr : q ∈ segment (extent k C c) (s.switchScale k Q/T)) :
    Block (extent k C c) D (s.switchScale k Q) T := by
  have ht' := zero_lt_one.trans_le ht
  have hu := s.shift_pos k hq
  have he := extent_one k hC hc
  refine ⟨he,hd,hu,ht,?_⟩
  have hq' := hm.trans ((mem_segment (zero_le_one.trans he) (div_pos hu ht')).mp hr).2
  rw [← mul_div_assoc] at hq'
  exact (le_div_iff₀ ht').mp hq'

theorem mirror (h : Cutoff C W) (x : ℝ) :
    W |x| = W x + W (-x) := by
  have hh (u : ℝ) (hu : u ≤ 0) : W u = 0 := by
    by_contra hb
    exact (not_lt.mpr hu) ((inv_pos.mpr h.pos).trans (h.support u hb).1)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,hh _ (neg_nonpos.mpr hx),add_zero]
  · rw [abs_of_nonpos hx,hh _ hx,zero_add]

/-- A common set of positive indices. The two smooth terms have opposite
arguments. The list-dependence in the sign and in the original range is gone. -/
theorem DenRange.both_signs (h : s.DenRange p) (hk : 0 < k) (hq : 0 < Q)
    (hw : Cutoff C W) (hy : |s.y p| ≤ c/T) :
    shiftedSum C W Q p =
      ∑ m ∈ segment (extent k C c) (s.switchScale k Q/T),
        ((W ((topSum p:ℝ)/Q/m):ℂ) + W ((topSum p:ℝ)/Q/(-m:ℝ))) *
          (if (denProduct p).Coprime m then nonzeroMean p m else 0) := by
  rw [h.switch_extend hk hq hw hy]
  refine sum_congr rfl fun m _ ↦ ?_
  have he : |(topSum p:ℝ)|/Q/m = |(topSum p:ℝ)/Q/m| := by
    rw [abs_div,abs_div,abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rw [he,mirror hw, div_neg_eq_neg_div,Complex.ofReal_add]

end Shape

end
end
end Axes
