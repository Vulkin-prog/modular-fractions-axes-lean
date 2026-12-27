module

public import ModularFractions.FrequencyBlock
public import ModularFractions.FractionScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinates for the common Mellin and Fourier weights -/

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

def logProduct (s : Shape) (p : Fin k → ℕ × ℤ) := log (denProduct p / s.N^k)

theorem DenRange.prod_pos (h : s.DenRange p) : 0 < (denProduct p:ℝ) :=
  (pow_pos s.Npos k).trans_le h.product.1

theorem DenRange.exp_log (h : s.DenRange p) :
    exp (s.logProduct p) = (denProduct p:ℝ)/s.N^k :=
  Real.exp_log (div_pos h.prod_pos (pow_pos s.Npos k))

theorem DenRange.log_range (h : s.DenRange p) : s.logProduct p ∈ Set.Icc (0:ℝ) (k*log 2) := by
  have hn := s.Npos
  have hp := h.prod_pos
  refine ⟨log_nonneg ((one_le_div (pow_pos hn _)).mpr h.product.1), ?_⟩
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity),← mul_pow]
  exact h.product.2

theorem DenRange.log_rows (h : s.DenRange p) :
    s.logProduct p = ∑ i, log ((p i).1 / s.N) := by
  have hn := s.Npos
  rw [← Real.log_prod, prod_div_distrib, prod_const,card_univ,Fintype.card_fin,
    logProduct,denProduct,Nat.cast_prod]
  intro i _
  exact (div_pos (hn.trans (h.lower i)) hn).ne'

theorem DenRange.coordinate (h : s.DenRange p) (hk : 0 < k) (Q d : ℝ) :
    (topSum p:ℝ)/Q/d = s.switchScale k Q/d * exp (s.logProduct p) * s.y p := by
  rw [h.exp_log,h.top_ratio hk]
  ring

/-- The order of integration agrees with (ftswitch). -/
theorem DenRange.separate (h : s.DenRange p) (hk : 0 < k)
    (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    {M : ℝ} (hb : Block M D (s.switchScale k Q) T)
    (hd : D ≤ |d|) (hu : |d| ≤ 2*D) :
    Φ (-T*s.y p) * W ((topSum p:ℝ)/Q/d) =
      let S := time D (s.switchScale k Q)
      (S⁻¹:ℝ) • ∫ w, phase (w*s.logProduct p) * ∫ t, phase (t*s.y p) *
        coeff Φ W (k*log 2) T S (s.switchScale k Q) d (t/S) w := by
  rw [h.coordinate hk]
  exact separation hp hw hc (mul_nonneg (by norm_num) (zero_le_one.trans hb.size))
    (hb.valid hd hu) (Block.pos _ _) _ h.log_range

end Shape

end
end
end Axes
