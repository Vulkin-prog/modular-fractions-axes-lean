module

public import ModularFractions.FourierRecovery
public import ModularFractions.CompactWeight
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compact family in the switch, including negative divisors -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {Φ : ℝ → ℂ} {W : ℝ → ℝ} {C A L : ℝ}

def window (L : ℝ) : ContDiffBump (0:ℝ) :=
  ⟨|L|+1, |L|+2, by positivity, by linarith⟩

theorem window_one {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) L) : window L x = 1 := by
  apply (window L).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
  exact hx.2.trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))

def ranges (A : ℝ) : Set (ℝ × ℝ) :=
  slab A ×ˢ (slab A ∩ {b | 1 ≤ A*|b|})

theorem ranges_compact (A : ℝ) : IsCompact (ranges A) :=
  (slab_compact A).prod ((slab_compact A).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_id.abs)))

def switched (Φ : ℝ → ℂ) (W : ℝ → ℝ) (L : ℝ) (p : ℝ × ℝ) (z l : ℝ) : ℂ :=
  (window L l : ℂ) * Φ (p.1*z) * W (p.2 * exp l * z)

def radius (A C L : ℝ) := max (|L|+2) (A * exp (|L|+2) * C)

theorem weighted_family (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W)
    (hc : Cutoff C W) (ha : 0 ≤ A) (L : ℝ) :
    Family (ranges A) (radius A C L) (switched Φ W L) := by
  refine ⟨?_,ranges_compact _,?_⟩
  · have hb : ContDiff ℝ ∞ (window L) := (window L).contDiff
    refine ContDiff.mul (ContDiff.mul (Complex.ofRealCLM.contDiff.comp
      (hb.comp contDiff_snd)) (hp.comp ?_)) (Complex.ofRealCLM.contDiff.comp (hw.comp ?_))
    · exact (contDiff_fst.fst.fst.mul contDiff_fst.snd)
    · exact ((contDiff_fst.fst.snd.mul contDiff_snd.exp).mul contDiff_fst.snd)
  intro p h z l hs
  have hb : window L l ≠ 0 := by
    intro he
    exact hs (by simp [switched,he])
  have hz : W (p.2 * exp l * z) ≠ 0 := by
    intro he
    exact hs (by simp [switched,he])
  have hl : |l| ≤ |L|+2 := by
    have := mt (window L).zero_of_le_dist hb
    rw [Real.dist_eq,sub_zero] at this
    exact (lt_of_not_ge this).le
  have hu : |p.2| * exp l * |z| ≤ C := by
    obtain ⟨hu,hv⟩ := hc.support _ hz
    have : 0 < C := lt_of_lt_of_le zero_lt_one hc.size
    simpa [abs_mul, abs_of_pos (exp_pos l)] using
      (abs_of_pos ((inv_pos.mpr this).trans hu)).trans_le hv.le
  refine ⟨abs_le.mp (le_trans ?_ (le_max_right _ _)),
    abs_le.mp (hl.trans (le_max_left _ _))⟩
  have ht : 1 ≤ exp (|L|+2) * exp l := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith [(abs_le.mp hl).1]
  have hb' : 1 ≤ A * |p.2| := h.2.2
  calc
    |z| ≤ A * |p.2| * (exp (|L|+2)*exp l) * |z| :=
      le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hb' ht)
    _ = A * exp (|L|+2) * (|p.2| * exp l * |z|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

end Signals

end
end
end Axes
