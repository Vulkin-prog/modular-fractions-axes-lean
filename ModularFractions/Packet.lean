module

public import ModularFractions.SlabLayers
public import ModularFractions.ProductNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lower moment as a single nonnegative continuous function -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {a : ArrayRows} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

def packet (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) (t : ℝ) :=
  ∑ q ∈ L, s.residueSum a 1 (2*k) q t / q

def onBox (s : Shape) (a : ArrayRows) (Q T : ℝ) (k : ℕ) :=
  ∫ u in slab 1, s.packet a (dyad Q) k (T*u)

theorem packet_nn (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) (t : ℝ) :
    0 ≤ s.packet a L k t :=
  sum_nonneg fun q _ ↦ div_nonneg (s.residueSum_nonneg a 1 (2*k) q t) (Nat.cast_nonneg _)

theorem packet_cont (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) :
    Continuous (s.packet a L k) := by
  unfold packet residueSum
  exact continuous_finsetSum _ fun q _ ↦ (continuous_finsetSum _ fun x _ ↦
    (s.continuous_F a 1 q x).norm.pow _).div_const _

theorem packet_scale (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) (S u : ℝ) :
    decay 4 u * s.packet a L k (S*u) =
    ∑ q ∈ L, (∑ x ∈ residues q, decay 4 u * ‖s.F a q x (S*u) 1‖^(2*k)) / q := by
  simp only [packet,residueSum,mul_sum,← mul_div_assoc]

theorem packet_row (s : Shape) (a : ArrayRows) (q : ℕ) (k : ℕ) (S : ℝ) :
    Integrable fun u ↦ (∑ x ∈ residues q, decay 4 u * ‖s.F a q x (S*u) 1‖^(2*k)) / q :=
  (integrable_finsetSum _ fun x _ ↦
    s.power_integrable a q x S (2*k) (by decide : 2 ≤ 4)).div_const _

theorem packet_int (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) (S : ℝ) :
    Integrable fun u ↦ decay 4 u * s.packet a L k (S*u) := by
  simp only [packet_scale]
  exact integrable_finsetSum _ fun q _ ↦ s.packet_row a q k S

theorem as_packet (s : Shape) (a : ArrayRows) (L : Finset ℕ) (k : ℕ) (S : ℝ) :
    s.energy a L S k = ∫ u, decay 4 u * s.packet a L k (S*u) := by
  simp only [packet_scale]
  rw [energy,integral_finsetSum _ (fun q _ ↦ s.packet_row a q k S)]
  apply sum_congr rfl
  intro q _
  rw [integral_div,integral_finsetSum _ (fun x _ ↦
    s.power_integrable a q x S (2*k) (by decide : 2 ≤ 4))]
  rfl

theorem energy_subset (s : Shape) (a : ArrayRows) (S : ℝ) (k : ℕ)
    {G : Finset ℕ} (h : L ⊆ G) : s.energy a L S k ≤ s.energy a G S k :=
  sum_le_sum_of_subset_of_nonneg h fun q _ _ ↦
    div_nonneg (sum_nonneg fun x _ ↦ s.singlePower_nn a q x S k) (Nat.cast_nonneg _)

end Shape

end
end
end Axes
