module

public import ModularFractions.ProductReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact accounting for the scalar multipliers from the pairwise restrictions -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j : ℕ} {s : Shape} {b : Fin (2*k) → ArrayRows}
    {a : ArrayRows} {f : Fin (2*k) → ℕ → ℂ} {q : ℕ} {x : ℤ}
    {M C D d T S Q c B ε R Y w u : ℝ} {L : Finset ℕ}

def normalize (C : ℝ) (f : Fin j → ℕ → ℂ) := fun i n ↦ f i n / C

theorem normalize_le {f : Fin j → ℕ → ℂ} (hC : 0 < C) (hf : ∀ i, ∀ n ∈ dyad s.N,
    ‖f i n‖ ≤ C) (i : Fin j) (n : ℕ) (hn : n ∈ dyad s.N) :
    ‖normalize C f i n‖ ≤ 1 := by
  rw [normalize,norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le,div_le_one hC]
  exact hf i n hn

theorem factor_norm (s : Shape) (b : Fin j → ArrayRows) (f : Fin j → ℕ → ℂ)
    (q : ℕ) (x : ℤ) (t w : ℝ) (hC : 0 < C) :
    ‖s.factors b f q x t w‖ = C^j * ‖s.factors b (normalize C f) q x t w‖ := by
  have he (i : Fin j) :
      twist (b i) (s.twisted (f i) w) =
        twist (twist (b i) (s.twisted (normalize C f i) w)) (fun _ ↦ C) := by
    funext n h
    simp only [twist,twisted,normalize]
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC.ne')]
  have hf (i : Fin j) : s.F (twist (b i) (s.twisted (f i) w)) q x t 1 =
      (C:ℂ) * s.F (twist (b i) (s.twisted (normalize C f i) w)) q x t 1 := by
    rw [he i,F_const]
  simp only [factors,hf,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg hC.le]

theorem block_norm (s : Shape) (b : Fin j → ArrayRows) (f : Fin j → ℕ → ℂ)
    (L : Finset ℕ) (S w : ℝ) (k : ℕ) (hC : 0 < C) :
    s.blockNorm b f L S w k = C^j * s.blockNorm b (normalize C f) L S w k := by
  have he (q : ℕ) (x : ℤ) : s.sliceNorm b f q x S w k =
      C^j * s.sliceNorm b (normalize C f) q x S w k := by
    rw [sliceNorm,sliceNorm,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only
      rw [s.factor_norm b f q x _ w hC,mul_left_comm])
  simp only [blockNorm,he,← mul_sum, mul_div_assoc]

theorem normalized_product (hb : ∀ i, s.Rows (b i)) (hC : 0 < C)
    (hf : ∀ i, ∀ n ∈ dyad s.N, ‖f i n‖ ≤ C) (hk : 0 < k) (w : ℝ)
    (h : ∀ q ∈ L, ∀ x ∈ residues q, ∀ a, s.Rows a →
      ∀ u, ‖s.F a q x (S*u) 1‖ ≤ B * (1+|u|))
    (hl : ∀ a, s.Rows a → s.energy a L S (k-1) ≤ R) :
    s.blockNorm b f L S w 6 ≤ C^(2*k) * (B^2 * ((2*k:ℕ)*R)) := by
  rw [s.block_norm b f L S w 6 hC]
  exact mul_le_mul_of_nonneg_left (block_power hb (normalize_le hC hf) hk w h hl)
    (by positivity)

end Shape

end
end
end Axes
