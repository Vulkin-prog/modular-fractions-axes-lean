module

public import ModularFractions.ProductPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the separated positive product to the preceding moment -/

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

def singlePower (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (S : ℝ) (k : ℕ) :=
  ∫ u, decay 4 u * ‖s.F a q x (S*u) 1‖^(2*k)

def energy (s : Shape) (a : ArrayRows) (L : Finset ℕ) (S : ℝ) (k : ℕ) :=
  ∑ q ∈ L, (∑ x ∈ residues q, s.singlePower a q x S k) / q

theorem singlePower_nn (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (S : ℝ) (k : ℕ) :
    0 ≤ s.singlePower a q x S k :=
  integral_nonneg fun u ↦ mul_nonneg (decay_pos _ _).le (by positivity)

def changed (s : Shape) (b : Fin j → ArrayRows) (f : Fin j → ℕ → ℂ) (w : ℝ) (i : Fin j) :=
  twist (b i) (s.twisted (f i) w)

theorem rows_changed {b : Fin j → ArrayRows} {f : Fin j → ℕ → ℂ}
    (hb : ∀ i, s.Rows (b i)) (hf : ∀ i, ∀ n ∈ dyad s.N, ‖f i n‖ ≤ 1) (w : ℝ) (i : Fin j) :
    s.Rows (s.changed b f w i) := by
  apply (hb i).twist_rows
  intro n hn
  rw [twisted,norm_mul,phase_norm,mul_one]
  exact hf i n hn

theorem slice_power (s : Shape) (b : Fin (2*k) → ArrayRows) (f : Fin (2*k) → ℕ → ℂ)
    (hk : 0 < k)
    (h : ∀ i u, ‖s.F (s.changed b f w i) q x (S*u) 1‖ ≤ B * (1+|u|)) :
    s.sliceNorm b f q x S w 6 ≤
      B^2 * ∑ i, s.singlePower (s.changed b f w i) q x S (k-1) := by
  have he (i : Fin (2*k)) (_ : i ∈ univ) :=
    s.power_integrable (s.changed b f w i) q x S (2*(k-1)) (by decide : 2 ≤ 4)
  simp only [singlePower, ← integral_finsetSum _ he, ← integral_const_mul]
  exact integral_mono (s.slice_norm_int b f q x S w (by decide))
    ((integrable_finsetSum _ he).const_mul _) fun u ↦
      weighted_product hk _ 4 u B (fun i ↦ h i u)

theorem power_interchange (s : Shape) (b : Fin j → ArrayRows) (S : ℝ)
    (L : Finset ℕ) (k : ℕ) (C : ℝ) :
    (∑ q ∈ L, (∑ x ∈ residues q, C * ∑ i, s.singlePower (b i) q x S k) / q) =
      C * ∑ i, s.energy (b i) L S k := by
  unfold energy
  simp only [← mul_sum, mul_div_assoc]
  simp_rw [sum_comm (s := residues _) (t := univ),sum_div]
  rw [sum_comm (s := L)]

theorem block_power (hb : ∀ i, s.Rows (b i)) (hf : ∀ i, ∀ n ∈ dyad s.N, ‖f i n‖ ≤ 1)
    (hk : 0 < k) (w : ℝ)
    (h : ∀ q ∈ L, ∀ x ∈ residues q, ∀ a, s.Rows a →
      ∀ u, ‖s.F a q x (S*u) 1‖ ≤ B * (1+|u|))
    (hl : ∀ a, s.Rows a → s.energy a L S (k-1) ≤ R) :
    s.blockNorm b f L S w 6 ≤ B^2 * ((2*k:ℕ)*R) := by
  have ha := rows_changed hb hf w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (∑ i, s.energy (s.changed b f w i) L S (k-1)) ≤ ((2*k:ℕ):ℝ)*R from ?_)
    (sq_nonneg B))
  · rw [← s.power_interchange]
    refine sum_le_sum fun q hq ↦ div_le_div_of_nonneg_right
      (sum_le_sum fun x hx ↦ ?_) (Nat.cast_nonneg _)
    exact s.slice_power b f hk fun i ↦ h q hq x hx _ (ha i)
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ ↦ hl _ (ha i)

end Shape

end
end
end Axes
