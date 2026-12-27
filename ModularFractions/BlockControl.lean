module

public import ModularFractions.BlockIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to the positive integral (product), including both signs and the last dyadic block -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {b : Fin k → ArrayRows}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {M C D d T S Q c B : ℝ}
    {f : Fin k → ℕ → ℂ}
    {q : ℕ} {x : ℤ} {j : ℕ} {L : Finset ℕ} {d' : ℕ → ℝ}

theorem control_dyad (hp : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W)
    (hk : 0 < k) (hm : 1 ≤ M) (hj : 2 ≤ j) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (b : Fin k → ArrayRows), (∀ i, s.Rows (b i)) →
      ∀ (f : Fin k → ℕ → ℂ) (Q T D R : ℝ), Block M D (s.switchScale k Q) T →
      ∀ L ⊆ dyad D, (∀ w, s.blockNorm b f L (time D (s.switchScale k Q)) w j ≤ R) →
        ‖∑ q ∈ L, s.signedSum b f Φ T W Q q‖ ≤ B * R := by
  have ha : 0 ≤ 2*M := by linarith
  obtain ⟨B,hB,hg⟩ := speed hp hw hc ha (k*log 2) j
  have hm' := decayMass_nn j
  refine ⟨2*(B*decayMass j), by positivity, ?_⟩
  intro s b hb f Q T D R ht L hL hx
  have he (d' : ℕ → ℝ) (hd : ∀ q, |d' q| = q) :
      ‖s.halfBlock b f Φ T W Q d' L‖ ≤ B * decayMass j * R := by
    have hr (q : ℕ) (hq : q ∈ L) :
        parameters T (time D (s.switchScale k Q)) (s.switchScale k Q) (d' q) ∈ ranges (2*M) := by
      obtain ⟨hu,hv⟩ := (mem_dyad ht.lower.le).mp (hL hq)
      exact ht.valid (by rw [hd]; exact hu.le) (by rw [hd]; exact hv)
    exact single_sign hb hk hp hw hc ha (Block.pos _ _) hr hj hB
      (fun q hq ↦ hg _ _ _ _ (hr q hq)) hx
  rw [both_eq]
  exact (norm_add_le _ _).trans ((add_le_add (he _ (fun q ↦ abs_of_nonneg (Nat.cast_nonneg _)))
    (he _ (fun q ↦ by simp))).trans_eq (by ring))

theorem moduli_top (s : Shape) (k : ℕ) (C c Q T : ℝ) {q : ℕ} (h : q ∈ s.moduli k C c Q T) :
    0 < q ∧ q ≤ ⌊extent k C c * (s.switchScale k Q/T)⌋₊ := mem_Icc.mp h

def ProductEstimate (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Q T R M : ℝ) (j : ℕ) :=
  ∀ D, 1/2 ≤ D → Block M D (s.switchScale k Q) T →
    ∀ L ⊆ dyad D, ∀ w, s.blockNorm b f L (time D (s.switchScale k Q)) w j ≤ R

def modulusCount (s : Shape) (k : ℕ) (C c Q T : ℝ) :=
  (Nat.clog 2 ⌊extent k C c * (s.switchScale k Q/T)⌋₊+1:ℝ)

/-- The only analytic task left in the separated contribution is an upper
bound for blockNorm of products of unrestricted sums. The bound is required
uniformly in the scalar row multipliers, each at most a fixed power of τ. -/
theorem Profile.to_product (h : Profile Φ M c) (hp : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ W) (hc : Cutoff C W) (hk : 0 < k) (hj : 2 ≤ j) :
    ∃ B, 0 ≤ B ∧ ∀ (s : Shape) (b : Fin (2*k) → ArrayRows), (∀ i, s.Rows (b i)) →
      ∀ Q T R, 0 < Q → 1 ≤ T → 0 ≤ R →
      (∀ f : Fin (2*k) → ℕ → ℂ, (∀ i n, 0 < n → ‖f i n‖ ≤ tau n ^ (2*k-1)) →
        s.ProductEstimate b f Q T R (extent (2*k) C c) j) →
      ‖s.switchedPart b Φ T C W Q‖ ≤ s.modulusCount (2*k) C c Q T * (B * R) := by
  obtain ⟨B,hB,hu⟩ := control_dyad hp hw hc (show 0 < 2*k by omega)
    (extent_one _ hc.size h.size) hj
  refine ⟨B,hB,?_⟩
  intro s b hb Q T R hq ht hR htest
  refine h.free_moduli hk hq (zero_lt_one.trans_le ht) hc s b ?_
  intro f hf
  let U := s.moduli (2*k) C c Q T
  have hn := fun q (hs : q ∈ U) ↦ s.moduli_top (2*k) C c Q T hs
  refine dyadic_bound (fun q hh ↦ (hn q hh).2) _ (mul_nonneg hB hR) ?_
  intro i hi
  have hi' := slices_sub (U := U) (fun q hh ↦ (hn q hh).1) i
  obtain ⟨q,hq'⟩ := hi
  have hd := ((mem_dyad (indexScale_pos i).le).mp (hi' hq')).1
  have hblock := s.block_of_segment (2*k) hq ht hc.size h.size (indexScale_pos i)
    hd.le (mem_filter.mp hq').1
  exact hu s b hb f Q T _ R hblock _ hi'
    (htest f hf _ (indexScale_lower i) hblock _ hi')

end Shape

end
end
end Axes
