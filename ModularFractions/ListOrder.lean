module

public import ModularFractions.SwitchedLists
public import ModularFractions.MomentSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One common summation range with the character residue kept nonzero -/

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

def single (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q d : ℝ) (q : ℕ) (x : ℤ)
    (p : Fin k → ℕ × ℤ) :=
  combined b f q x p * (Φ (-T*s.y p) * W ((topSum p:ℝ)/Q/d))

def unsigned (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (q : ℕ)
    (p : Fin k → ℕ × ℤ) :=
  (∑ x ∈ residues q, (s.single b f Φ T W Q q q x p +
    s.single b f Φ T W Q (-q) q x p)) / (q:ℂ)

theorem unsigned_eq (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (q : ℕ)
    (p : Fin k → ℕ × ℤ) :
    s.unsigned b f Φ T W Q q p =
      (∏ i, f i (p i).1) * (rowsWeight b p * Φ (-T*s.y p)) *
        (((W ((topSum p:ℝ)/Q/q):ℂ) + W ((topSum p:ℝ)/Q/(-q:ℝ))) *
          (if (denProduct p).Coprime q then nonzeroMean p q else 0)) := by
  simp only [unsigned,single,combined,sum_add_distrib,← sum_mul,← mul_sum,← modular_sum]
  ring

def moduli (s : Shape) (k : ℕ) (C c Q T : ℝ) :=
  segment (extent k C c) (s.switchScale k Q/T)

theorem Profile.expand (h : Profile Φ M c)
    (hp : s.DenRange p) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T) (hw : Cutoff C W)
    (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ) :
    (∏ i, f i (p i).1) * (rowsWeight b p * Φ (-T*s.y p) * shiftedSum C W Q p) =
      ∑ q ∈ s.moduli k C c Q T, s.unsigned b f Φ T W Q q p := by
  simp_rw [unsigned_eq]
  by_cases hu : Φ (-T*s.y p) = 0
  · simp only [hu,mul_zero,zero_mul,sum_const_zero]
  have hr := h.reach _ hu
  rw [abs_mul,abs_neg,abs_of_pos ht,← le_div_iff₀' ht] at hr
  rw [hp.both_signs hk hq hw hr,← mul_assoc, mul_sum]
  rfl

def singleSum (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q d : ℝ) (q : ℕ) (x : ℤ) :=
  ∑ p ∈ s.lists (s.hulls b), s.single b f Φ T W Q d q x p

def signedSum (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (q : ℕ) :=
  (∑ x ∈ residues q, (s.singleSum b f Φ T W Q q q x +
    s.singleSum b f Φ T W Q (-q) q x)) / (q:ℂ)

theorem signedSum_eq (s : Shape) (b : Fin k → ArrayRows) (f : Fin k → ℕ → ℂ)
    (Φ : ℝ → ℂ) (T : ℝ) (W : ℝ → ℝ) (Q : ℝ) (q : ℕ) :
    s.signedSum b f Φ T W Q q =
      ∑ p ∈ s.lists (s.hulls b), s.unsigned b f Φ T W Q q p := by
  simp only [signedSum, singleSum, unsigned, ← sum_add_distrib,← sum_div]
  rw [sum_comm]

theorem Profile.reorder (h : Profile Φ M c) (hk : 0 < k) (hq : 0 < Q)
    (ht : 0 < T) (hw : Cutoff C W) (s : Shape) (b : Fin k → ArrayRows)
    (f : Fin k → ℕ → ℂ) :
    (∑ p ∈ s.lists (s.hulls b), (∏ i, f i (p i).1) *
      (rowsWeight b p * Φ (-T*s.y p) * shiftedSum C W Q p)) =
      ∑ q ∈ s.moduli k C c Q T, s.signedSum b f Φ T W Q q := by
  simp_rw [signedSum_eq]
  rw [sum_comm (s := s.moduli _ _ _ _ _)]
  exact sum_congr rfl fun _ hp ↦ h.expand (range_of_list hp) hk hq ht hw b f

/-- All arithmetic constraints are now inside the separate rows of the product. -/
theorem Profile.free_moduli (h : Profile Φ M c) (hk : 0 < k) (hq : 0 < Q) (ht : 0 < T)
    (hw : Cutoff C W) (s : Shape) (b : Fin (2*k) → ArrayRows)
    (htest : ∀ f : Fin (2*k) → ℕ → ℂ, (∀ i n, 0 < n → ‖f i n‖ ≤ tau n ^ (2*k-1)) →
      ‖∑ q ∈ s.moduli (2*k) C c Q T, s.signedSum b f Φ T W Q q‖ ≤ B) :
    ‖s.switchedPart b Φ T C W Q‖ ≤ B := by
  let L := ⌊2*s.N⌋₊+1
  let n (p : Fin (2*k) → ℕ × ℤ) := fun i ↦ (p i).1
  have hn : ∀ p ∈ s.lists (s.hulls b), ∀ i, 0 < n p i :=
    fun p hp i ↦ den_pos ((range_of_list hp) i)
  have hu : ∀ p ∈ s.lists (s.hulls b), ∀ i, n p i < L :=
    fun p hp i ↦ Nat.lt_succ_of_le (mem_Ioc.mp ((range_of_list hp) i)).2
  simp only [switchedPart,pairWeight,ite_mul,zero_mul,← sum_filter]
  refine remove_pairs (M := L) (Nat.succ_pos _) hn hu ?_
  intro f hf
  rw [h.reorder (by omega) hq ht hw]
  exact htest f (by simpa only [Fintype.card_fin] using hf)

end Shape

end
end
end Axes
