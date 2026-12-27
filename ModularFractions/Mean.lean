module

public import ModularFractions.ListIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrating over moduli, nonzero residues, and the real parameter -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Average

variable {M : Average} {f g : ℕ → ℤ → ℝ → ℝ} {a : ArrayRows}
    {s : Shape} {k r : ℕ} {u : ℕ → ℤ → ℝ → ℂ}

def mean (M : Average) (f : ℕ → ℤ → ℝ → ℝ) :=
  ∑ q ∈ M.moduli, M.weight q * ∑ x ∈ residues q, ∫ t, f q x t ∂M.ν

def complexMean (M : Average) (u : ℕ → ℤ → ℝ → ℂ) :=
  ∑ q ∈ M.moduli, (M.weight q:ℂ) * ∑ x ∈ residues q, ∫ t, u q x t ∂M.ν

def Fits (M : Average) {E : Type*} [NormedAddCommGroup E] (f : ℕ → ℤ → ℝ → E) :=
  ∀ q ∈ M.moduli, ∀ x ∈ residues q, Integrable (f q x) M.ν

theorem mono (hf : M.Fits f) (hg : M.Fits g)
    (h : ∀ q ∈ M.moduli, ∀ x ∈ residues q, ∀ t, f q x t ≤ g q x t) :
    M.mean f ≤ M.mean g :=
  sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦
    integral_mono (hf q hq x hx) (hg q hq x hx) (h q hq x hx)) (M.nonneg q hq)

theorem nonnegative (h : ∀ q ∈ M.moduli, ∀ x ∈ residues q, ∀ t, 0 ≤ f q x t) :
    0 ≤ M.mean f :=
  sum_nonneg fun q hq ↦ mul_nonneg (M.nonneg q hq)
    (sum_nonneg fun x hx ↦ integral_nonneg (h q hq x hx))

theorem times (M : Average) (c : ℝ) (f : ℕ → ℤ → ℝ → ℝ) :
    M.mean (fun q x t ↦ c * f q x t) = c * M.mean f := by
  simp only [mean,integral_const_mul,← mul_sum]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem plus (hf : M.Fits f) (hg : M.Fits g) :
    M.mean (fun q x t ↦ f q x t + g q x t) = M.mean f + M.mean g := by
  unfold mean
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q hq ↦ by
    rw [← mul_add,← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun x hx ↦ integral_add (hf q hq x hx) (hg q hq x hx))

theorem moment (M : Average) (s : Shape) (a : ArrayRows) (r k : ℕ) :
    s.moment M a r k = M.mean (fun q x t ↦ ‖s.F a q x t r‖^k) := by
  unfold Shape.moment mean
  exact sum_congr rfl fun q _ ↦ congrArg _ (integral_finsetSum _
    fun x _ ↦ s.int_power a r k q x M.ν)

theorem Fits.power (M : Average) (s : Shape) (a : ArrayRows) (r k : ℕ) :
    M.Fits (fun q x t ↦ ‖s.F a q x t r‖^k) :=
  fun q _ x _ ↦ s.int_power a r k q x M.ν

theorem Fits.plus (hf : M.Fits f) (hg : M.Fits g) :
    M.Fits (fun q x t ↦ f q x t + g q x t) :=
  fun q hq x hx ↦ (hf q hq x hx).add (hg q hq x hx)

theorem Fits.times (hf : M.Fits f) (c : ℝ) :
    M.Fits (fun q x t ↦ c * f q x t) :=
  fun q hq x hx ↦ (hf q hq x hx).const_mul c

theorem Fits.finite {ι : Type*} (I : Finset ι) {F : ι → ℕ → ℤ → ℝ → ℝ}
    (h : ∀ i ∈ I, M.Fits (F i)) : M.Fits (fun q x t ↦ ∑ i ∈ I, F i q x t) :=
  fun q hq x hx ↦ integrable_finsetSum I fun i hi ↦ h i hi q hq x hx

theorem finite_sum {ι : Type*} (I : Finset ι) {F : ι → ℕ → ℤ → ℝ → ℝ}
    (h : ∀ i ∈ I, M.Fits (F i)) :
    M.mean (fun q x t ↦ ∑ i ∈ I, F i q x t) = ∑ i ∈ I, M.mean (F i) := by
  unfold mean
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [← mul_sum,sum_comm (s := I)]
  exact congrArg _ (sum_congr rfl fun x hx ↦
    integral_finsetSum I fun i hi ↦ h i hi q hq x hx)

theorem gap (hf : M.Fits f) (hu : M.Fits u) (hg : M.Fits g)
    (h : ∀ q ∈ M.moduli, ∀ x ∈ residues q, ∀ t,
      ‖(f q x t : ℂ) - u q x t‖ ≤ g q x t) :
    M.mean f ≤ ‖M.complexMean u‖ + M.mean g := by
  have he : ‖(M.mean f:ℂ) - M.complexMean u‖ ≤ M.mean g := by
    simp only [mean,complexMean,Complex.ofReal_sum,Complex.ofReal_mul,← sum_sub_distrib,
      ← mul_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq ↦ ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (M.nonneg q hq)]
    apply mul_le_mul_of_nonneg_left _ (M.nonneg q hq)
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
    have hv : Integrable (fun t ↦ (f q x t:ℂ)) M.ν := (hf q hq x hx).ofReal
    rw [← integral_complex_ofReal,← integral_sub hv (hu q hq x hx)]
    exact norm_integral_le_of_norm_le (hg q hq x hx) (ae_of_all _ (h q hq x hx))
  have hl := norm_le_norm_sub_add (M.mean f : ℂ) (M.complexMean u)
  rw [Complex.norm_real,Real.norm_eq_abs] at hl
  exact (le_abs_self _).trans (hl.trans ((add_le_add_left he _).trans_eq (add_comm _ _)))

end Average

end
end
end Axes
