module

public import ModularFractions.ListCut
public import ModularFractions.Decoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the modular, real and logarithmic phases row by row -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {a : ArrayRows} {n : ℕ}
    {b : Fin k → ArrayRows} {q : ℕ} {x : ℤ} {t w : ℝ}

def unitAt (q : ℕ) (n : ℕ) : ℂ := if n.Coprime q then 1 else 0

def modular (q : ℕ) (x : ℤ) (p : Fin k → ℕ × ℤ) :=
  if (denProduct p).Coprime q then phase (x * (inverseSum p q / (q:ℝ))) else 0

theorem unit_product (p : Fin k → ℕ × ℤ) (q : ℕ) :
    (∏ i, unitAt q (p i).1) = if (denProduct p).Coprime q then 1 else 0 := by
  by_cases hu : ∀ i, (p i).1.Coprime q
  · have hh : (denProduct p).Coprime q := Nat.coprime_prod_left_iff.mpr fun i _ ↦ hu i
    rw [ite_eq_left hh]
    exact prod_eq_one fun i _ ↦ ite_eq_left (hu i)
  · have hh : ¬ (denProduct p).Coprime q := by
      simpa only [denProduct,Nat.coprime_prod_left_iff,mem_univ,forall_const] using hu
    obtain ⟨i,hi⟩ := not_forall.mp hu
    rw [ite_eq_right hh]
    exact prod_eq_zero (mem_univ i) (by simp [unitAt,hi])

theorem freq_eq (s : Shape) (p : Fin k → ℕ × ℤ) (q : ℕ) (x : ℤ) (t : ℝ) :
    (∑ i, (p i).2 * s.freq q x t (p i).1) =
      x * (inverseSum p q / (q:ℝ)) + t*s.y p := by
  simp only [inverseSum,Int.cast_sum,Int.cast_mul,sum_div,mul_sum,y,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold freq frequency theta value
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem multiplicative_phase (s : Shape) (p : Fin k → ℕ × ℤ) (q : ℕ) (x : ℤ) (t : ℝ) :
    (∏ i, unitAt q (p i).1 * phase ((p i).2 * s.freq q x t (p i).1)) =
      modular q x p * phase (t*s.y p) := by
  rw [prod_mul_distrib,unit_product,← phase_finset,freq_eq,phase_add,modular]
  split <;> simp

def twist (a : ArrayRows) (f : ℕ → ℂ) : ArrayRows := fun n i ↦ f n * a n i

theorem term_active (s : Shape) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) :
    s.term a q x t n = ∑ i ∈ box s.H, active a (n,i) * phase (i*s.freq q x t n) := by
  simp only [term,wave,primitive,sum_filter,active,ite_mul,zero_mul]

def letter (s : Shape) (a : ArrayRows) (f : ℕ → ℂ) (q : ℕ) (x : ℤ) (t : ℝ)
    (p : ℕ × ℤ) :=
  f p.1 * active a p * (unitAt q p.1 * phase (p.2 * s.freq q x t p.1))

theorem Rows.row_expansion (h : s.Rows a) (hn : n ∈ dyad s.N)
    (f : ℕ → ℂ) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.Arow (twist a f) q x t n =
      ∑ i ∈ s.hull a n, s.letter a f q x t (n,i) := by
  have he : s.Arow (twist a f) q x t n =
      ∑ i ∈ box s.H, s.letter a f q x t (n,i) := by
    by_cases hc : n.Coprime q
    · rw [Arow, ite_eq_left hc,term_active]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [letter,active,twist,unitAt,ite_eq_left hc,one_mul]
      split <;> simp
    · simp [Arow, hc, letter, unitAt]
  rw [he]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro i _ hi
  have hh : a n i = 0 := Classical.byContradiction fun hx ↦ hi (h.hull_mem hn hx)
  simp [letter,active,hh]

theorem Rows.first_power (h : s.Rows a) (f : ℕ → ℂ) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.F (twist a f) q x t 1 = ∑ p ∈ s.choices (s.hull a), s.letter a f q x t p := by
  rw [sum_choices,F_eq]
  simp only [one_dvd,filter_true]
  exact sum_congr rfl fun _ hn ↦ h.row_expansion hn _ _ _ _

theorem power_expansion (hb : ∀ i, s.Rows (b i)) (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ)
    (t : ℝ) :
    (∏ i, s.F (twist (b i) (f i)) q x t 1) =
      ∑ p ∈ s.lists (s.hulls b),
        (∏ i, f i (p i).1) * rowsWeight b p * (modular q x p * phase (t*s.y p)) := by
  simp_rw [fun i ↦ (hb i).first_power (f i) q x t]
  rw [prod_univ_sum (κ := fun _ : Fin k ↦ ℕ × ℤ)
    (fun i ↦ s.choices (s.hull (b i))) (fun i ↦ s.letter (b i) (f i) q x t)]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [letter, prod_mul_distrib,rowsWeight]
  rw [← multiplicative_phase,prod_mul_distrib]

def twisted (s : Shape) (f : ℕ → ℂ) (w : ℝ) (n : ℕ) := f n * phase (w * log (n/s.N))

theorem log_expansion (hb : ∀ i, s.Rows (b i)) (f : Fin k → ℕ → ℂ) (q : ℕ) (x : ℤ)
    (t w : ℝ) :
    (∏ i, s.F (twist (b i) (s.twisted (f i) w)) q x t 1) =
      ∑ p ∈ s.lists (s.hulls b),
        (∏ i, f i (p i).1) * (rowsWeight b p * modular q x p) *
          (phase (w*s.logProduct p) * phase (t*s.y p)) := by
  rw [power_expansion hb]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [(range_of_list hp).log_rows, mul_sum, phase_finset]
  simp only [twisted,prod_mul_distrib]
  ring

end Shape

end
end
end Axes
