module

public import ModularFractions.ModularProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The common parameters and the row sums (An), (Fr) -/

namespace Axes
open Finset PrimeVariance Real

@[expose] public section
noncomputable section

structure Shape where
  N : ℝ
  H : ℝ
  Z : ℝ
  one : 1 ≤ Z
  length : Z ≤ N
  height : Z ≤ H

def box (H : ℝ) : Finset ℤ := Icc ⌈-H⌉ ⌊H⌋

theorem mem_box {H : ℝ} {a : ℤ} : a ∈ box H ↔ |(a : ℝ)| ≤ H := by
  rw [box,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]

theorem Row.supported {H Z : ℝ} {b : ℤ → ℂ} (h : Row H Z b) :
    Supported (box H) b := fun i hi ↦ mem_box.mpr (h.support i hi).2

def dyad (N : ℝ) : Finset ℕ := Ioc ⌊N⌋₊ ⌊2*N⌋₊

theorem mem_dyad {N : ℝ} (h : 0 ≤ N) {n : ℕ} :
    n ∈ dyad N ↔ N < n ∧ (n : ℝ) ≤ 2*N := by
  rw [dyad, mem_Ioc, Nat.floor_lt h, Nat.le_floor_iff (by positivity)]

abbrev ArrayRows := ℕ → ℤ → ℂ

namespace Shape

variable (s : Shape)

theorem Zpos : 0 < s.Z := zero_lt_one.trans_le s.one
theorem Npos : 0 < s.N := s.Zpos.trans_le s.length
theorem Hpos : 0 < s.H := s.Zpos.trans_le s.height
theorem None : 1 ≤ s.N := s.one.trans s.length
theorem Hone : 1 ≤ s.H := s.one.trans s.height

def Rows (a : ArrayRows) : Prop := ∀ n ∈ dyad s.N, Row s.H s.Z (a n)

def theta (t : ℝ) := t*s.N/s.H

def freq (q : ℕ) (x : ℤ) (t : ℝ) := frequency q x (s.theta t)

def denominators (q r : ℕ) :=
  (dyad s.N).filter fun n ↦ r ∣ n ∧ n.Coprime q

def primitive (n : ℕ) := (box s.H).filter fun h ↦ h.natAbs.Coprime n

/-- The nonzero support restriction belongs to the row, before coprimality. -/
def term (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) :=
  wave (s.primitive n) (a n) (s.freq q x t n)

/-- Equation (An). -/
def Arow (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (n : ℕ) :=
  if n.Coprime q then s.term a q x t n else 0

/-- Equation (Fr), omitting the identically zero rows. -/
def F (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :=
  ∑ n ∈ s.denominators q r, s.term a q x t n

theorem F_eq (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) (r : ℕ) :
    s.F a q x t r = ∑ n ∈ dyad s.N with r ∣ n, s.Arow a q x t n := by
  simp only [F, Arow, denominators, ← sum_filter, filter_filter]

variable {s} {n q r : ℕ}

theorem mem_denominators :
    n ∈ s.denominators q r ↔ n ∈ dyad s.N ∧ r ∣ n ∧ n.Coprime q := mem_filter

theorem den_pos (hn : n ∈ dyad s.N) : 0 < n :=
  Nat.cast_pos.mp (s.Npos.trans ((mem_dyad s.Npos.le).mp hn).1)

theorem den_upper (hn : n ∈ dyad s.N) : (n : ℝ) ≤ 2*s.N :=
  ((mem_dyad s.Npos.le).mp hn).2

end Shape

/-- The polynomial-size assumptions in Lemma 5.1. No bound on the
size of the integer representative of x is needed. -/
structure Point (s : Shape) (Y A : ℝ) (q : ℕ) (x : ℤ) (t : ℝ) : Prop where
  scale : 2 ≤ Y
  exponent : 1 ≤ A
  size : s.N ≤ Y
  positive : 0 < q
  modulus : (q : ℝ) ≤ Y^A
  residue : ¬ (q : ℤ) ∣ x
  time : |t| ≤ Y^A

namespace Point
variable {s : Shape} {Y A t : ℝ} {q : ℕ} {x : ℤ}

theorem theta_le (h : Point s Y A q x t) : |s.theta t| ≤ Y^(A+1) := by
  have hp := s.Npos.trans_le h.size
  rw [Shape.theta,abs_div,abs_of_pos s.Hpos,abs_mul,abs_of_pos s.Npos,Real.rpow_add hp,rpow_one]
  exact (div_le_self (by have := s.Npos; positivity) s.Hone).trans
    (mul_le_mul h.time h.size s.Npos.le (by positivity))

theorem product_size (h : Point s Y A q x t) {n f : ℕ}
    (hn : n ∈ dyad s.N) (hf : 0 < f) (hd : f ∣ n) :
    |(productAt q x (s.theta t) f n : ℝ)| ≤ Y^(2*A+2) := by
  have hq := h.positive
  have hy : 1 ≤ Y := by linarith [h.scale]
  have hy0 := zero_lt_one.trans_le hy
  have hn' := Shape.den_pos hn
  have hu : (↑(n/f) : ℝ) ≤ 2*s.N := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans
    (Shape.den_upper hn)
  have he : |(productAt q x (s.theta t) f n : ℝ) + q*s.theta t| ≤ (q:ℝ) * Y^(A+1) := by
    rw [product_real hq hn' hf hd,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (q:ℝ) * (↑(n/f):ℝ)),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine le_trans (mul_le_mul hu (abs_sub_round _) (abs_nonneg _) (by have := s.Npos; positivity)) ?_
    exact (by linarith [h.size] : 2*s.N * (1/2) ≤ Y).trans
      (Real.self_le_rpow_of_one_le hy (by linarith [h.exponent]))
  have hf' : |(q:ℝ) * s.theta t| ≤ (q:ℝ) * Y^(A+1) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h.theta_le (Nat.cast_nonneg _)
  have ht := abs_sub (↑(productAt q x (s.theta t) f n) + (q:ℝ)*s.theta t) (q*s.theta t)
  rw [add_sub_cancel_right] at ht
  refine ht.trans ((add_le_add he hf').trans ?_)
  rw [← two_mul,show 2*A+2 = 1+(A+(A+1)) by ring, rpow_add hy0 1 (A+(A+1)), rpow_one,
    rpow_add hy0 A (A+1)]
  exact mul_le_mul h.scale (mul_le_mul_of_nonneg_right h.modulus (by positivity))
    (by positivity) hy0.le

end Point

end
end
end Axes
