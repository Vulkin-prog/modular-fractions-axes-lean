module

public import ModularFractions.ShiftError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The arithmetic progression as an exact translated lattice count -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def progression (q d r : ℕ) (y : ℝ) :=
  (base (y/d)).filter fun i ↦ d*i ≡ r [MOD q]

def remainder (q d r : ℕ) (y : ℝ) : ℝ :=
  if d.Coprime q then (progression q d r y).card - y/(q*(d:ℝ)) else 0

theorem mem_progression (hy : 0 ≤ y) :
    i ∈ progression q d r y ↔
      (0 < (i:ℝ) ∧ (i:ℝ) ≤ y/d) ∧ d*i ≡ r [MOD q] := by
  rw [progression,mem_filter,mem_base (by positivity)]

theorem progression_mod (hd : d.Coprime q)
    (ht : (d:ℤ)*t ≡ r [ZMOD q]) :
    d*i ≡ r [MOD q] ↔ t ≡ i [ZMOD q] := by
  rw [← Int.natCast_modEq_iff,Nat.cast_mul]
  constructor
  · intro h
    have hc := (ht.trans h.symm).dvd
    rw [← mul_sub] at hc
    have hg : IsCoprime (q:ℤ) (d:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact hd.symm
    exact Int.modEq_iff_dvd.mpr (hg.dvd_of_dvd_mul_left hc)
  exact fun h ↦ (h.symm.mul_left (d:ℤ)).trans ht

theorem shift_range (hq : 0 < q) (t s : ℤ) (Y : ℝ) :
    s ∈ shifts ((t:ℝ)/q) (Y/q) ↔
      0 < (↑(t+q*s):ℝ) ∧ (↑(t+q*s):ℝ) ≤ Y := by
  rw [mem_shifts]
  push_cast
  have he : (t:ℝ)/q + s = (t + (q:ℝ)*s) / q := by field_simp
  rw [he,div_pos_iff_of_pos_right (by positivity),div_le_div_iff_of_pos_right (by positivity)]

theorem count_progression (hq : 0 < q) (hd : d.Coprime q)
    (ht : (d:ℤ)*t ≡ r [ZMOD q]) (hy : 0 ≤ y) :
    count ((t:ℝ)/q) (y/d/q) = ((progression q d r y).card:ℝ) := by
  unfold count
  congr 1
  have hi (s : ℤ) (hs : s ∈ shifts ((t:ℝ)/q) (y/d/q)) :
      ((t+q*s).toNat:ℤ) = t+q*s := by
    have hp := ((shift_range hq _ _ _).mp hs).1
    exact Int.toNat_of_nonneg (by exact_mod_cast hp.le)
  refine card_bij (fun s _ ↦ (t+q*s).toNat) ?_ ?_ ?_
  · intro s hs
    rw [mem_progression hy,progression_mod hd ht,hi s hs,← Int.cast_natCast,hi s hs]
    exact ⟨(shift_range hq _ _ _).mp hs,Int.modEq_iff_dvd.mpr ⟨s,by ring⟩⟩
  · intro i hi' j hj he
    have e := congrArg (fun n : ℕ ↦ (n:ℤ)) he
    rw [hi i hi',hi j hj] at e
    exact mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0) (add_left_cancel e)
  intro i hi'
  rw [mem_progression hy,progression_mod hd ht] at hi'
  obtain ⟨s,hs⟩ := hi'.2.dvd
  have he : t+q*s = (i:ℤ) := by omega
  refine ⟨s, (shift_range hq _ _ _).mpr ?_,by rw [he,Int.toNat_natCast]⟩
  rw [he,Int.cast_natCast]
  exact hi'.1

def label (q r m : ℕ) := changeX q m 1 r

theorem label_spec (hm : m.Coprime q) (r : ℕ) :
    label q r m * m ≡ r [ZMOD q] := by
  simpa only [label,Nat.cast_one,mul_one] using changeX_spec hm 1 r

theorem label_lift (hm : m.Coprime q) (hn : n.Coprime q) (r : ℕ) :
    (↑(m*n):ℤ)*(label q r m*n.gcdA q) ≡ r [ZMOD q] := by
  rw [Nat.cast_mul,show (m:ℤ)*n*(label q r m*n.gcdA q) =
    label q r m * m * ((n:ℤ)*n.gcdA q) by ring]
  simpa only [mul_one] using (label_spec hm r).mul (bezout_one hn)

theorem remainder_eq (hq : 0 < q) (hm : m.Coprime q) (hn : n.Coprime q)
    (hy : 0 ≤ y) (r : ℕ) :
    remainder q (m*n) r y = count (frac q (label q r m) n) (y/(q*(m:ℝ))/n) - y/(q*(m:ℝ))/n := by
  have hd := Nat.coprime_mul_iff_left.mpr ⟨hm,hn⟩
  have he := count_progression hq hd (label_lift hm hn r) hy
  rw [Int.cast_mul,show y/↑(m*n)/q = y/(q*(m:ℝ))/n by
    rw [Nat.cast_mul,div_div,div_div]; congr 1; ring] at he
  rw [remainder,ite_eq_left hd,frac,he,Nat.cast_mul,div_div,mul_assoc (q:ℝ)]

end Bilinear

end
end
end Axes
