module

public import ModularFractions.Geometric
public import ModularFractions.ProductGrid
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The nearest integer and the nonzero product of §5

An extended Euclidean coefficient represents the modular inverse.
All congruence arguments use divisibility, including for nonunits x.
-/

namespace Axes
open Finset Real

@[expose] public section
noncomputable section

/-- The parameter `θ` will be `t*N/H`. -/
def frequency (q : ℕ) (x : ℤ) (θ : ℝ) (n : ℕ) : ℝ :=
  (x : ℝ) * n.gcdA q / q + θ / n

def productAt (q : ℕ) (x : ℤ) (θ : ℝ) (f n : ℕ) : ℤ :=
  n * x * n.gcdA q - (q : ℤ) * (↑(n / f) : ℤ) * round (f * frequency q x θ n)

def stripCoord (q : ℕ) (x : ℤ) (θ : ℝ) (f u n : ℕ) : ℝ :=
  ((productAt q x θ f n : ℝ) + q * θ) / (q * (u : ℝ))

variable {q f u m n : ℕ} {x : ℤ} {θ : ℝ}

theorem product_congruent (hn : n.Coprime q) (x : ℤ) (θ : ℝ) (f : ℕ) :
    (q : ℤ) ∣ productAt q x θ f n - x := by
  have he := Nat.gcd_eq_gcd_ab n q
  rw [hn.gcd_eq_one, Nat.cast_one] at he
  refine ⟨-(n.gcdB q * x + ↑(n/f) * round (f * frequency q x θ n)), ?_⟩
  unfold productAt
  linarith only [congrArg (fun z : ℤ ↦ z*x) he]

theorem product_nonzero (hn : n.Coprime q) (hx : ¬ (q : ℤ) ∣ x) (θ : ℝ) (f : ℕ) :
    productAt q x θ f n ≠ 0 := by
  intro h
  have he := product_congruent hn x θ f
  rw [h,zero_sub,dvd_neg] at he
  exact hx he

theorem product_multiple (hf : f ∣ n) (q : ℕ) (x : ℤ) (θ : ℝ) :
    (↑(n/f) : ℤ) ∣ productAt q x θ f n := by
  have hd : n/f ∣ n := ⟨f, (Nat.div_mul_cancel hf).symm⟩
  have he : (↑(n/f) : ℤ) ∣ n := Int.ofNat_dvd.mpr hd
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he _) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem product_step (hn : n.Coprime q) (hm : m.Coprime q)
    (hfn : f ∣ n) (hfm : f ∣ m) (hun : u ∣ n/f) (hum : u ∣ m/f)
    (x : ℤ) (θ : ℝ) :
    (q : ℤ) * u ∣ productAt q x θ f n - productAt q x θ f m := by
  have hg : IsCoprime (q : ℤ) (u : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (hn.of_dvd_left (hun.trans ⟨f,(Nat.div_mul_cancel hfn).symm⟩)).symm
  apply hg.mul_dvd
  · have he := dvd_sub (product_congruent hn x θ f) (product_congruent hm x θ f)
    rwa [sub_sub_sub_cancel_right] at he
  · exact dvd_sub ((Int.ofNat_dvd.mpr hun).trans (product_multiple hfn q x θ))
      ((Int.ofNat_dvd.mpr hum).trans (product_multiple hfm q x θ))

theorem strip_step (hq : 0 < q) (hu : 0 < u) (hn : n.Coprime q) (hm : m.Coprime q)
    (hfn : f ∣ n) (hfm : f ∣ m) (hun : u ∣ n/f) (hum : u ∣ m/f)
    (x : ℤ) (θ : ℝ) :
    ∃ k : ℤ, stripCoord q x θ f u n - stripCoord q x θ f u m = k := by
  obtain ⟨k,hk⟩ := product_step hn hm hfn hfm hun hum x θ
  refine ⟨k,?_⟩
  rw [stripCoord,stripCoord,← sub_div,add_sub_add_right_eq_sub,
    ← Int.cast_sub,hk, Int.cast_mul,Int.cast_mul, Int.cast_natCast,Int.cast_natCast]
  field_simp

theorem strip_inj (hq : 0 < q) (hu : 0 < u)
    (h : stripCoord q x θ f u n = stripCoord q x θ f u m) :
    productAt q x θ f n = productAt q x θ f m := by
  unfold stripCoord at h
  exact Int.cast_injective (add_right_cancel
    ((div_left_inj₀ (by positivity : (q:ℝ)*u ≠ 0)).mp h))

theorem product_real (hq : 0 < q) (hn : 0 < n) (hf : 0 < f) (hd : f ∣ n)
    (x : ℤ) (θ : ℝ) :
    (productAt q x θ f n : ℝ) + q * θ = q * (↑(n/f) : ℝ) *
      (f * frequency q x θ n - round (f * frequency q x θ n)) := by
  rw [productAt, Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,
    Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast, Nat.cast_div hd (by positivity)]
  unfold frequency
  field_simp
  ring

theorem strip_abs (hq : 0 < q) (hu : 0 < u) (hn : 0 < n) (hf : 0 < f) (hd : f ∣ n)
    (x : ℤ) (θ : ℝ) :
    |stripCoord q x θ f u n| = ((n:ℝ) / (f*u : ℝ)) * nearDist (f * frequency q x θ n) := by
  rw [stripCoord,product_real hq hn hf hd,abs_div,abs_mul,abs_of_pos (by positivity :
    0 < (q:ℝ)*u), abs_of_nonneg (by positivity : 0 ≤ (q:ℝ) * (↑(n/f):ℝ)),
    Nat.cast_div hd (by positivity),nearDist]
  field_simp

end
end
end Axes
