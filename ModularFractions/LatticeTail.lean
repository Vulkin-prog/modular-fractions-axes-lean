module

public import ModularFractions.LatticeMass
public import ModularFractions.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform tail estimate and normalization on any consecutive grid -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

theorem comb_gap (l : ℕ) (x : ℝ) : nearDist x * ‖comb l x‖ ≤ 1 := by
  have he : (phase x-1) * comb l x = phase (l*x)-1 := by
    let f (i : ℕ) := phase (i*x)
    have h := sum_range_sub f l
    have hh (i : ℕ) : f (i+1)-f i = (phase x-1)*f i := by
      simp only [f,Nat.cast_succ,add_mul,one_mul,phase_add]
      ring
    simp only [hh,← mul_sum] at h
    simpa [f,comb] using h
  have hu := mul_le_mul_of_nonneg_right (phase_gap x) (norm_nonneg (comb l x))
  rw [← norm_mul,he] at hu
  have hh := hu.trans (norm_sub_le _ _)
  rw [phase_norm,norm_one] at hh
  linarith

theorem kernel_away (hl : 0 < l) (hw : (p+1)^2 ≤ w)
    (hx : (w:ℝ)/(band p l:ℝ) ≤ nearDist x) :
    kernel p l x ≤ ((w:ℝ)^(p+1))⁻¹ := by
  have hb := band_pos p hl
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
  have h := (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (comb_gap l x)
  rw [div_mul_eq_mul_div,div_le_one (by positivity),band,Nat.cast_mul] at h
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow] at h₁
  have h₂ : (↑(p+1:ℕ):ℝ)^2 ≤ w := by exact_mod_cast hw
  have h₃ : ‖comb l x‖^2 * w ≤ (l:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (w:ℝ))
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (l:ℝ))]
  rw [kernel,pulse,div_le_iff₀ (mass_pos p hl),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mass_lower p hl)
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₃ _

def grain (p l : ℕ) (x : ℝ) (j : ℤ) := kernel p l (x-j/(band p l:ℝ))

theorem grain_nonneg (p l : ℕ) (x : ℝ) (j : ℤ) : 0 ≤ grain p l x j :=
  kernel_nonneg _ _ _

theorem sum_translate {E : Type*} [AddCommMonoid E] (b : ℕ) (a : ℤ) (f : ℤ → E) :
    ∑ j ∈ Ioc a (a+b), f j = ∑ n ∈ range b, f (a+1+n) := by
  symm
  refine sum_bij' (fun n _ ↦ a+1+n) (fun j _ ↦ (j-a-1).toNat) ?_ ?_ ?_ ?_ ?_
  all_goals intro i hi; simp only [mem_Ioc,mem_range] at *
  all_goals omega

theorem all_grains (p : ℕ) (hl : 0 < l) (x : ℝ) (a : ℤ) :
    ∑ j ∈ Ioc a (a+(band p l:ℤ)), grain p l x j = 1 := by
  rw [sum_translate]
  refine Eq.trans ?_ (kernel_full p hl (x-((a:ℝ)+1)/(band p l:ℝ)))
  refine sum_congr rfl fun n _ ↦ ?_
  rw [grain]
  congr 1
  push_cast
  ring

end Bilinear

end
end
end Axes
