module

public import ModularFractions.BilinearRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interval length and smoothing width for a single dyadic block -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

structure Padding (p w k : ℕ) (X U ε : ℝ) : Prop where
  power : (p+1)^2 ≤ w
  accuracy : 2*X^3 ≤ (w:ℝ)^(p+1)
  short : 2*(p+1:ℝ)*w^2 ≤ U
  reserve : X^ε*(w:ℝ)^(8*k) ≤ U^(k-1)

theorem Padding.positive (g : Padding p w k X U ε) : 0 < w :=
  lt_of_lt_of_le (by positivity) g.power

theorem Padding.one (g : Padding p w k X U ε) : 1 ≤ (w:ℝ) :=
  Nat.one_le_cast.mpr g.positive

def length (X M N Q : ℝ) := X / (Q*M*N)

namespace Window

variable (h : Window X M N Q U k)
include h

theorem len_pos : 0 < length X M N Q :=
  div_pos h.positive (mul_pos (mul_pos h.qpos h.mpos) h.npos)

theorem len_mul : length X M N Q * (Q*M*N) = X :=
  div_mul_cancel₀ _ (mul_pos (mul_pos h.qpos h.mpos) h.npos).ne'

theorem len_le : length X M N Q ≤ X :=
  div_le_self h.positive.le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h.qscale h.left) h.right)

theorem len_ge : U ≤ length X M N Q * N := by
  have hn := h.npos
  have hm := h.mpos
  have hq := h.qpos
  rw [length,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right h.product hn.le using 1
  ring

theorem interval_le (hy : y ≤ X) (hq : Q ≤ (q:ℝ)) (hm : M ≤ (m:ℝ)) :
    y/(q*(m:ℝ)) ≤ length X M N Q*N := by
  have hn := h.npos
  have hm' := h.mpos
  have hq' := h.qpos
  have hx := h.positive
  have hp := hm'.trans_le hm
  have hq'' := hq'.trans_le hq
  have hh : length X M N Q * N = X/(Q*M) := by unfold length; field_simp
  rw [hh]
  exact (div_le_div_of_nonneg_right hy (by positivity)).trans
    (div_le_div_of_nonneg_left hx.le (by positivity) (mul_le_mul hq hm hm'.le hq''.le))

end Window

structure Mesh (p l w : ℕ) (R : ℝ) : Prop where
  positive : 0 < l
  wide : 2*w ≤ band p l
  dense : (w:ℝ)^2 ≤ l*R
  sparse : (l:ℝ)*R ≤ 2*w^2

theorem mesh_exists (p : ℕ) (hR : 0 < R) (hw : (1:ℝ) ≤ w) (hc : 4*R ≤ w) :
    ∃ l, Mesh p l w R := by
  let l := ⌈(w:ℝ)^2/R⌉₊
  have hw' := zero_lt_one.trans_le hw
  have he : (w:ℝ)^2 ≤ l*R := (div_le_iff₀ hR).mp (Nat.le_ceil _)
  have he' : (l:ℝ) ≤ (w:ℝ)^2/R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hb : 2*w ≤ l := by
    have hh : 2*(w:ℝ) ≤ l := by
      apply le_of_mul_le_mul_right _ hR
      nlinarith
    exact_mod_cast hh
  refine ⟨l, hl, hb.trans ?_, he, ?_⟩
  · rw [band,Nat.add_mul,one_mul]
    omega
  · have hh := mul_le_mul_of_nonneg_right he' hR.le
    rw [add_mul,div_mul_cancel₀ _ hR.ne',one_mul] at hh
    nlinarith

end Bilinear

end
end
end Axes
