module

public import ModularFractions.BlockLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A short mesh and its effective total weight -/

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

def extent (p w : ℕ) := 3*(p+1:ℝ)*w^2
def penalty (p l w : ℕ) := 270*(extent p w)^2/l
def factor (p : ℕ) := (2430:ℝ)^2*(p+1)^5

theorem penalty_nn (p l w : ℕ) : 0 ≤ penalty p l w := by unfold penalty; positivity

theorem factor_pos (p : ℕ) : 0 < factor p := by unfold factor; positivity

theorem Mesh.span (g : Mesh p l w R) : (band p l:ℝ)*R ≤ 2*(p+1:ℝ)*w^2 := by
  rw [band,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  exact (mul_le_mul_of_nonneg_left g.sparse (by positivity : 0 ≤ (p+1:ℝ))).trans_eq (by ring)

theorem Mesh.extent (g : Mesh p l w R) (hw : (1:ℝ) ≤ w) :
    (band p l:ℝ)*R + w ≤ Bilinear.extent p w := by
  unfold Bilinear.extent
  nlinarith [g.span,mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg (w:ℝ))]

theorem Mesh.short (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) : (band p l:ℝ) ≤ N := by
  apply le_of_mul_le_mul_right _ h.len_pos
  exact g.span.trans (hw.short.trans (h.len_ge.trans_eq (mul_comm _ _)))

theorem Mesh.accurate (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) : Accurate p l w X :=
  ⟨⟨g.positive,hw.power,g.wide⟩,h.scale,(g.short h hw).trans h.nx,hw.accuracy⟩

theorem Mesh.small_error (g : Mesh p l w R) (hr : 0 < R) (hw : 0 < w) (hN : 0 ≤ N) :
    24*N*w/band p l ≤ 24*N*R/w := by
  have hb : (l:ℝ) ≤ band p l := by
    exact_mod_cast (show l ≤ band p l by rw [band,Nat.add_mul,one_mul]; omega)
  have hc := band_pos p g.positive
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := g.dense.trans (mul_le_mul_of_nonneg_right hb hr.le)
  convert mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 24*N) using 1 <;> ring

theorem Mesh.price (g : Mesh p l w R) :
    penalty p l w ^ 2 * band p l ≤ factor p * w^6 * R := by
  have hl := g.positive
  unfold penalty factor Bilinear.extent band
  push_cast
  field_simp
  convert mul_le_mul_of_nonneg_left g.dense
    (by positivity : 0 ≤ (w:ℝ)^6 * 2430^2) using 1 <;> ring

end Bilinear

end
end
end Axes
