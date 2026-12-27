module

public import ModularFractions.SampledPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power inequalities for the bilinear ranges -/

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

structure Window (X M N Q U : ℝ) (k : ℕ) : Prop where
  order : 2 ≤ k
  scale : 1 ≤ X
  saving : 1 ≤ U
  left : 1 ≤ M
  right : 1 ≤ N
  root : X ≤ Q^2
  narrow : N^k ≤ Q
  budget : M^(k-1)*Q^(k+1)*U^(k-1) ≤ X^k

namespace Window

variable (h : Window X M N Q U k)
include h

theorem positive : 0 < X := zero_lt_one.trans_le h.scale
theorem upos : 0 < U := zero_lt_one.trans_le h.saving
theorem mpos : 0 < M := zero_lt_one.trans_le h.left
theorem npos : 0 < N := zero_lt_one.trans_le h.right
theorem qscale : 1 ≤ Q := (one_le_pow₀ h.right).trans h.narrow
theorem qpos : 0 < Q := zero_lt_one.trans_le h.qscale

theorem nq : N ≤ Q := by
  refine le_trans ?_ h.narrow
  simpa only [pow_one] using pow_le_pow_right₀ h.right (show 1 ≤ k by have := h.order; omega)

theorem product : M * Q * U ≤ X := by
  have hk := h.order
  have hX := h.positive
  have hm := h.mpos
  have hq := h.qpos
  have hu := h.upos
  have he : (M*Q*U)^(k-1) * Q^2 ≤ X^(k-1)*X := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
    refine le_trans (le_of_eq ?_) h.budget
    rw [show k+1 = (k-1)+2 by omega,pow_add,mul_pow,mul_pow]
    ring
  apply le_of_pow_le_pow_left₀ (n := k-1) (by omega) hX.le
  apply le_of_mul_le_mul_right _ hX
  exact (mul_le_mul_of_nonneg_left h.root (by positivity)).trans he

theorem mqx : M*Q ≤ X :=
  (le_mul_of_one_le_right (mul_nonneg h.mpos.le h.qpos.le) h.saving).trans h.product

theorem mq : M ≤ Q := by
  apply le_of_mul_le_mul_right _ h.qpos
  exact h.mqx.trans (h.root.trans_eq (sq Q))

theorem qx : Q ≤ X :=
  (le_mul_of_one_le_left h.qpos.le h.left).trans h.mqx

theorem nx : N ≤ X := h.nq.trans h.qx

theorem small {M' N' : ℝ} (hm : 1 ≤ M') (hm' : M' ≤ M)
    (hn : 1 ≤ N') (hn' : N' ≤ N) : Window X M' N' Q U k := by
  have hq := h.qpos
  have hu := h.upos
  refine ⟨h.order,h.scale,h.saving,hm,hn,h.root,
    (pow_le_pow_left₀ (by linarith) hn' k).trans h.narrow,?_⟩
  refine le_trans ?_ h.budget
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hm' _) (by positivity))
      (by positivity)

end Window

theorem Window.price_bound (h : Window X M N Q U k) (b : ℕ) :
    price N b Q k ≤ ((b:ℝ)*N)^k * (2*Q) := by
  have hn := h.npos
  have hq := h.qpos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : N^(2*k)/Q ≤ Q := by
    rw [div_le_iff₀ hq,mul_comm 2 k,pow_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) h.narrow _
  linarith

theorem Window.size_bound (h : Window X M N Q U k) (hb : (b:ℝ) ≤ N)
    (he : 0 < ε) : size N b Q^ε ≤ 6^ε * X^ε := by
  have hn := h.npos
  have hq := h.qpos
  rw [← Real.mul_rpow (by norm_num) h.positive.le]
  unfold size
  exact Real.rpow_le_rpow (by positivity) (by linarith [h.nx,h.qx,h.scale]) he.le

end Bilinear

end
end
end Axes
