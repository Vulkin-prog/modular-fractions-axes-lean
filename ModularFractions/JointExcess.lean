module

public import ModularFractions.SievedIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single summable excess majorant for the two sieves and every interval -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

open Filter
open scoped Topology
variable {k d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ : ℝ} {low : Bool}

open Bilinear Axes.Tree ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {I : Set ℝ}

structure Deviations (X z A B H : ℝ) (q : ℕ) : Prop where
  upper : ∀ {r : ℕ} {u v I}, r.Coprime q → Interval X u v I →
    ((primes q r I).ncard:ℝ) ≤ A*mass X q u v + H
  lower : ∀ {r : ℕ} {u v I}, r.Coprime q → Interval X u v I →
    B*mass X q u v - H ≤ ((rough q r I z).ncard:ℝ)

def Joint (X Q z A B Y : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧ (∑ q ∈ dyad Q, E q) ≤ 8*Y ∧
    ∀ q ∈ dyad Q, Deviations X z A B (E q) q

theorem dyad_mass (hq : 0 ≤ Q) : ((dyad Q).card : ℝ) ≤ 2*Q := by
  rw [dyad,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le (by positivity))

theorem joint_sum {F G : ℕ → ℝ} (hF : (∑ q ∈ dyad Q, F q) ≤ Y)
    (hG : (∑ q ∈ dyad Q, G q) ≤ Y) (hq : 0 ≤ Q) (hy : Q ≤ Y) :
    (∑ q ∈ dyad Q, (2*(F q + G q)+2)) ≤ 8*Y := by
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith [dyad_mass hq]

theorem joint_of_bounds (hx : 1 < X) (hq : 1 ≤ Q) (hY : Q ≤ Y) (hy : 0 ≤ y)
    (ht : t ≤ Q) (hU : Bounds false y t X Q Y) (hL : Bounds true y z X Q Y)
    (hu : ∀ q ∈ dyad Q, normalized q false X y t ≤ A)
    (hv : ∀ q ∈ dyad Q, B ≤ normalized q true X y z) :
    Joint X Q z A B Y := by
  obtain ⟨F,hF,hF',hf⟩ := hU
  obtain ⟨G,hG,hG',hg⟩ := hL
  refine ⟨fun q ↦ 2*(F q+G q)+2,fun q ↦ by linarith [hF q,hG q],
    joint_sum hF' hG' (zero_le_one.trans hq) hY,?_⟩
  intro q hq'
  have hl := ((mem_dyad (zero_le_one.trans hq)).mp hq').1
  have hn : 1 < q := by exact_mod_cast hq.trans_lt hl
  have hp : 0 < q := by omega
  constructor
  · intro r u v I hr hI
    rw [← primes_canonical q r]
    have hr' := canonical hn hr
    have hu' := upper_sift hx hp hI.start hI.order hy (hu q hq')
      (hf hr' hI.start (hI.order.trans hI.stop)) (hf hr' (hI.start.trans hI.order) hI.stop)
    have hc := hI.prime_count (Bilinear.mem_reduced.mp hr').1.2 (ht.trans hl.le)
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    push_cast at hc'
    linarith [hG q]
  intro r u v I hr hI
  rw [← rough_canonical q r]
  have hr' := canonical hn hr
  have hv' := lower_sift hx hp hI.start hI.order hy (hv q hq')
    (hg hr' hI.start (hI.order.trans hI.stop)) (hg hr' (hI.start.trans hI.order) hI.stop)
  have hc := hI.rough_count (Bilinear.mem_reduced.mp hr').2 z
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hc'
  linarith [hF q]

end Rosser

end
end
end Axes
