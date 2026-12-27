module

public import ModularFractions.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The denominator left endpoint, with a bound uniform in both choices -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

open Axes.Tree

variable {d e : Bool} {U V : ℕ → ℤ → Finset ℕ}

variable {S : Finset ℤ}

variable {F : ℕ → ℤ → Finset ℤ}

def closed (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ) (w : Pair) :=
  ∑ n ∈ w.2 with N ≤ (↑(n:ℕ):ℝ) ∧ (n:ℝ) ≤ 2*N ∧ n.Coprime q, rowSum a n q x w.1

def endpoint (N : ℝ) (a : ArrayRows) (q : ℕ) (x : ℤ) (w : Pair) :=
  ∑ n ∈ w.2 with N = (↑(n:ℕ):ℝ) ∧ n.Coprime q, rowSum a n q x w.1

theorem closed_eq (hN : 0 ≤ N) (a : ArrayRows) (q : ℕ) (x : ℤ) (w : Pair) :
    closed N a q x w = both N a q x w + endpoint N a q x w := by
  rw [both,rectangle_eq]
  unfold closed endpoint
  simp only [sum_filter,mem_dyad hN,← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> grind

theorem row_norm (hH : 1 ≤ H) (hS : S ⊆ box H) (ha : Variation (a n) 1) (q : ℕ) (x : ℤ) :
    ‖rowSum a n q x S‖ ≤ 3*H := by
  have hh : (S.card:ℝ) ≤ 1+2*H := by
    refine card_diameter (by linarith) ?_
    intro i hi j hj
    linarith [(abs_le.mp (mem_box.mp (hS hi))).2,(abs_le.mp (mem_box.mp (hS hj))).1]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ (1:ℝ)) ?_).trans ?_)
  · intro i _
    rw [norm_mul,phase_norm,mul_one]
    exact ha.at_point _
  rw [sum_const,nsmul_eq_mul,mul_one]
  linarith

theorem endpoint_bound (hH : 1 ≤ H) (hS : S ⊆ box H)
    (ha : ∀ n : ℕ, N = (n:ℝ) → Variation (a n) 1) (q : ℕ) (x : ℤ) (J : Finset ℕ) :
    ‖endpoint N a q x (S,J)‖ ≤ 3*H := by
  let G := J.filter fun n : ℕ ↦ N = (n:ℝ) ∧ n.Coprime q
  have hg : G.card ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    exact Nat.cast_injective (R := ℝ) ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hj).2.1))
  refine (norm_sum_le G (fun n ↦ rowSum a n q x S)).trans ((sum_le_sum (g := fun _ ↦ 3*H) ?_).trans ?_)
  · intro n hn
    exact row_norm hH hS (ha n (mem_filter.mp hn).2.1) q x
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by linarith) (by exact_mod_cast hg)

theorem constant_moment {f : Signal} (hq : 0 ≤ Q)
    (h : ∀ q ∈ dyad Q, ∀ x ∈ residues q, ‖f q x‖ ≤ C) (hC : 0 ≤ C) (m : ℕ) :
    moment Q m f ≤ C^m * (2*Q) := by
  refine (mono (g := fun _ _ ↦ C^m)
    (fun q hq x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (h q hq x hx) _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Shape.mass_residues _).trans (Shape.count_dyad hq)) (by positivity))
  unfold total
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun q _ ↦ by rw [sum_const,nsmul_eq_mul]; ring)

theorem price_first (hH : 1 ≤ H) (hN : H ≤ N) (hq : 0 < Q) (k : ℕ) :
    (3*H)^(2*k) * (2*Q) ≤ 2*3^(2*k) * price N H Q k := by
  have hh := zero_lt_one.trans_le hH
  have hn := hh.trans_le hN
  have h₁ : H^(2*k) ≤ (H*N)^k := by
    rw [pow_mul,sq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN hh.le) _
  have h₂ : Q ≤ Q + N^(2*k)/Q := le_add_of_nonneg_right (by positivity)
  have he := mul_le_mul h₁ h₂ hq.le (by positivity)
  unfold price
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring : 3^(2*k) * H^(2*k) * (2*Q) =
    2*3^(2*k) * (H^(2*k)*Q))) (mul_le_mul_of_nonneg_left he (by positivity))

theorem closed_maxima (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {N H Q : ℝ} {a : ArrayRows}, 1 ≤ H → H ≤ N → 1/2 ≤ Q → Panel N H a →
      (∀ n : ℕ, N = (n:ℝ) → Variation (a n) 1) →
      peakSum N H Q k (closed N a) ≤ B * size N H Q^ε * price N H Q k := by
  obtain ⟨B,hB,h⟩ := rectangles_bound hk he
  refine ⟨2^(2*k-1)*(B+2*3^(2*k)),by positivity,?_⟩
  intro N H Q a hH hN hq ha ha'
  have hh := zero_lt_one.trans_le hH
  have hn := hh.trans_le hN
  have hq' : 0 < Q := by linarith
  have hp := price_pos hn hh hq' k
  have hy := Real.one_le_rpow (one_le_two.trans (size_two hn hh hq')) he.le
  apply at_peak
  intro F V hf hv
  let g : Signal := fun q x ↦ endpoint N a q x (F q x,V q x)
  have hg (q) (hq : q ∈ dyad Q) (x) (hx : x ∈ residues q) : ‖g q x‖ ≤ 3*H :=
    endpoint_bound hH (hf.1 q hq x hx).1 ha' q x _
  have ht := (constant_moment hq'.le hg (by positivity) (2*k)).trans (price_first hH hN hq' k)
  have hu := ht.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hy) hp.le)
  simp only [closed_eq hn.le,both]
  refine (addition Q (2*k) (fun q x ↦ rectangle N a q x (F q x) (V q x)) g).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (h hH hN hq ha hv hf) hu)
    (by positivity)).trans_eq (by ring)

end Maxima

end
end
end Axes
