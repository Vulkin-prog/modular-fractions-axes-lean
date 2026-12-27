module

public import ModularFractions.LatticeMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite sums of products of two bounded one-variable weights -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Separation

variable {I J : Finset ℕ} {C D H X Y : ℝ} {a b k i j m n d e : ℕ}
    {f g : ℕ → ℕ → ℂ} {P Q : ℕ → ℕ → Prop}

/-- The budget is the sum of absolute coefficients, independent of the number of terms. -/
def Rep (I J : Finset ℕ) (C : ℝ) (f : ℕ → ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (c : ι → ℂ) (A B : ι → ℕ → ℂ),
    (∑ i ∈ S, ‖c i‖) ≤ C ∧
    (∀ i ∈ S, ∀ n : ℕ, ‖A i n‖ ≤ 1) ∧
    (∀ i ∈ S, ∀ n : ℕ, ‖B i n‖ ≤ 1) ∧
    ∀ m ∈ I, ∀ n ∈ J, f m n = ∑ i ∈ S, c i * A i m * B i n

theorem Rep.mono (h : Rep I J C f) (hC : C ≤ D) : Rep I J D f := by
  obtain ⟨ι,S,c,A,B,hc,ha,hb,hr⟩ := h
  exact ⟨ι,S,c,A,B,hc.trans hC,ha,hb,hr⟩

theorem Rep.congr (h : Rep I J C f) (he : ∀ m ∈ I, ∀ n ∈ J, f m n = g m n) :
    Rep I J C g := by
  obtain ⟨ι,S,c,A,B,hc,ha,hb,hr⟩ := h
  exact ⟨ι,S,c,A,B,hc,ha,hb,fun m hm n hn ↦ (he m hm n hn).symm.trans (hr m hm n hn)⟩

theorem Rep.transpose (h : Rep I J C f) : Rep J I C (fun m n ↦ f n m) := by
  obtain ⟨ι,S,c,A,B,hc,ha,hb,hr⟩ := h
  refine ⟨ι,S,c,B,A,hc,hb,ha,fun m hm n hn ↦ ?_⟩
  dsimp only
  rw [hr n hn m hm]
  exact sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

theorem Rep.atom (I J : Finset ℕ) {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) : Rep I J 1 (fun m n ↦ a m * b n) := by
  exact ⟨Unit,{()},fun _ ↦ 1,fun _ ↦ a,fun _ ↦ b,by simp,
    fun _ _ ↦ ha,fun _ _ ↦ hb,by simp⟩

theorem Rep.neg (h : Rep I J C f) : Rep I J C (fun m n ↦ -f m n) := by
  obtain ⟨ι,S,c,A,B,hc,ha,hb,hr⟩ := h
  refine ⟨ι,S,-c,A,B,by simpa using hc,ha,hb,fun m hm n hn ↦ ?_⟩
  dsimp only
  rw [hr m hm n hn]
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem Rep.add (h : Rep I J C f) (t : Rep I J D g) :
    Rep I J (C+D) (fun m n ↦ f m n + g m n) := by
  obtain ⟨ι,S,c,A,B,hc,ha,hb,hr⟩ := h
  obtain ⟨κ,T,d,U,V,hd,hu,hv,hs⟩ := t
  refine ⟨ι ⊕ κ,S.disjSum T,Sum.elim c d,Sum.elim A U,Sum.elim B V,?_,?_,?_,?_⟩
  · rw [sum_disjSum]
    exact add_le_add hc hd
  · rintro (i|i) hi
    · exact ha i (inl_mem_disjSum.mp hi)
    exact hu i (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · exact hb i (inl_mem_disjSum.mp hi)
    exact hv i (inr_mem_disjSum.mp hi)
  intro m hm n hn
  dsimp only
  rw [sum_disjSum,hr m hm n hn,hs m hm n hn]
  rfl

theorem unit_mul {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖z*w‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul hz hw (norm_nonneg w) zero_le_one).trans_eq (one_mul _)

theorem Rep.mul (h : Rep I J C f) (t : Rep I J D g) :
    Rep I J (C*D) (fun m n ↦ f m n * g m n) := by
  obtain ⟨ι,S,c,A,B,hc,ha,hb,hr⟩ := h
  obtain ⟨κ,T,d,U,V,hd,hu,hv,hs⟩ := t
  refine ⟨ι × κ,S ×ˢ T,fun z ↦ c z.1 * d z.2,fun z m ↦ A z.1 m * U z.2 m,
    fun z n ↦ B z.1 n * V z.2 n,?_,?_,?_,?_⟩
  · simp only [sum_product,norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hc hd (by positivity) ((sum_nonneg fun _ _ ↦ norm_nonneg _).trans hc)
  · intro z hz m
    exact unit_mul (ha _ (mem_product.mp hz).1 m) (hu _ (mem_product.mp hz).2 m)
  · intro z hz n
    exact unit_mul (hb _ (mem_product.mp hz).1 n) (hv _ (mem_product.mp hz).2 n)
  intro m hm n hn
  dsimp only
  rw [hr m hm n hn,hs m hm n hn,sum_mul_sum,sum_product]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- A complex-valued indicator with its decision procedure hidden. -/
def bit (p : Prop) : ℂ := if p then 1 else 0

@[simp] theorem bit_true {p : Prop} (hp : p) : bit p = 1 := by simp [bit,hp]
@[simp] theorem bit_false {p : Prop} (hp : ¬p) : bit p = 0 := by simp [bit,hp]

theorem bit_norm (p : Prop) : ‖bit p‖ ≤ 1 := by
  by_cases hp : p <;> simp [hp]

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> simp [hp,bit]

theorem bit_neg (p : Prop) : bit (¬p) = 1 + -(bit p) := by
  by_cases hp : p <;> simp [hp,bit]

end Separation

end
end
end Axes
