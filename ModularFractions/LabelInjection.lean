module

public import ModularFractions.Progression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An injective sampling of the nonzero residues -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def reduced (q : ℕ) := (Ico 1 q).filter fun r ↦ Nat.Coprime r q

theorem mem_reduced : r ∈ reduced q ↔ (1 ≤ r ∧ r < q) ∧ r.Coprime q := by
  simp only [reduced,mem_filter,mem_Ico]

theorem reduced_nonempty (hq : 1 < q) : (reduced q).Nonempty :=
  ⟨1,mem_reduced.mpr ⟨⟨le_rfl,hq⟩,Nat.coprime_one_left _⟩⟩

theorem label_mem (hr : r ∈ reduced q) (hm : m.Coprime q) :
    label q r m ∈ residues q := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_reduced.mp hr
  exact changeX_mem hm (one_dvd _) (mem_Ico.mpr ⟨by omega,by omega⟩)

theorem label_cancel (hr : r.Coprime q) (hm : m.Coprime q) (hn : n.Coprime q)
    (he : label q r m = label q r n) : m ≡ n [MOD q] := by
  have ha := (label_spec hm r).mul_right (n:ℤ)
  have hb := (label_spec hn r).mul_right (m:ℤ)
  rw [he,mul_right_comm] at ha
  have hc := hb.symm.trans ha
  apply Nat.ModEq.cancel_left_of_coprime hr.symm.gcd_eq_one
  rw [← Int.natCast_modEq_iff,Nat.cast_mul,Nat.cast_mul]
  exact hc

theorem label_inj (hr : r ∈ reduced q) (hI : ∀ i ∈ I, i < q) :
    Set.InjOn (label q r) ↑(I.filter fun i ↦ Nat.Coprime i q) := by
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact (label_cancel (mem_reduced.mp hr).2 hi' hj' he).eq_of_lt_of_lt (hI _ hi) (hI _ hj)

theorem residue_bound (hr : r ∈ reduced q) (hI : ∀ i ∈ I, i < q)
    {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∑ i ∈ I with Nat.Coprime i q, f (label q r i) ≤ ∑ z ∈ residues q, f z := by
  rw [← sum_image (label_inj hr hI)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ hf _)
  intro z hz
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
  exact label_mem hr (mem_filter.mp hm).2

end Bilinear

end
end
end Axes
