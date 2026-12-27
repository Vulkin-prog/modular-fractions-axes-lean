module

public import ModularFractions.LabelInjection
public import ModularFractions.BlockDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From distinct residue samples to the averaged modular moment -/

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

def pairs (Q : ℝ) (I : Finset ℕ) :=
  (dyad Q ×ˢ I).filter fun z : ℕ × ℕ ↦ z.2.Coprime z.1

theorem mem_pairs {u : ℕ × ℕ} : u ∈ pairs Q I ↔
    (u.1 ∈ dyad Q ∧ u.2 ∈ I) ∧ u.2.Coprime u.1 := by
  simp only [pairs,mem_filter,mem_product]

theorem sum_pairs (Q : ℝ) (I : Finset ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ u ∈ pairs Q I, f u = ∑ q ∈ dyad Q, ∑ m ∈ I with Nat.Coprime m q, f (q,m) := by
  simp only [pairs,sum_filter,sum_product]

theorem card_pairs (hq : 0 ≤ Q) (hM : 0 ≤ M) (hI : Piece M I) :
    ((pairs Q I).card:ℝ) ≤ 4*Q*M := by
  have ht : pairs Q I ⊆ dyad Q ×ˢ base (2*M) :=
    fun u hu ↦ mem_product.mpr ⟨(mem_pairs.mp hu).1.1,hI.sub (mem_pairs.mp hu).1.2⟩
  refine (Nat.cast_le.mpr (card_le_card ht)).trans ?_
  rw [card_product,Nat.cast_mul,base,Nat.card_Ioc,tsub_zero]
  exact (mul_le_mul (Shape.count_dyad hq) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)).trans_eq (by ring)

def Admissible (Q : ℝ) (α : ℕ → ℕ) := ∀ q ∈ dyad Q, α q ∈ reduced q

theorem sample_moment (hQ : 0 ≤ Q) (hI : I ⊆ base Q) (ha : Admissible Q α)
    {f : ℕ → ℤ → ℝ} (hf : ∀ q z, 0 ≤ f q z) :
    ∑ u ∈ pairs Q I, f u.1 (label u.1 (α u.1) u.2) ≤ 2*Q*total Q f := by
  rw [sum_pairs,total,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hl,hu⟩ := (mem_dyad hQ).mp hq
  have hq' := hQ.trans_lt hl
  have hi (i : ℕ) (hi : i ∈ I) : i < q :=
    by exact_mod_cast (((mem_base hQ).mp (hI hi)).2.trans_lt hl)
  refine (residue_bound (ha q hq) hi (hf q)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ hq',mul_comm _ (q:ℝ)]
  exact mul_le_mul_of_nonneg_right hu (sum_nonneg fun z _ ↦ hf _ z)

end Bilinear

end
end
end Axes
