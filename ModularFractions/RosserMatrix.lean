module

public import ModularFractions.WordRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact sum of separated weights for the 1971 Rosser set -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

open Separation Axes.Tree
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem sum_rep {ι : Type} (S : Finset ι) (I J : Finset ℕ) {C : ℝ} {F : ι → ℕ → ℕ → ℂ}
    (h : ∀ i ∈ S, Rep I J C (F i)) :
    Rep I J (S.card*C) (fun m n ↦ ∑ i ∈ S, F i m n) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Unit,∅,fun _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ 0,by simp⟩
  | @insert i S hi ih =>
    simp only [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact ((h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))).congr
      fun _ _ _ _ ↦ by rw [sum_insert hi]

def price (k : ℕ) (X : ℝ) := (words k).card * baseCost X ^ (31+6*k)

def entries (low : Bool) (y z T M : ℝ) (k m n : ℕ) : ℂ :=
  (∑ w ∈ words k, bit (Valid low y z T M w (code m) (code n))) * ((μ m:ℂ) * (μ n:ℂ))

theorem norm_mu (m : ℕ) : ‖(μ m:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := m))

theorem Room.matrix (h : Room low y z T M N k) (hx : 1 ≤ X) (hm : M ≤ X) (hn : N ≤ X) :
    Rep (base M) (base N) (price k X) (entries low y z T M k) := by
  have hc {U : ℝ} (hu : 1 ≤ U) (hu' : U ≤ X) : ((base U).card:ℝ) ≤ X := by
    rw [base,Nat.card_Ioc,Nat.sub_zero]
    exact (Nat.floor_le (zero_le_one.trans hu)).trans hu'
  have hw (w : List Bool) (h' : w ∈ words k) :=
    ((word_cost w low z T (zero_lt_one.trans_le h.size) h.fst).weaken
      (show 31+6*w.length ≤ 31+6*k by have := mem_words.mp h'; omega)) (base M) (base N)
      X hx (hc h.fst hm) (hc h.snd hn)
  have he := (sum_rep _ _ _ hw).mul (Rep.atom (base M) (base N) norm_mu norm_mu)
  rw [mul_one] at he
  exact he

theorem Room.entry (h : Room low y z T M N k) (f : ℕ → ℂ) :
    (∑ d ∈ rosserSet low y z, (μ d:ℂ) * f d) =
      ∑ m ∈ base M, ∑ n ∈ base N, entries low y z T M k m n * f (m*n) := by
  rw [h.sum,sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [entries,sum_mul,sum_mul]
  refine sum_congr rfl fun w hw ↦ ?_
  by_cases hv : Valid low y z T M w (code m) (code n)
  · have hs := squarefree_of_mem_rosserSet (index_product
      (mem_indexSet.mpr ⟨⟨hw,hm,hn⟩,hv⟩))
    rw [ite_eq_left hv,bit,ite_eq_left hv,one_mul,
      isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs),Int.cast_mul]
  simp [bit,hv]

end Rosser

end
end
end Axes
