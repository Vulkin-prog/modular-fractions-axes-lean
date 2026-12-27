module

public import ModularFractions.RosserThreshold
public import ModularFractions.SeparationRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separated tests for the order and cutoff of a full run -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

open Separation
variable {U V : ℕ → List ℕ} {a₁ b₁ F G : ℕ → ℝ} {Z : ℕ → ℕ → ℝ}

structure Cut (Z : ℕ → ℕ → ℝ) : Prop where
  left : ∀ F : ℕ → ℝ, Easy 1 (fun m n ↦ F m < Z m n)
  right : ∀ G : ℕ → ℝ, Easy 1 (fun m n ↦ G n < Z m n)

theorem cut_left (F : ℕ → ℝ) : Cut (fun m _ ↦ F m) :=
  ⟨fun g ↦ (left (fun m ↦ g m < F m)).weaken (by decide),Separation.reverse F⟩

theorem cut_right (G : ℕ → ℝ) : Cut (fun _ n ↦ G n) :=
  ⟨fun f ↦ Separation.compare f G,fun f ↦ (right (fun n ↦ f n < G n)).weaken (by decide)⟩

def leastOf (u : List ℕ) :=
  if h : u.toFinset.Nonempty then u.toFinset.min' h else 0

theorem cross (hv : Ordered v) :
    (∀ i ∈ u, ∀ j ∈ v, i > j) ↔ u = [] ∨ v = [] ∨ (first v:ℝ) < leastOf u := by
  by_cases hu : u = []
  · simp [hu]
  obtain _|⟨j,v⟩ := v
  · simp
  have hn : u.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u hu
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  simp only [hu, List.cons_ne_nil,false_or,leastOf,dite_eq_left hn,first,List.headD_cons,
    Nat.cast_lt]
  constructor
  · exact fun h ↦ h _ (List.mem_toFinset.mp (min'_mem _ hn)) _ List.mem_cons_self
  intro h i hi k hk
  have he := h.trans_le (min'_le _ i (List.mem_toFinset.mpr hi))
  rcases List.mem_cons.mp hk with rfl|hk
  · exact he
  exact lt_trans ((List.pairwise_cons.mp hv.decreasing).1 k hk) he

theorem order_append : Ordered (u ++ v) ↔
    Ordered u ∧ Ordered v ∧ (u = [] ∨ v = [] ∨ (first v:ℝ) < leastOf u) := by
  constructor
  · intro h
    have hu := h.sub (List.sublist_append_left u v)
    have hv := h.sub (List.sublist_append_right u v)
    exact ⟨hu,hv,(cross hv).mp (List.pairwise_append.mp h.decreasing).2.2⟩
  rintro ⟨hu,hv,h⟩
  refine ⟨?_,List.pairwise_append.mpr ⟨hu.decreasing,hv.decreasing,(cross hv).mpr h⟩⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hu.primes _) (hv.primes _)

theorem easy_order (U V : ℕ → List ℕ) : Easy 7 (fun m n ↦ Ordered (U m ++ V n)) :=
  ((left fun m ↦ Ordered (U m)).and ((right fun n ↦ Ordered (V n)).and
    ((left fun m ↦ U m = []).or ((right fun n ↦ V n = []).or
      (Separation.reverse (fun m ↦ leastOf (U m)) (fun n ↦ first (V n))))))).congr
        fun _ _ ↦ order_append.symm

def topOf (u : List ℕ) := u.toFinset.sup id

theorem upper_iff : (∀ i ∈ u, (i:ℝ) < z) ↔ u = [] ∨ (topOf u:ℝ) < z := by
  by_cases hu : u = []
  · simp [hu]
  have hn : u.toFinset.Nonempty := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil u hu
    exact ⟨i,List.mem_toFinset.mpr hi⟩
  rw [or_iff_right hu]
  constructor
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hn id
    rw [topOf,he]
    exact fun h ↦ h i (List.mem_toFinset.mp hi)
  intro h i hi
  exact lt_of_le_of_lt (Nat.cast_le.mpr (le_sup (f := id) (List.mem_toFinset.mpr hi))) h

theorem easy_upper (U V : ℕ → List ℕ) (hz : Cut Z) :
    Easy 8 (fun m n ↦ ∀ i ∈ U m ++ V n, (i:ℝ) < Z m n) := by
  refine (((left fun m ↦ U m = []).or (hz.left fun m ↦ topOf (U m))).and
    ((right fun n ↦ V n = []).or (hz.right fun n ↦ topOf (V n)))).congr ?_
  intro m n
  simp only [← upper_iff,List.mem_append]
  exact ⟨fun h i hi ↦ hi.elim (h.1 i) (h.2 i),
    fun h ↦ ⟨fun i hi ↦ h i (.inl hi),fun i hi ↦ h i (.inr hi)⟩⟩

end Rosser

end
end
end Axes
