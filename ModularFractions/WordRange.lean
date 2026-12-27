module

public import ModularFractions.WordCost
public import ModularFractions.TreeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Canonical words and factor pairs for the Rosser support -/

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

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | d+1 => insert [] (((words d).image (List.cons true)) ∪
                        ((words d).image (List.cons false)))

theorem mem_words : w ∈ words k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons h w =>
      cases h <;> simp [words,ih]

structure Room (low : Bool) (y z T M N : ℝ) (k : ℕ) extends Level low y z where
  cutoff : 1 ≤ T
  fst : 1 ≤ M
  snd : 1 ≤ N
  spare : y*T ≤ M*N
  short : y < T^k

def indexSet (low : Bool) (y z T M N : ℝ) (k : ℕ) :=
  (words k ×ˢ (base M ×ˢ base N)).filter
    (fun r ↦ Valid low y z T M r.1 (code r.2.1) (code r.2.2))

theorem mem_indexSet :
    (w,m,n) ∈ indexSet low y z T M N k ↔
    (w ∈ words k ∧ m ∈ base M ∧ n ∈ base N) ∧ Valid low y z T M w (code m) (code n) := by
  simp only [indexSet,mem_filter,mem_product]

theorem of_index (hi : (w,m,n) ∈ indexSet low y z T M N k) :
    ∃ s, Good low y z s ∧ scatter T M s = ⟨w,code m,code n⟩ ∧ s.prod = m*n := by
  obtain ⟨⟨_,hm,hn⟩,s,hs,he⟩ := mem_indexSet.mp hi
  refine ⟨s,hs,he,?_⟩
  have hh := (scatter_parts T M s).2.2
  rw [he] at hh
  change (code m).prod*(code n).prod = s.prod at hh
  rw [code_prod (mem_Ioc.mp hm).1,code_prod (mem_Ioc.mp hn).1] at hh
  exact hh.symm

theorem index_product (hi : (w,m,n) ∈ indexSet low y z T M N k) :
    m*n ∈ rosserSet low y z := by
  obtain ⟨s,hs,_,he⟩ := of_index hi
  exact support_iff.mpr ⟨s,hs,he⟩

theorem index_unique (hi : (w,m,n) ∈ indexSet low y z T M N k)
    (hj : (w',i,j) ∈ indexSet low y z T M N k) (he : m*n = i*j) :
    (w,m,n) = (w',i,j) := by
  obtain ⟨s,hs,h₁,h₂⟩ := of_index hi
  obtain ⟨t,ht,h₃,h₄⟩ := of_index hj
  obtain rfl := hs.unique ht (by rw [h₂,h₄,he])
  have e := h₁.symm.trans h₃
  obtain ⟨hw,hm,hn⟩ := Split.mk.inj e
  have eu := congrArg List.prod hm
  have ev := congrArg List.prod hn
  have hu := (mem_indexSet.mp hi).1.2
  have hv := (mem_indexSet.mp hj).1.2
  rw [code_prod (mem_Ioc.mp hu.1).1,code_prod (mem_Ioc.mp hv.1).1] at eu
  rw [code_prod (mem_Ioc.mp hu.2).1,code_prod (mem_Ioc.mp hv.2).1] at ev
  rw [hw,eu,ev]

theorem Room.index (h : Room low y z T M N k) (hs : Good low y z s) :
    ((scatter T M s).word,(scatter T M s).fst.prod,(scatter T M s).snd.prod) ∈
      indexSet low y z T M N k := by
  obtain ⟨hu,hv,_⟩ := scatter_parts T M s
  have h₁ := hs.ordered.sub hu
  have h₂ := hs.ordered.sub hv
  obtain ⟨hm,hn⟩ := scatter_bounds hs h.toLevel h.cutoff h.fst h.snd h.spare
  rw [mem_indexSet,mem_base (zero_le_one.trans h.fst),mem_base (zero_le_one.trans h.snd),
    mem_words,h₁.code_eq,h₂.code_eq]
  refine ⟨⟨?_,⟨Nat.cast_pos.mpr h₁.positive,hm⟩,Nat.cast_pos.mpr h₂.positive,hn⟩,s,hs,rfl⟩
  by_contra! hlen
  have hle := (scatter_length hs.ordered h.cutoff M).trans (h.toLevel.cap hs)
  exact h.short.not_ge ((pow_le_pow_right₀ h.cutoff hlen.le).trans hle)

theorem Room.sum (h : Room low y z T M N k) {E : Type*} [AddCommMonoid E] (f : ℕ → E) :
    ∑ d ∈ rosserSet low y z, f d = ∑ w ∈ words k, ∑ m ∈ base M, ∑ n ∈ base N,
      if Valid low y z T M w (code m) (code n) then f (m*n) else 0 := by
  symm
  have he : ∑ r ∈ indexSet low y z T M N k, f (r.2.1*r.2.2) =
      ∑ d ∈ rosserSet low y z, f d := by
    refine sum_bij (fun r _ ↦ r.2.1*r.2.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨w,m,n⟩ hi
      exact index_product hi
    · rintro ⟨w,m,n⟩ hi ⟨v,i,j⟩ hj
      exact index_unique hi hj
    intro d hd
    obtain ⟨s,hs,rfl⟩ := support_iff.mp hd
    exact ⟨_,h.index hs,(scatter_parts T M s).2.2⟩
  rw [indexSet,sum_filter,sum_product] at he
  rw [← he]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_product]

end Rosser

end
end
end Axes
