module

public import ModularFractions.SmallPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Placing large primes one by one and retaining two small-prime runs -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

structure Split where
  word : List Bool
  fst : List ℕ
  snd : List ℕ

namespace Split

def front (b : Bool) (p : ℕ) (r : Split) :=
  if b then mk (true::r.word) (p::r.fst) r.snd else mk (false::r.word) r.fst (p::r.snd)

def stop (M : ℝ) (s : List ℕ) : Split := ⟨[],(chop M s).1,(chop M s).2⟩

def Parts (r : Split) (s : List ℕ) :=
  r.fst.Sublist s ∧ r.snd.Sublist s ∧ r.fst.prod*r.snd.prod = s.prod

theorem stop_parts (M : ℝ) (s : List ℕ) : (stop M s).Parts s := by
  let u := (chop M s).1
  let v := (chop M s).2
  have he : u ++ v = s := chop_append _ _
  change u.Sublist s ∧ v.Sublist s ∧ u.prod*v.prod = s.prod
  exact ⟨he ▸ (List.prefix_append u v).sublist,he ▸ (List.suffix_append u v).sublist,
    (List.prod_append (l₁ := u) (l₂ := v)).symm.trans (congrArg List.prod he)⟩

theorem Parts.add {r : Split} (h : r.Parts s) (b : Bool) (p : ℕ) :
    (r.front b p).Parts (p::s) := by
  cases b
  · exact ⟨h.1.cons _,h.2.1.cons_cons _,by
      change r.fst.prod * (p::r.snd).prod = _
      rw [List.prod_cons,List.prod_cons,← h.2.2,mul_left_comm]⟩
  exact ⟨h.1.cons_cons _,h.2.1.cons _,by
    change (p::r.fst).prod * r.snd.prod = _
    rw [List.prod_cons,List.prod_cons,← h.2.2,mul_assoc]⟩

end Split

def scatter (T M : ℝ) : List ℕ → Split
  | [] => .stop M []
  | p :: s =>
    if (p:ℝ) ≤ T then .stop M (p::s)
    else if (p:ℝ) ≤ M then (scatter T (M/p) s).front true p
    else (scatter T M s).front false p

theorem scatter_parts (T M : ℝ) (s : List ℕ) : (scatter T M s).Parts s := by
  induction s generalizing M with
  | nil => exact Split.stop_parts _ _
  | cons p s ih =>
    rw [scatter]
    split_ifs
    · exact Split.stop_parts _ _
    · exact (ih _).add true p
    exact (ih _).add false p

theorem scatter_small (h : Small T s) (M : ℝ) : scatter T M s = .stop M s := by
  cases s with
  | nil => rfl
  | cons p s => rw [scatter,ite_eq_left (h _ List.mem_cons_self)]

theorem scatter_empty (h : Ordered s) (M T : ℝ) :
    (scatter T M s).word = [] ↔ Small T s := by
  cases s with
  | nil => simp [Small,scatter,Split.stop]
  | cons p s =>
    rw [small_cons h,scatter]
    split_ifs <;> simp_all [Split.stop,Split.front]

theorem scatter_length (hs : Ordered s) (ht : 1 ≤ T) (M : ℝ) :
    T^(scatter T M s).word.length ≤ (s.prod:ℝ) := by
  induction s generalizing M with
  | nil => simp [scatter,Split.stop]
  | cons p s ih =>
    by_cases hp : (p:ℝ) ≤ T
    · have he := (scatter_empty hs M T).mpr ((small_cons hs).mpr hp)
      rw [he,List.length_nil,pow_zero]
      exact Nat.one_le_cast.mpr hs.positive
    have hs' := hs.sub (List.sublist_cons_of_sublist p (List.Sublist.refl _))
    have ht' := zero_le_one.trans ht
    have he (m : ℝ) : T ^ ((scatter T m s).word.length+1) ≤ ((p::s).prod:ℝ) := by
      rw [List.prod_cons,Nat.cast_mul,pow_succ']
      exact mul_le_mul (le_of_not_ge hp) (ih hs' m) (by positivity) (by positivity)
    rw [scatter,ite_eq_right hp]
    split
    · exact he (M/p)
    exact he M

theorem stop_bounds (hs : Good low y z s) (h : Level low y z)
    (ht : 1 ≤ T) (hm : 1 ≤ M) (hn : 1 ≤ N) (hb : y*T ≤ M*N) (hc : Small T s) :
    (↑(Split.stop M s).fst.prod:ℝ) ≤ M ∧ (↑(Split.stop M s).snd.prod:ℝ) ≤ N := by
  have hf := chop_fits hs.ordered hm
  have hh := Split.stop_parts M s
  refine ⟨hf.1,hf.suffix (fun i hi ↦ hc i (hh.2.1.subset hi))
    (hs.ordered.sub hh.1).positive ?_ hn hb ht⟩
  rw [← Nat.cast_mul]
  exact (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) hh.2.2)).trans (h.cap hs)

theorem scatter_bounds (hs : Good low y z s) (h : Level low y z)
    (ht : 1 ≤ T) (hm : 1 ≤ M) (hn : 1 ≤ N) (hb : y*T ≤ M*N) :
    (↑(scatter T M s).fst.prod:ℝ) ≤ M ∧ (↑(scatter T M s).snd.prod:ℝ) ≤ N := by
  induction s generalizing M N low y z with
  | nil => simpa [scatter,Split.stop,chop] using And.intro hm hn
  | cons p s ih =>
    rw [scatter]
    split
    next hc => exact stop_bounds hs h ht hm hn hb ((small_cons hs.ordered).mpr hc)
    rw [Good] at hs
    have hp := (prime_of_mem_primesLT (rosserPrimes_subset hs.1)).pos
    have hd := h.step hs.1
    split
    next he =>
      have hh : y / p * T ≤ M / p * N := by
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hb (by positivity)
      obtain ⟨hl,hr⟩ := ih hs.2 hd.2 ((one_le_div (by positivity)).mpr he) hn hh
      refine ⟨?_,hr⟩
      change (↑(p :: (scatter T (M/p) s).fst).prod : ℝ) ≤ M
      rw [List.prod_cons,Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hl
    next he =>
      have hN : (p:ℝ) ≤ N := by
        have hcap : (p:ℝ)^2 ≤ M*N :=
          hd.1.trans ((le_mul_of_one_le_right (zero_le_one.trans h.size) ht).trans hb)
        apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hm)
        nlinarith
      have hh : y / p * T ≤ M * (N / p) := by
        rw [div_mul_eq_mul_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right hb (by positivity)
      obtain ⟨hl,hr⟩ := ih hs.2 hd.2 hm ((one_le_div (by positivity)).mpr hN) hh
      refine ⟨hl,?_⟩
      change (↑(p :: (scatter T M s).snd).prod : ℝ) ≤ N
      rw [List.prod_cons,Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hr

end Rosser

end
end
end Axes
