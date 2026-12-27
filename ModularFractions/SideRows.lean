module

public import ModularFractions.Endpoint
public import ModularFractions.BalancedGrain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common panel independent of every residue and grid translation -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def shortRow (b : ℕ) (β : ℕ → ℂ) (n : ℕ) (h : ℤ) : ℂ :=
  if h ≠ 0 ∧ |h| ≤ (b:ℤ) then β n / 5 else 0

def edges (b : ℕ) : Finset ℤ := {-(b:ℤ)-1,-1,0,(b:ℤ)}

theorem flat_away (hb : h ∉ edges b) (β : ℕ → ℂ) (n : ℕ) :
    shortRow b β n (h+1) = shortRow b β n h := by
  simp only [edges,mem_insert,mem_singleton] at hb
  simp only [shortRow,abs_le]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl


theorem shortRow_variation (hb : ∀ i, ‖β i‖ ≤ 1) (b n : ℕ) :
    Variation (shortRow b β n) 1 := by
  intro m S
  have hc : ‖β n / 5‖ ≤ (1:ℝ)/5 := by
    rw [norm_div]
    norm_num
    linarith [hb n]
  have hn (m : ℤ) : ‖shortRow b β n m‖ ≤ (1:ℝ)/5 := by
    rw [shortRow]
    split
    · exact hc
    · norm_num
  have hd (m : ℤ) : ‖shortRow b β n (m+1) - shortRow b β n m‖ ≤ (1:ℝ)/5 := by
    simp only [shortRow]
    split_ifs <;> simp only [sub_zero,zero_sub,sub_self,norm_neg,norm_zero] <;> first | exact hc | norm_num
  have ht : (edges b).card ≤ 4 := by
    unfold edges
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    simp
  rw [← sum_subset (inter_subset_left (s₂ := edges b)) (by
    intro i hi hin
    rw [flat_away (show i ∉ edges b from fun h ↦ hin (mem_inter.mpr ⟨hi,h⟩)),sub_self,norm_zero])]
  have hj : ((S ∩ edges b).card:ℝ) ≤ 4 := by
    exact_mod_cast (card_le_card inter_subset_right).trans ht
  refine (add_le_add (hn _) (sum_le_sum (s := S ∩ edges b) fun i _ ↦ hd i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith

theorem shortRow_panel (hb : ∀ i, ‖β i‖ ≤ 1) (N : ℝ) (b : ℕ) :
    Panel N b (shortRow b β) := by
  refine ⟨fun n _ ↦ shortRow_variation hb b n,?_⟩
  intro n _ h hn
  by_cases hh : h ≠ 0 ∧ |h| ≤ (b:ℤ)
  · exact ⟨hh.1,by exact_mod_cast hh.2⟩
  simp [shortRow,hh] at hn

def arc (z : ℤ) (i : ℕ) := (range i).image fun (t : ℕ) ↦ z+(t:ℤ)

theorem mem_arc : h ∈ arc z i ↔ z ≤ h ∧ h < z+i := by
  simp only [arc,mem_image,mem_range]
  constructor
  · rintro ⟨t,ht,rfl⟩
    omega
  · intro hh
    exact ⟨(h-z).toNat,by omega,by omega⟩

theorem arc_sum (z : ℤ) (i : ℕ) (f : ℤ → ℂ) :
    (∑ h ∈ arc z i, f h) = ∑ t ∈ range i, f (z+t) :=
  by
    rw [arc,sum_image]
    intro i _ j _ h
    dsimp at h
    omega

theorem arc_consecutive (z : ℤ) (i : ℕ) : Consecutive (arc z i) := by
  intro u hu v hv h hh hh'
  rw [mem_arc] at *
  omega

def sample (N : ℝ) (q : ℕ) (J : Finset ℕ) :=
  J.filter fun (n : ℕ) ↦ N ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*N ∧ n.Coprime q

def frac (q : ℕ) (z : ℤ) (n : ℕ) := (z:ℝ) * n.gcdA q/q

def maximum (N : ℝ) (b k : ℕ) (β : ℕ → ℂ) (q : ℕ) (z : ℤ) :=
  peak N b k (closed N (shortRow b β) q z)

theorem maximum_nn (N : ℝ) (b k : ℕ) (β : ℕ → ℂ) (q : ℕ) (z : ℤ) :
    0 ≤ maximum N b k β q z := by
  obtain ⟨_,hw⟩ := ranges_nonempty N b k
  exact (norm_nonneg _).trans (le_peak _ hw)

theorem row_side (hb : |h| ≤ (b:ℤ)) (β : ℕ → ℂ) (n q : ℕ) (z : ℤ) :
    β n * side (frac q z n) h =
    5 * (shortRow b β n h * phase (h*((z:ℝ)*n.gcdA q/q))) := by
  by_cases hh : h = 0
  · simp [side,shortRow,hh]
  simp only [side,shortRow,ite_eq_right hh,ite_eq_left (And.intro hh hb),frac]
  ring

end Bilinear

end
end
end Axes
