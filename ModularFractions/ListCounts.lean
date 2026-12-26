module

public import ModularFractions.RadiusStrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the total measure of lists and their small numerators -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {p : Fin k → ℕ × ℤ} {Q Y L T c : ℝ}
  {I : Fin k → ℕ → Finset ℤ}

def Windows (s : Shape) (I : Fin k → ℕ → Finset ℤ) := ∀ i, ∀ n ∈ dyad s.N, Window s.Z (I i n)

theorem choices_card {J : ℕ → Finset ℤ}
    (hi : ∀ n ∈ dyad s.N, Window s.Z (J n)) :
    ((s.choices J).card:ℝ) ≤ 4 * (s.Z * s.N) := by
  refine (Nat.cast_le.mpr (card_biUnion_le (s := dyad s.N)
    (t := fun n ↦ (J n).image (Prod.mk n)))).trans ?_
  rw [Nat.cast_sum]
  have hb (n) (hn : n ∈ dyad s.N) : (((J n).image (Prod.mk n)).card : ℝ) ≤ 2*s.Z :=
    (Nat.cast_le.mpr card_image_le).trans ((card_diameter s.Zpos.le (hi n hn).width).trans
      (by linarith [s.one]))
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right s.dyad_count (by have := s.Zpos; positivity)).trans_eq (by ring)

theorem Windows.lists_card (hi : s.Windows I) :
    ((s.lists I).card:ℝ) ≤ 4^k * (s.Z*s.N)^k := by
  rw [lists, Fintype.card_piFinset, Nat.cast_prod, ← mul_pow]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (f := fun i ↦ ((s.choices (I i)).card:ℝ))
      (g := fun _ ↦ 4*(s.Z*s.N)) (fun _ _ ↦ Nat.cast_nonneg _)
      (fun i _ ↦ choices_card (hi i))

def coeff (k : ℕ) (L : ℝ) := 16 * (32:ℝ)^k * L^(2*k+2)

def listMass (s : Shape) (k : ℕ) := (s.Z*s.N)^k * s.H / s.Z

theorem listMass_pos (s : Shape) (k : ℕ) : 0 < s.listMass k := by
  have := s.Zpos
  have := s.Npos
  have := s.Hpos
  unfold listMass
  positivity

theorem Windows.total (hi : s.Windows I) (h : Allowance Y 4 L) :
    ((s.lists I).card:ℝ) ≤ coeff k L * s.listMass k := by
  have := s.Zpos
  have := s.Npos
  have := h.pos
  refine hi.lists_card.trans (mul_le_mul ?_ ?_ (by positivity) (by unfold coeff; positivity))
  · exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) ≤ 32) k).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one)))
  · rw [listMass, le_div_iff₀ s.Zpos]
    exact mul_le_mul_of_nonneg_left s.height (by positivity)

theorem Windows.near (hi : s.Windows I) (h : Allowance Y 4 L) (hs : s.N ≤ Y)
    (hk : 0 < k) (ht : 1 ≤ T) (hu : T ≤ Y) :
    ((s.nearLists I T).card : ℝ) ≤ coeff k L * s.listMass k / T + coeff k L * s.N^k := by
  refine (count_scaled h hs ht hu hk hi).trans_eq ?_
  simp only [coeff, listMass, mul_add, ← div_div, mul_div_assoc]

theorem Windows.at_radius (hi : s.Windows I) (h : Allowance Y 4 L) (hs : s.N ≤ Y)
    (hk : 0 < k) (hc : 1 ≤ c) (ht : 0 < T) (hu : T ≤ Y) :
    (({p ∈ s.lists I | |s.y p| ≤ c/T}).card:ℝ) ≤
      coeff k L * s.listMass k * c / T + coeff k L * s.N^k := by
  have hc' := zero_lt_one.trans_le hc
  by_cases hb : c ≤ T
  · have hh := hi.near h hs hk ((one_le_div hc').mpr hb)
      ((div_le_self ht.le hc).trans hu)
    rw [nearLists, one_div, inv_div, div_div_eq_mul_div] at hh
    exact hh
  have := h.pos
  have := s.Npos
  have := s.listMass_pos k
  refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    ((hi.total h).trans (le_add_of_le_of_nonneg ?_ (by unfold coeff; positivity)))
  rw [le_div_iff₀ ht]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge hb) (by unfold coeff; positivity)

end Shape

end
end
end Axes
