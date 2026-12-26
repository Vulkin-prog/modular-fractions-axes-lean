module

public import ModularFractions.Window
public import ModularFractions.Multiples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real frequency and noncentral products in Lemma 5.2 -/

namespace Axes
open Finset Real

@[expose] public section
noncomputable section

def nearestProd (θ : ℝ) (n : ℕ) : ℤ := n * round (θ/n)

def deviation (θ : ℝ) (n : ℕ) : ℝ := θ - nearestProd θ n

theorem deviation_abs (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    |deviation θ n| = n * nearDist (θ/n) := by
  rw [deviation, nearestProd, Int.cast_mul,Int.cast_natCast, nearDist,
    show θ - (n:ℝ) * ↑(round (θ/n)) = n*(θ/n - ↑(round (θ/n))) by
      rw [mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)],
    abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]

namespace Shape

variable {s : Shape} {Y L θ : ℝ} {n : ℕ}

theorem dyad_count (s : Shape) : ((dyad s.N).card : ℝ) ≤ 2*s.N := by
  simpa only [Nat.cast_one,div_one] using count_multiples (S := dyad s.N)
    (by decide : 0 < 1) (show 0 ≤ 2*s.N by have := s.Npos; positivity)
    (fun _ hi ↦ ⟨den_pos hi,one_dvd _,den_upper hi⟩)

theorem deviation_small (hn : n ∈ dyad s.N) (θ : ℝ) : |deviation θ n| ≤ s.N := by
  rw [deviation_abs θ (den_pos hn)]
  exact (mul_le_mul (den_upper hn) (nearDist_half _) (abs_nonneg _)
    (by have := s.Npos; positivity)).trans_eq (by ring)

theorem prod_small (hy : 2 ≤ Y) (hs : s.N ≤ Y) (hn : n ∈ dyad s.N)
    (ht : |θ| ≤ Y^2) : |(nearestProd θ n : ℝ)| ≤ Y^(4:ℝ) := by
  have he := abs_sub θ (deviation θ n)
  rw [deviation,sub_sub_cancel] at he
  have h1 : Y ≤ Y^2 := by nlinarith
  have h2 : 2 ≤ Y^2 := hy.trans h1
  refine (he.trans (add_le_add ht ((deviation_small hn _).trans (hs.trans h1)))).trans ?_
  rw [← two_mul, ← rpow_natCast Y 2, ← show (2:ℝ)+(2:ℝ) = 4 by norm_num,
    rpow_add (by linarith : 0 < Y)]
  norm_num
  nlinarith

theorem sum_gap_product {I : ℕ → Finset ℤ}
    (hi : ∀ i ∈ dyad s.N, Window s.Z (I i)) (hn : n ∈ dyad s.N) (θ : ℝ) :
    ‖intervalSum (I n) (θ/n)‖ * |deviation θ n| ≤ 2*s.N := by
  rw [deviation_abs _ (den_pos hn),mul_left_comm]
  have he := (hi n hn).sum_gap (θ/n)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [he])).trans (den_upper hn)

theorem noncentral (h : Allowance Y 4 L) (hs : s.N ≤ Y) (ht : |θ| ≤ Y^2)
    {I : ℕ → Finset ℤ} (hi : ∀ i ∈ dyad s.N, Window s.Z (I i)) :
    ∑ n ∈ dyad s.N with nearestProd θ n ≠ 0, ‖intervalSum (I n) (θ/n)‖ ≤ 8*L^2*s.N := by
  let T := (dyad s.N).filter fun n ↦ nearestProd θ n ≠ 0
  have hn := s.Npos
  have hz := s.Zpos
  have hl := h.pos
  have hcost : 2*L*(2*s.Z + 2*s.N*L) ≤ 8*L^2*s.N := by
    have hu := s.length.trans (le_mul_of_one_le_right hn.le h.one)
    linarith only [mul_le_mul_of_nonneg_left hu hl.le]
  refine le_trans ?_ hcost
  apply product_grid (S := T) (d := deviation θ) h (by positivity) (by positivity) _ _ _
    (nearestProd θ) id
  · exact Function.injective_id.injOn
  · exact fun _ _ ↦ dvd_mul_right _ _
  · intro i hmem
    obtain ⟨hin,he⟩ := mem_filter.mp hmem
    exact ⟨he,prod_small h.scale hs hin ht⟩
  · intro i _ j _ he
    exact Int.cast_injective (sub_right_injective he)
  · intro i hmem
    exact (deviation_small (mem_filter.mp hmem).1 _).trans (by linarith)
  · intro i hmem
    have hi' := (mem_filter.mp hmem).1
    exact ⟨norm_nonneg _, (hi i hi').sum_cap s.one _, sum_gap_product hi hi' θ⟩
  · intro i _ j _
    exact ⟨nearestProd θ j - nearestProd θ i, by rw [deviation,deviation,Int.cast_sub]; ring⟩

end Shape

end
end
end Axes
