module

public import ModularFractions.FractionLists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 5.2 by finite positive kernels -/

namespace Axes
open Finset PrimeVariance Real

@[expose] public section
noncomputable section

namespace Shape

variable {k : ℕ} {s : Shape} {I : Fin k → ℕ → Finset ℤ} {Y B L : ℝ}

theorem count_scaled (h : Allowance Y 4 B) (hs : s.N ≤ Y)
    (hl : 1 ≤ L) (hu : L ≤ Y) (hk : 0 < k)
    (hi : ∀ i, ∀ n ∈ dyad s.N, Window s.Z (I i n)) :
    ((s.nearLists I L).card : ℝ) ≤
      16 * (32:ℝ)^k * B^(2*k+2) * ((s.Z*s.N)^k * s.H / (s.Z*L) + s.N^k) := by
  let M := ((sampleRange L).card : ℝ)
  let C := (32*B^2)^k * (s.Z*s.N)^k * s.H / s.Z
  let D := (32*B^2)^k * s.N^k
  have hn := s.Npos
  have hz := s.Zpos
  have hh := s.Hpos
  have hm : 0 < M := (zero_lt_one.trans_le hl).trans_le (sample_size L)
  have he : ((s.nearLists I L).card : ℝ) * M^2 ≤
      4 * (M^2 * (C * (4*B^2)/L + D)) := by
    refine (count_sample (s.lists I) s.y hl).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (weighted_sample_bound h hl hu (D := D) (show 0 ≤ C by
        unfold C; positivity))) (by norm_num))
    exact sum_le_sum fun j hj ↦ sum_le_sum fun k' hk' ↦
      (lists_fourier h hs ((sample_diff hl hj hk').trans hu) hi).trans (s.profile_pow _ h.one hk)
  have he' : ((s.nearLists I L).card : ℝ) ≤ 4 * (C * (4*B^2)/L + D) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
    exact he.trans_eq (by ring)
  have hd : 4*D ≤ 16*B^2*D :=
    mul_le_mul_of_nonneg_right (by nlinarith [h.one] : 4 ≤ 16*B^2)
      (by unfold D; positivity)
  refine he'.trans ?_
  rw [mul_add 4]
  refine (add_le_add le_rfl hd).trans_eq ?_
  unfold C D
  rw [pow_add,pow_mul,mul_pow]
  ring

end Shape

/-- A stronger form with arbitrary integer intervals of diameter at most Z.
Their position is unrestricted. A list of length one is also allowed. -/
theorem proximity {A ε : ℝ} (hA : 1 ≤ A) (he : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y L : ℝ), 2 ≤ Y → s.N ≤ Y →
      1 ≤ L → L ≤ Y^A → ∀ I : Fin k → ℕ → Finset ℤ,
        (∀ i, ∀ n ∈ dyad s.N, Window s.Z (I i n)) →
        ((s.nearLists I L).card : ℝ) ≤
          C * Y^ε * ((s.Z*s.N)^k * s.H / (s.Z*L) + s.N^k) := by
  have ha := zero_lt_one.trans_le hA
  obtain ⟨K,hk',hb⟩ := Allowance.absorb (by norm_num : (2:ℝ) ≤ 4)
    (show (0:ℝ) < ((2*k+2:ℕ):ℝ) by positivity) (div_pos he ha)
  have hk0 := zero_lt_one.trans_le hk'
  refine ⟨16 * (32:ℝ)^k * K, by positivity, ?_⟩
  intro s Y L hy hs hl hu I hi
  have hy1 : 1 ≤ Y := by linarith
  have hy' := self_le_rpow_of_one_le hy1 hA
  obtain ⟨B,h,hd⟩ := hb (Y^A) (hy.trans hy')
  rw [rpow_natCast,← rpow_mul (by linarith : 0 ≤ Y), mul_div_cancel₀ _ ha.ne'] at hd
  refine (Shape.count_scaled h (hs.trans hy') hl hu hk hi).trans ?_
  have hn := s.Npos
  have hz := s.Zpos
  have hh := s.Hpos
  have hl' := zero_lt_one.trans_le hl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc (16 * _ : ℝ) K]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- Lemma 5.2 with real intervals, order-convexity, and the original height restriction. -/
theorem count_near {A ε : ℝ} (hA : 1 ≤ A) (he : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Shape) (Y L : ℝ), 2 ≤ Y → s.N ≤ Y →
      1 ≤ L → L ≤ Y^A → ∀ I : Fin k → ℕ → Set ℝ,
        (∀ i, ∀ n ∈ dyad s.N, (I i n).OrdConnected ∧ I i n ⊆ Set.Icc (-s.H) s.H ∧
          ∀ x ∈ I i n, ∀ y ∈ I i n, x-y ≤ s.Z) →
        ((s.nearLists (fun i n ↦ integerPoints s.H (I i n)) L).card : ℝ) ≤
          C * Y^ε * ((s.Z*s.N)^k * s.H / (s.Z*L) + s.N^k) := by
  obtain ⟨C,hc,h⟩ := proximity hA he (k := k) (by omega)
  refine ⟨C,hc,fun s Y L hy hs hl hu I hi ↦ h s Y L hy hs hl hu _ ?_⟩
  exact fun i n hn ↦ real_window (hi i n hn).1 (hi i n hn).2.2 _

end
end
end Axes
