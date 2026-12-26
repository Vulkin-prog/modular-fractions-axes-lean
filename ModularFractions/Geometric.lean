module

public import ModularFractions.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The geometric sum estimate (geom) with variation -/

namespace Axes
open Finset PrimeVariance Real

@[expose] public section
noncomputable section

def nearDist (x : ℝ) := |x - round x|

theorem nearDist_half (x : ℝ) : nearDist x ≤ 1/2 := abs_sub_round x

theorem phase_shift (x : ℝ) (z : ℤ) : phase (x-z) = phase x := by
  rw [phase_sub, phase_eq_one.mpr (show ∃ a : ℤ, (z : ℝ) = a from ⟨z,rfl⟩),
    map_one,mul_one]

theorem phase_gap (x : ℝ) : 4 * nearDist x ≤ ‖phase x - 1‖ := by
  rw [← phase_shift x (round x), phase_ofReal, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  let d := x - (round x : ℝ)
  have he : |d * (2 * π) / 2| = nearDist x * π := by
    rw [show d * (2*π)/2 = d*π by ring, abs_mul, abs_of_pos pi_pos]
    rfl
  have hh : |d * (2 * π) / 2| ≤ π / 2 := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (nearDist_half x) pi_pos.le]
  have hs := mul_abs_le_abs_sin hh
  rw [he] at hs
  have ha : 2 / π * (nearDist x * π) = 2 * nearDist x := by field_simp
  rw [ha] at hs
  exact (le_of_eq (show 4 * nearDist x = 2 * (2 * nearDist x) by ring)).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))

def wave (S : Finset ℤ) (b : ℤ → ℂ) (α : ℝ) := ∑ i ∈ S, b i * phase (i * α)

def Supported (S : Finset ℤ) (b : ℤ → ℂ) : Prop := ∀ i, b i ≠ 0 → i ∈ S

variable {b : ℤ → ℂ} {S : Finset ℤ} {Z C : ℝ}

theorem Variation.wave_diff (h : Variation b C) (hs : Supported S b) (α : ℝ) :
    ‖phase α - 1‖ * ‖wave S b α‖ ≤ C := by
  let T := S ∪ S.image (fun i ↦ i - 1)
  have h1 : phase α * wave S b α = ∑ i ∈ T, b i * phase (((i:ℝ)+1) * α) := by
    rw [wave, mul_sum]
    refine Eq.trans (sum_congr rfl ?_) (sum_subset (subset_union_left (s₂ :=
      S.image (fun i ↦ i - 1))) ?_)
    · intro i _
      rw [add_mul, one_mul, phase_add]
      ring
    · intro i _ hi
      rw [not_not.mp (mt (hs i) hi),zero_mul]
  have h2 : wave S b α = ∑ i ∈ T, b (i+1) * phase (((i:ℝ)+1) * α) := by
    refine Eq.trans ?_ (sum_subset (show S.image (fun i ↦ i - 1) ⊆ T from
      subset_union_right) ?_)
    · rw [wave, sum_image (show Function.Injective (fun i : ℤ ↦ i-1) from
        fun _ _ he ↦ sub_left_injective he).injOn]
      exact sum_congr rfl fun _ _ ↦ by simp
    · intro i _ hi
      have hz : b (i+1) = 0 := by
        by_contra hb
        exact hi (mem_image.mpr ⟨i+1,hs _ hb,add_sub_cancel_right _ _⟩)
      rw [hz,zero_mul]
  rw [← norm_mul, sub_mul, one_mul, h1,h2, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h.edge_sum T))
  exact sum_le_sum fun _ _ ↦ by rw [← sub_mul,norm_mul, phase_norm, mul_one, norm_sub_rev]

/-- Multiplicative form also valid at integral frequencies. -/
theorem Variation.wave_gap (h : Variation b C) (hs : Supported S b) (α : ℝ) :
    4 * nearDist α * ‖wave S b α‖ ≤ C :=
  (mul_le_mul_of_nonneg_right (phase_gap _) (norm_nonneg _)).trans (h.wave_diff hs α)

theorem card_diameter (hz : 0 ≤ Z) (hd : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) - j ≤ Z) :
    (S.card : ℝ) ≤ 1 + Z := by
  obtain h | hs := S.eq_empty_or_nonempty
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  have hb : S ⊆ Icc (S.min' hs) (S.max' hs) :=
    fun i hi ↦ mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have hm := S.min'_le _ (S.max'_mem hs)
  refine (Nat.cast_le.mpr (card_le_card hb)).trans ?_
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [hd _ (S.max'_mem hs) _ (S.min'_mem hs)]

theorem Diameter.wave_le (hd : Diameter b Z) (hz : 0 ≤ Z)
    (hb : ∀ i, ‖b i‖ ≤ 1) (S : Finset ℤ) (α : ℝ) :
    ‖wave S b α‖ ≤ 1 + Z := by
  let U := S.filter fun i ↦ b i ≠ 0
  have he : wave U b α = wave S b α := by
    apply sum_subset (filter_subset _ _)
    intro i hi hu
    have hz' : b i = 0 := not_not.mp fun h ↦ hu (mem_filter.mpr ⟨hi,h⟩)
    rw [hz', zero_mul]
  rw [← he,wave]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ (1:ℝ)) fun i _ ↦ ?_).trans ?_)
  · simpa only [norm_mul,phase_norm,mul_one] using hb i
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact card_diameter hz fun i hi j hj ↦ hd i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

end
end
end Axes
