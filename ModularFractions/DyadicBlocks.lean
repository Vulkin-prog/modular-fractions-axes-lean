module

public import ModularFractions.IntervalSup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic decomposition including the integer one -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def indices (Y : ℝ) := range (Nat.log 2 ⌊Y⌋₊+1)
def strip (J : Finset ℕ) (j : ℕ) := J.filter (fun n ↦ Nat.log 2 n = j)

theorem mem_indices : j ∈ indices Y ↔ j ≤ Nat.log 2 ⌊Y⌋₊ := by
  rw [indices,mem_range,Nat.lt_succ_iff]

theorem index_le (hY : 1 ≤ Y) (hj : j ∈ indices Y) : (2:ℝ)^j ≤ Y := by
  have hn : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa)
  have he : 2^j ≤ ⌊Y⌋₊ :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_indices.mp hj)).trans
      (Nat.pow_log_le_self _ (by omega))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.le_floor_iff (show 0 ≤ Y by linarith)).mp he

theorem index_card (hY : 1 ≤ Y) (hy : Y ≤ X) :
    ((indices Y).card:ℝ) ≤ 1 + 2*log X := by
  have h := Real.log_le_log (by positivity)
    ((index_le hY (mem_indices.mpr le_rfl)).trans hy)
  rw [Real.log_pow] at h
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at ht
  rw [indices,card_range,Nat.cast_add,Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith)
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊Y⌋₊))]

theorem mem_strip : i ∈ strip J j ↔ i ∈ J ∧ Nat.log 2 i = j := mem_filter

theorem strip_decomp {ι : Type*} [AddCommMonoid ι] (hJ : J ⊆ base Y) (f : ℕ → ι) :
    (∑ i ∈ J, f i) = ∑ j ∈ indices Y, ∑ i ∈ strip J j, f i :=
  (sum_fiberwise_of_maps_to (g := Nat.log 2)
    (fun _ hi ↦ mem_indices.mpr (Nat.log_mono_right (mem_Ioc.mp (hJ hi)).2)) f).symm

theorem strip_piece (hJ : Segment Y J) (j : ℕ) : Piece ((2:ℝ)^j) (strip J j) := by
  constructor
  · constructor
    · intro i hi
      obtain ⟨hi',rfl⟩ := mem_strip.mp hi
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
      rw [pow_succ'] at hh
      exact (mem_base (by positivity)).mpr ⟨by exact_mod_cast (mem_Ioc.mp (hJ.sub hi')).1,
        by exact_mod_cast hh.le⟩
    intro i hi r hr k hk hk'
    obtain ⟨hi',hi''⟩ := mem_strip.mp hi
    obtain ⟨hr',hr''⟩ := mem_strip.mp hr
    exact mem_strip.mpr ⟨hJ.between i hi' r hr' k hk hk',le_antisymm
      ((Nat.log_mono_right hk').trans_eq hr'') (hi''.symm.le.trans (Nat.log_mono_right hk))⟩
  intro i hi
  obtain ⟨hi',rfl⟩ := mem_strip.mp hi
  exact_mod_cast Nat.pow_log_le_self 2 (mem_Ioc.mp (hJ.sub hi')).1.ne'

end Bilinear

end
end
end Axes
