module

public import ModularFractions.Seed
public import Mathlib.Algebra.Order.Floor.Ring

/-! # The optimal even moment in §§1 and 10

The maximizing moment is chosen before the sieve lengths. A comparison of
arbitrary orders gives both optimality and the classification of all ties.
-/

namespace Axes

@[expose] public section

/-- Admissible moments in (1.1), with `u = 1 - ω`. -/
def Admissible (k : ℕ) (u : ℝ) : Prop :=
  2 ≤ k ∧ 2 ≤ (k + 3 : ℝ) * u ∧ (k + 2 : ℝ) * u ≤ 2

/-- The upper of the two orders at a common endpoint. -/
noncomputable def best (u : ℝ) := ⌊2/u - 2⌋₊

theorem best_spec {u : ℝ} (hu : 0 < u) (hm : u ≤ 1/2) : Admissible (best u) u := by
  have ha : 4 ≤ 2 / u := (le_div_iff₀ hu).mpr (by linarith)
  have hlo := Nat.floor_le (show 0 ≤ 2 / u - 2 by linarith)
  have hhi := Nat.lt_floor_add_one (2 / u - 2)
  unfold best
  exact ⟨Nat.le_floor (by push_cast; linarith), (div_le_iff₀ hu).mp (by linarith),
    (le_div_iff₀ hu).mp (by linarith)⟩

/-- A direct factorization, without summing the neighboring differences. -/
theorem gain_gap (j k u : ℝ) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    gain k u - gain j u =
      (j-k) * ((j*k+j+k-1)*u-(j+k-1)) / (j*(j-1)*(k*(k-1))) := by
  have hj₁ : 0 < j-1 := by linarith
  have hk₁ : 0 < k-1 := by linarith
  have hj₀ : 0 < j := by linarith
  have hk₀ : 0 < k := by linarith
  unfold gain
  field_simp
  ring

theorem numer_pos {k : ℕ} {u : ℝ} (h : Admissible k u) : 0 < (k+1:ℝ)*u-1 := by
  obtain ⟨hk, hl, hr⟩ := h
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  by_contra! h
  have : 0 ≤ (k-1:ℝ) * (1-(k+1:ℝ)*u) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (k+1:ℝ) by positivity)]

/-- The only equalities away from the maximizer are the two adjoining
choices at endpoints. -/
theorem optimal {k j : ℕ} {u : ℝ} (h : Admissible k u) (hj : 2 ≤ j) :
    gain j u ≤ gain k u ∧
    (gain j u = gain k u ↔ j = k ∨
      j = k+1 ∧ (k+3:ℝ)*u = 2 ∨ k = j+1 ∧ (k+2:ℝ)*u = 2) := by
  have a := numer_pos h
  obtain ⟨hk, hl, hr⟩ := h
  have k2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hd : 0 < (j:ℝ)*(j-1)*(k*(k-1)) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  rw [← sub_nonneg, eq_comm (a := gain j u), ← sub_eq_zero, gain_gap j k u j2 k2,
    div_eq_zero_iff, or_iff_left hd.ne', le_div_iff₀ hd, zero_mul, mul_eq_zero]
  rcases lt_trichotomy j k with hjk|rfl|hkj
  · have neg : (j:ℝ) - k < 0 := sub_neg.mpr (by exact_mod_cast hjk)
    have h₁ : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
    have h₂ : (k-1:ℝ)*(2-(k+2:ℝ)*u) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have h₃ := mul_nonneg (show 0 ≤ (k:ℝ)-j-1 by linarith) a.le
    refine ⟨mul_nonneg_of_nonpos_of_nonpos neg.le (by linarith), ?_⟩
    constructor
    · rintro (hh|hh)
      · linarith
      have hz : (k:ℝ)-j-1 = 0 := by
        by_contra hn
        have := mul_pos (lt_of_le_of_ne (by linarith : 0 ≤ (k:ℝ)-j-1) (Ne.symm hn)) a
        linarith
      have hz' : (k-1:ℝ)*(2-(k+2:ℝ)*u) = 0 := by
        rw [hz, zero_mul] at h₃
        linarith [congrArg (fun z => z * ((k+1:ℝ)*u-1)) hz]
      exact Or.inr (Or.inr ⟨by exact_mod_cast (show (k:ℝ)=j+1 by linarith),
        by linarith [(mul_eq_zero.mp hz').resolve_left (by linarith)]⟩)
    · rintro (h|⟨h,_⟩|⟨h₄,h₅⟩)
      · omega
      · omega
      right
      have hk' : (k:ℝ)=j+1 := by exact_mod_cast h₄
      rw [hk'] at h₅ ⊢
      linear_combination (j:ℝ) * h₅
  · simp
  · have pos : 0 < (j:ℝ)-k := sub_pos.mpr (by exact_mod_cast hkj)
    have h₁ : (k:ℝ)+1 ≤ j := by exact_mod_cast hkj
    have h₂ := mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sub_nonneg.mpr hl)
    have h₃ := mul_nonneg (show 0 ≤ (j:ℝ)-k-1 by linarith) a.le
    refine ⟨mul_nonneg pos.le (by linarith), ?_⟩
    constructor
    · rintro (hh|hh)
      · linarith
      have hz : (j:ℝ)-k-1 = 0 := by
        by_contra hn
        have := mul_pos (lt_of_le_of_ne (by linarith : 0 ≤ (j:ℝ)-k-1) (Ne.symm hn)) a
        linarith
      have hz' : (k:ℝ)*((k+3:ℝ)*u-2) = 0 := by
        linarith [congrArg (fun z => z * ((k+1:ℝ)*u-1)) hz]
      exact Or.inr (Or.inl ⟨by exact_mod_cast (show (j:ℝ)=k+1 by linarith),
        by linarith [(mul_eq_zero.mp hz').resolve_left (by linarith)]⟩)
    · rintro (h|⟨h₄,h₅⟩|⟨h,_⟩)
      · omega
      · right
        rw [show (j:ℝ)=k+1 by exact_mod_cast h₄]
        linear_combination (k:ℝ) * h₅
      · omega
end
end Axes
