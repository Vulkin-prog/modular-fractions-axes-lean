module

public import ModularFractions.Residues
public import ModularFractions.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The shorter row system for a fixed divisor of r -/

namespace Axes
open Finset

@[expose] public section
noncomputable section

def rough (p₀ n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p₀ < p

def Shape.RoughRows (s : Shape) (p₀ : ℕ) (a : ArrayRows) : Prop :=
  ∀ n ∈ dyad s.N, ¬ rough p₀ n → a n = 0

def restrictRows (r f : ℕ) (a : ArrayRows) : ArrayRows :=
  fun m ↦ if f.Coprime m then stride f (a (r*m)) else 0

structure Short (s : Shape) (r : ℕ) : Prop where
  positive : 0 < r
  short : (r:ℝ) ≤ s.N/s.Z

namespace Short

variable {s : Shape} {r f m : ℕ} {a : ArrayRows}

theorem length (h : Short s r) : s.Z ≤ s.N/r := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr h.positive),mul_comm]
  exact (le_div_iff₀ s.Zpos).mp h.short

/-- Clip the height at one too. When f exceeds H the new row vanishes,
so all divisors can be summed in a single formula. -/
def shape (h : Short s r) (f : ℕ) : Shape where
  N := s.N/r
  H := max 1 (s.H/f)
  Z := max 1 (s.Z/f)
  one := le_max_left _ _
  length := max_le (s.one.trans h.length)
    ((by
      rcases Nat.eq_zero_or_pos f with h0 | hp
      · rw [h0,Nat.cast_zero,div_zero]
        exact s.Zpos.le
      exact div_le_self s.Zpos.le (Nat.one_le_cast.mpr hp) : s.Z/f ≤ s.Z).trans h.length)
  height := max_le_max le_rfl (div_le_div_of_nonneg_right s.height (Nat.cast_nonneg _))

theorem mem (h : Short s r) (f : ℕ) :
    m ∈ dyad (h.shape f).N ↔ r*m ∈ dyad s.N := by
  rw [mem_dyad (h.shape f).Npos.le, mem_dyad s.Npos.le,Nat.cast_mul]
  change s.N/r < (m:ℝ) ∧ (m:ℝ) ≤ 2*(s.N/r) ↔ _
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr h.positive
  rw [div_lt_iff₀ hp, ← mul_div_assoc,le_div_iff₀ hp,mul_comm (m:ℝ)]

theorem new_rows (h : Short s r) (ha : s.Rows a) (hf : 0 < f) :
    (h.shape f).Rows (restrictRows r f a) := by
  intro i hi
  have hr := (ha (r*i) ((h.mem f).mp hi)).stride hf
  unfold restrictRows
  split
  · exact ⟨hr.variation,hr.diameter,fun j hj ↦
      ⟨(hr.support _ hj).1,(hr.support _ hj).2.trans (le_max_right _ _)⟩⟩
  · exact row_zero _ _

theorem new_rough (h : Short s r) {p₀ : ℕ} (ha : s.RoughRows p₀ a) (f : ℕ) :
    (h.shape f).RoughRows p₀ (restrictRows r f a) := by
  intro i hi hne
  have hh : ¬rough p₀ (r*i) := fun he ↦ hne (fun p hp hd ↦ he p hp (dvd_mul_of_dvd_right hd _))
  simp [restrictRows,ha _ ((h.mem f).mp hi) hh, show stride f 0 = 0 by rfl]

theorem H_le (h : Short s r) (hf : 0 < f) : (h.shape f).H ≤ s.H :=
  max_le s.Hone (div_le_self s.Hpos.le (Nat.one_le_cast.mpr hf))

theorem N_le (h : Short s r) (f : ℕ) : (h.shape f).N ≤ s.N :=
  div_le_self s.Npos.le (Nat.one_le_cast.mpr h.positive)

theorem Z_le (h : Short s r) (hf : 0 < f) : (h.shape f).Z ≤ s.Z :=
  max_le s.one (div_le_self s.Zpos.le (Nat.one_le_cast.mpr hf))

theorem ratio_le (h : Short s r) (f : ℕ) : (h.shape f).H / (h.shape f).Z ≤ s.H / s.Z := by
  change max 1 (s.H/f) / max 1 (s.Z/f) ≤ _
  rw [← max_div_div_right (by positivity : 0 ≤ max 1 (s.Z/f))]
  refine max_le ?_ (rescale s.H s.Z f s.Hpos.le s.Zpos)
  exact (div_le_self zero_le_one (le_max_left _ _)).trans ((one_le_div s.Zpos).mpr s.height)

theorem theta_eq (h : Short s r) (hf : 0 < f) (hf' : (f:ℝ) ≤ s.H) (t : ℝ) :
    (h.shape f).theta t = s.theta t * f / r := by
  have hr := h.positive
  have hh := s.Hpos
  change t*(s.N/r) / max 1 (s.H/f) = _
  rw [max_eq_right ((one_le_div (by positivity)).mpr hf'),Shape.theta]
  field_simp

end Short

end
end
end Axes
