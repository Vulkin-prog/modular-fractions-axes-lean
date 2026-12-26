module

public import ModularFractions.Shorten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short-scale comparisons for the moment estimate -/

namespace Axes
open Real

@[expose] public section
noncomputable section

namespace Shape

def scale (s : Shape) (Q T : ℝ) := 2+Q+s.H+s.N+T

def budget (s : Shape) (Q T : ℝ) (k : ℕ) :=
  if k = 0 then Q else
    (s.Z*s.N)^k * (Q + s.N^k + s.H*s.N^(2*k)/(s.Z*Q*T))

def root (x : ℝ) (j : ℕ) := x ^ (j:ℝ)⁻¹

def cost (s : Shape) (Q T η : ℝ) (k : ℕ) :=
  (s.scale Q T * s.N)^η * root (s.budget Q T k) (2*k)

theorem scale_two (s : Shape) {Q T : ℝ} (hq : 0 < Q) (ht : 0 < T) : 2 ≤ s.scale Q T := by
  unfold scale
  linarith [s.Hpos,s.Npos]

theorem scale_pos (s : Shape) {Q T : ℝ} (hq : 0 < Q) (ht : 0 < T) : 0 < s.scale Q T :=
  lt_of_lt_of_le (by norm_num) (s.scale_two hq ht)

theorem budget_pos (s : Shape) {Q T : ℝ} (hq : 0 < Q) (ht : 0 < T) (k : ℕ) :
    0 < s.budget Q T k := by
  have hn := s.Npos
  have hh := s.Hpos
  have hz := s.Zpos
  unfold budget
  split <;> positivity

theorem cost_pos (s : Shape) {Q T : ℝ} (hq : 0 < Q) (ht : 0 < T) (η : ℝ) (k : ℕ) :
    0 < s.cost Q T η k := by
  have hh := s.scale_pos hq ht
  have hb := s.budget_pos hq ht k
  have hn := s.Npos
  unfold cost root
  positivity

end Shape

namespace Short

variable {s : Shape} {r f k : ℕ} {Q T η : ℝ}

theorem scale_le (h : Short s r) (hf : 0 < f) (Q T : ℝ) :
    (h.shape f).scale Q T ≤ s.scale Q T := by
  unfold Shape.scale
  linarith only [h.H_le hf,h.N_le f]

theorem budget_le (h : Short s r) (hf : 0 < f) (hk : 0 < k)
    (hq : 0 < Q) (ht : 0 < T) :
    (r:ℝ)^k * (h.shape f).budget Q T k ≤ s.budget Q T k := by
  have hr := h.positive
  have hn := s.Npos
  have hz := s.Zpos
  have hh := s.Hpos
  have hn' := (h.shape f).Npos
  have hz' := (h.shape f).Zpos
  have hh' := (h.shape f).Hpos
  have he : (r:ℝ)*((h.shape f).Z*(h.shape f).N) ≤ s.Z*s.N := by
    rw [mul_left_comm, show (h.shape f).N = s.N/r from rfl, mul_div_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (h.Z_le hf) hn.le
  have he' : (h.shape f).H*(h.shape f).N^(2*k)/((h.shape f).Z*Q*T) ≤
      s.H*s.N^(2*k)/(s.Z*Q*T) := by
    refine le_trans (le_of_eq ?_) (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul (h.ratio_le f) (pow_le_pow_left₀ hn'.le (h.N_le f) (2*k))
        (by positivity) (by positivity)) (by positivity : 0 ≤ Q*T)) (le_of_eq ?_))
    all_goals field_simp
  simp only [Shape.budget,ite_eq_right hk.ne']
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _)
    (add_le_add (add_le_add le_rfl (pow_le_pow_left₀ hn'.le (h.N_le f) _)) he')
    (by positivity) (by positivity)

theorem root_le (h : Short s r) (hf : 0 < f) (hk : 0 < k)
    (hq : 0 < Q) (ht : 0 < T) :
    (r:ℝ)^(1/2:ℝ) * Shape.root ((h.shape f).budget Q T k) (2*k) ≤
      Shape.root (s.budget Q T k) (2*k) := by
  have hr := h.positive
  have hn := (h.shape f).budget_pos hq ht k
  have hn' := s.budget_pos hq ht k
  have he : 2*k ≠ 0 := by omega
  unfold Shape.root
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) he).mp
  rw [mul_pow,rpow_inv_natCast_pow hn.le he,rpow_inv_natCast_pow hn'.le he,
    pow_mul,← rpow_mul_natCast (Nat.cast_nonneg _),show (1/2:ℝ) * (↑(2:ℕ):ℝ) = 1 by norm_num,
    rpow_one]
  exact h.budget_le hf hk hq ht

theorem cost_le (h : Short s r) (hf : 0 < f) (hk : 0 < k)
    (hq : 0 < Q) (ht : 0 < T) (he : 0 ≤ η) :
    (h.shape f).cost Q T η k ≤
      s.cost Q T η k * (r:ℝ)^(-(1/2:ℝ)-η) := by
  have hr := h.positive
  have hr' : 0 < (r:ℝ) := by positivity
  have hn := (h.shape f).Npos
  have hs := (h.shape f).scale_pos hq ht
  have hp := (h.shape f).budget_pos hq ht k
  have hu : (r:ℝ) * ((h.shape f).scale Q T * (h.shape f).N) ≤ s.scale Q T * s.N := by
    rw [mul_left_comm, show (h.shape f).N = s.N/r from rfl, mul_div_cancel₀ _ hr'.ne']
    exact mul_le_mul_of_nonneg_right (h.scale_le hf Q T) s.Npos.le
  have hv := rpow_le_rpow (mul_nonneg hr'.le (mul_nonneg hs.le hn.le)) hu he
  rw [Real.mul_rpow hr'.le (mul_nonneg hs.le hn.le)] at hv
  rw [show -(1/2:ℝ)-η = -(1/2+η) by ring, rpow_neg hr'.le,← div_eq_mul_inv,
    rpow_add hr',le_div_iff₀ (by positivity)]
  have he' : 0 ≤ Shape.root ((h.shape f).budget Q T k) (2*k) := rpow_nonneg hp.le _
  have hx := s.scale_pos hq ht
  have hy := s.Npos
  exact le_trans (le_of_eq (by unfold Shape.cost; ring))
    (mul_le_mul hv (h.root_le hf hk hq ht) (by positivity) (by positivity))

end Short

end
end
end Axes
