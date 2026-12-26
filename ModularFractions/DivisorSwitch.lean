module

public import ModularFractions.HarmonicComparison
public import ModularFractions.FractionScale
public import ModularFractions.NonzeroOrthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact complementary-divisor identity, with both omitted frequencies -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

open intervalIntegral Filter
open scoped Topology

variable {W : ℝ → ℝ} {C B K : ℝ} {P : ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℕ × ℤ} {q : ℕ}

variable {m : ℕ} {Q : ℝ}

theorem Cutoff.in_segment (h : Cutoff C W) (hb : 0 < B) (hx : W (m/B) ≠ 0) :
    m ∈ segment C B := by
  rw [mem_segment h.pos.le hb]
  refine ⟨?_, ((div_lt_iff₀ hb).mp (h.support _ hx).2).le⟩
  by_contra ht
  rw [Nat.eq_zero_of_not_pos ht,Nat.cast_zero,zero_div] at hx
  exact (h.active hx).false

def piece (C : ℝ) (W : ℝ → ℝ) (Q : ℝ) (m : ℕ) :=
  ∑ q ∈ segment C Q with q ∣ m, W (q/Q)

theorem Cutoff.piece_eq (h : Cutoff C W) (hq : 0 < Q) (hm : 0 < m) :
    piece C W Q m = ∑ q ∈ m.divisors, W (q/Q) := by
  refine sum_subset (fun q hh ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp hh).2,hm.ne'⟩) ?_
  intro q hq' hn
  by_contra he
  exact hn (mem_filter.mpr ⟨h.in_segment hq he, Nat.dvd_of_mem_divisors hq'⟩)

theorem Cutoff.change_divisor (h : Cutoff C W) (hq : 0 < Q) (hm : 0 < m) :
    piece C W Q m = piece C (turned W) (m/Q) m := by
  rw [h.piece_eq hq hm, h.reciprocal.piece_eq (by positivity) hm,
    ← Nat.sum_div_divisors m (fun q ↦ W (q/Q))]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd' := Nat.pos_of_mem_divisors hd
  rw [turned,inv_div,Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
  congr 1
  ring

def switchSum (C : ℝ) (W : ℝ → ℝ) (Q : ℝ) (p : ι → ℕ × ℤ) :=
  ∑ q ∈ segment C Q, (W (q/Q):ℂ) *
    (if (denProduct p).Coprime q then nonzeroMean p q else 0)

theorem switchSum_eq (hp : Reduced p) (h : Cutoff C W) (hq : 0 < Q) :
    switchSum C W Q p =
      ↑(piece C W Q (topSum p).natAbs - harmonicGrid C W Q (denProduct p)) := by
  simp only [switchSum,piece,harmonicGrid,sum_filter,Complex.ofReal_sub,Complex.ofReal_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun q hh ↦ ?_
  simp only [first_zero ((mem_segment h.pos.le hq).mp hh).1 hp, Int.natCast_dvd]
  split_ifs <;> push_cast <;> ring

def shiftedSum (C : ℝ) (W : ℝ → ℝ) (Q : ℝ) (p : ι → ℕ × ℤ) :=
  switchSum C (turned W) ((topSum p).natAbs / Q) p

theorem divisor_switch [Nonempty ι] (hp : Reduced p) (h : Cutoff C W) (hq : 0 < Q) :
    switchSum C W Q p - shiftedSum C W Q p =
      ↑(harmonicInverse C W ((topSum p).natAbs / Q) (denProduct p) -
        harmonicGrid C W Q (denProduct p)) := by
  have hm := Int.natAbs_pos.mpr hp.nonzero
  rw [switchSum_eq hp h hq, shiftedSum, switchSum_eq hp h.reciprocal (by positivity),
    h.change_divisor hq hm, harmonic_inverse_eq]
  push_cast
  ring

/-- Radius cost with the continuous convention at the origin. -/
def divisorLoss (Q : ℝ) (m : ℤ) := if m = 0 then (1:ℝ) else min 1 (Q / |(m:ℝ)|)

theorem divisorLoss_eq {m : ℤ} (hm : m ≠ 0) :
    divisorLoss Q m = harmonicLoss (m.natAbs / Q) := by
  have he : |(m:ℝ)| = (m.natAbs:ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [divisorLoss, ite_eq_right hm, harmonicLoss, one_div, inv_div, he]

theorem divisorLoss_nonneg (hq : 0 < Q) (m : ℤ) : 0 ≤ divisorLoss Q m := by
  unfold divisorLoss
  split <;> positivity

/-- Uniform in the length of the list and the primitive fractions. -/
theorem Cutoff.divisor_error (h : Cutoff C W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, 0 < k → ∀ p : Fin k → ℕ × ℤ, Reduced p →
      ∀ Q : ℝ, 0 < Q →
        ‖switchSum C W Q p - shiftedSum C W Q p‖ ≤
          (denProduct p).divisors.card * K * (1/Q + divisorLoss Q (topSum p)) := by
  obtain ⟨K,hk,he⟩ := h.switch_loss
  refine ⟨K,hk,?_⟩
  intro k hk' p hp Q hq
  let : Nonempty (Fin k) := ⟨⟨0,hk'⟩⟩
  have hm := Int.natAbs_pos.mpr hp.nonzero
  rw [divisor_switch hp h hq,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    divisorLoss_eq hp.nonzero]
  exact he _ hp.den_pos Q _ hq (by positivity)

end
end
end Axes
