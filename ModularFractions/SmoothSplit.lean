module

public import ModularFractions.OneLabel
public import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting off the small-prime part of every denominator -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
open Signals
namespace Shape

variable {k j m r p₀ : ℕ} {a : ArrayRows} {s : Shape} {M : Average}
    {C D Q T B K Y Y₀ η ε δ H : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ}
    {Φ : ℝ → ℂ} {W : ℝ → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {c A L R u : ℝ}

theorem split_exists (p₀ n : ℕ) (hn : 0 < n) :
    ∃ r ∈ Nat.smoothNumbers (p₀+1), ∃ m, n = r*m ∧ rough p₀ m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hr : rough p₀ n
    · exact ⟨1,by simp [Nat.mem_smoothNumbers],n,(one_mul n).symm,hr⟩
    unfold rough at hr
    push Not at hr
    obtain ⟨p,hp,hd,hp'⟩ := hr
    obtain ⟨d,rfl⟩ := hd
    have hd' : 0 < d := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at hn)
    obtain ⟨r,hr,m,he,hm⟩ := ih d (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd') hd'
    have hps : p ∈ Nat.smoothNumbers (p₀+1) := by
      exact Nat.mem_smoothNumbers'.mpr (fun _ _ h ↦ Nat.lt_succ_of_le
        ((Nat.le_of_dvd hp.pos h).trans hp'))
    exact ⟨p*r,Nat.mul_mem_smoothNumbers hps hr,m,by rw [he,mul_assoc],hm⟩

def smoothFactor (p₀ n : ℕ) : ℕ :=
  if h : 0 < n then (split_exists p₀ n h).choose else 1

theorem smooth_factor (p₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    smoothFactor p₀ n ∈ Nat.smoothNumbers (p₀+1) ∧
      ∃ m, n = smoothFactor p₀ n * m ∧ rough p₀ m := by
  rw [smoothFactor,dite_eq_left hn]
  exact (split_exists p₀ n hn).choose_spec

def sieved (p₀ r : ℕ) (a : ArrayRows) : ArrayRows :=
  fun n ↦ if smoothFactor p₀ n = r then a n else 0

theorem Rows.sieved (ha : s.Rows a) (p₀ r : ℕ) : s.Rows (Shape.sieved p₀ r a) := by
  intro n hn
  unfold Shape.sieved
  split
  · exact ha n hn
  · exact row_zero s.H s.Z

theorem sieved_rough (hs : Short s r) (p₀ f : ℕ) (a : ArrayRows) :
    (hs.shape f).RoughRows p₀ (restrictRows r f (sieved p₀ r a)) := by
  intro m hm he
  have hn := den_pos ((hs.mem f).mp hm)
  have hh : smoothFactor p₀ (r*m) ≠ r := by
    intro h
    obtain ⟨u,hu,hr⟩ := (smooth_factor p₀ hn).2
    rw [h] at hu
    exact he ((Nat.eq_of_mul_eq_mul_left hs.positive hu).symm ▸ hr)
  simp [restrictRows,sieved,hh,show stride f 0 = 0 by rfl]

def smoothLabels (s : Shape) (p₀ : ℕ) := s.labels.filter (· ∈ Nat.smoothNumbers (p₀+1))

theorem smooth_member (p₀ : ℕ) {n : ℕ} (hn : n ∈ dyad s.N) :
    smoothFactor p₀ n ∈ s.smoothLabels p₀ ∧ smoothFactor p₀ n ∣ n := by
  obtain ⟨h,m,hm,_⟩ := smooth_factor p₀ (den_pos hn)
  have hd : smoothFactor p₀ n ∣ n := ⟨m,hm⟩
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h.1,
    (Nat.le_of_dvd (den_pos hn) hd).trans (upper_label hn)⟩,h⟩,hd⟩

theorem smooth_expansion (s : Shape) (p₀ : ℕ) (a : ArrayRows) (q : ℕ) (x : ℤ) (t : ℝ) :
    s.F a q x t 1 = ∑ r ∈ s.smoothLabels p₀, s.F (sieved p₀ r a) q x t r := by
  simp only [F_eq,one_dvd,filter_true,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hh,hd⟩ := smooth_member p₀ hn
  rw [sum_eq_single_of_mem _ hh]
  · simp [hd,Arow,term,sieved]
  intro r _ hne
  simp [sieved,Ne.symm hne,Arow,term,wave]

end Shape

end
end
end Axes
