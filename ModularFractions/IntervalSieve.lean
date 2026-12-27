module

public import ModularFractions.NormalizedSieve
public import ModularFractions.ErrorTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiples and signed discrepancies in a fixed class over a half-open interval -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

open Filter
open scoped Topology
variable {k d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ : ℝ} {low : Bool}

open Bilinear Axes.Tree ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def terms (q r : ℕ) (u v : ℝ) :=
  (base v).filter fun n : ℕ ↦ u < (n:ℝ) ∧ n ≡ r [MOD q]

theorem mem_terms (hu : 0 ≤ u) (hv : u ≤ v) :
    n ∈ terms q r u v ↔ u < (n:ℝ) ∧ (n:ℝ) ≤ v ∧ n ≡ r [MOD q] := by
  rw [terms,mem_filter,mem_base (hu.trans hv)]
  exact ⟨fun h ↦ ⟨h.2.1,h.1.2,h.2.2⟩,fun h ↦ ⟨⟨hu.trans_lt h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem terms_coprime (h : n ∈ terms q r u v) (hr : r.Coprime q) : n.Coprime q :=
  ((mem_filter.mp h).2.2.gcd_eq).trans hr

def data (q r : ℕ) (u v : ℝ) : Multiset ℤ :=
  (terms q r u v).val.map (fun n : ℕ ↦ (n:ℤ))

theorem data_count (P : ℤ → Prop) [DecidablePred P] (q r : ℕ) (u v : ℝ) :
    (data q r u v).countP P = ((terms q r u v).filter (fun n : ℕ ↦ P n)).card := by
  rw [data,Multiset.countP_map]
  rfl

theorem mem_prog_mul (hd : 0 < d) (hv : 0 ≤ v) :
    n ∈ progression q d r v ↔
      0 < ((d*n:ℕ):ℝ) ∧ ((d*n:ℕ):ℝ) ≤ v ∧ d*n ≡ r [MOD q] := by
  rw [mem_progression hv,le_div_iff₀ (by positivity),Nat.cast_mul,
    mul_pos_iff_of_pos_left (by positivity),mul_comm (d:ℝ),and_assoc]

theorem mem_prog_diff (hd : 0 < d) (hu : 0 ≤ u) (hv : u ≤ v) :
    n ∈ progression q d r v \ progression q d r u ↔ d*n ∈ terms q r u v := by
  rw [Finset.mem_sdiff,mem_prog_mul hd (hu.trans hv),mem_prog_mul hd hu,mem_terms hu hv]
  constructor
  · rintro ⟨⟨hp,h,hc⟩,hn⟩
    exact ⟨lt_of_not_ge (fun he ↦ hn ⟨hp,he,hc⟩),h,hc⟩
  rintro ⟨hl,hh,hc⟩
  exact ⟨⟨hu.trans_lt hl,hh,hc⟩,fun h ↦ hl.not_ge h.2.1⟩

theorem card_multiples (hd : 0 < d) (hu : 0 ≤ u) (hv : u ≤ v) (q r : ℕ) :
    multiplesCount (data q r u v) d = (progression q d r v \ progression q d r u).card := by
  rw [multiplesCount,data_count]
  symm
  refine card_bij (fun n _ ↦ d*n) ?_ ?_ ?_
  · intro n hn
    rw [mem_filter,Int.natCast_dvd_natCast]
    exact ⟨(mem_prog_diff hd hu hv).mp hn,dvd_mul_right ..⟩
  · exact fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hd he
  intro n hn
  rw [mem_filter,Int.natCast_dvd_natCast] at hn
  obtain ⟨h,i,rfl⟩ := hn
  exact ⟨i,(mem_prog_diff hd hu hv).mpr h,rfl⟩

theorem multiples_formula (hd : 0 < d) (hu : 0 ≤ u) (hv : u ≤ v) (hr : d.Coprime q) (r : ℕ) :
    (multiplesCount (data q r u v) d : ℝ) =
      (v-u)/q/d + (remainder q d r v - remainder q d r u) := by
  have hh : progression q d r u ⊆ progression q d r v := by
    intro n hn
    obtain ⟨hp,h,hc⟩ := (mem_prog_mul hd hu).mp hn
    exact (mem_prog_mul hd (hu.trans hv)).mpr ⟨hp,h.trans hv,hc⟩
  rw [card_multiples hd hu hv,card_sdiff_of_subset hh,Nat.cast_sub (card_le_card hh),
    remainder,remainder,ite_eq_left hr,ite_eq_left hr]
  ring

theorem signed_sum (hu : 0 ≤ u) (hv : u ≤ v) (q r : ℕ) (low : Bool) (y z : ℝ) :
    (∑ d ∈ (rosserSet low y z).filter (·.Coprime q),
      (μ d:ℝ) * (multiplesCount (data q r u v) d:ℝ)) =
    (v-u)/q * rosserMainK q low y z + (error low y z q r v - error low y z q r u) := by
  have he (x : ℝ) : error low y z q r x =
      ∑ d ∈ (rosserSet low y z).filter (·.Coprime q), (μ d:ℝ)*remainder q d r x := by
    rw [error,sum_filter]
    refine sum_congr rfl fun d _ ↦ ?_
    by_cases h : d.Coprime q <;> simp [h,remainder]
  rw [rosserMainK,he,he,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  rw [multiples_formula (Nat.pos_of_ne_zero (squarefree_of_mem_rosserSet hd).ne_zero) hu hv hc]
  ring

end Rosser

end
end
end Axes
