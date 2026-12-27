module

public import ModularFractions.CutoffCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the exceptional sets at finitely many sieve cutoffs -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

open Rosser

def Simultaneous (ω L ε δ X : ℝ) (S : Finset ℝ) :=
  ∃ E : Finset ℕ, E ⊆ dyad (X^ω) ∧ (E.card:ℝ) ≤ 8*X^ω*X^(-δ) ∧
    ∀ q ∈ dyad (X^ω), q ∉ E → ∀ t ∈ S,
      GoodModulus X (X^t) (2/L+ε) (lower L t - ε) (X^(1-δ)) q

theorem shrink {d : ℝ} (hd : δ < d) (ω : ℝ) :
    ∀ᶠ X : ℝ in atTop, 2 * (8*X^ω*X^(-d)) ≤ 8*X^ω*X^(-δ) := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hd)).eventually (eventually_ge_atTop (2:ℝ)),
    eventually_gt_atTop (0:ℝ)] with X he hx
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 8*X^ω*X^(-d))).trans_eq ?_
  rw [← mul_assoc,mul_comm (X^(d-δ)),mul_assoc,← Real.rpow_add hx]
  ring_nf

theorem weaken_length {d : ℝ} (hd : δ < d) (hx : 1 ≤ X) (h : GoodModulus X z A B (X^(1-d)) q) :
    GoodModulus X z A B (X^(1-δ)) q :=
  fun hr hI hi ↦ h hr hI ((Real.rpow_le_rpow_of_exponent_le hx (show 1-d ≤ 1-δ by linarith)).trans hi)

theorem simultaneous (h : Branch k ω) (he : 0 < ε) (S : Finset ℝ)
    (hs : ∀ t ∈ S, t ∈ Set.Ico (level k ω/4) (level k ω/2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, Simultaneous ω (level k ω) ε δ X S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    refine ⟨∅,empty_subset _,?_,by simp⟩
    rw [card_empty,Nat.cast_zero]
    positivity
  | @insert t S _ ih =>
    obtain ⟨ha,hb⟩ := hs t (mem_insert_self ..)
    obtain ⟨a,ha',h₁⟩ := extended h ha hb he
    obtain ⟨b,hb',h₂⟩ := ih (fun i hi ↦ hs i (mem_insert_of_mem hi))
    obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min ha' hb')
    obtain ⟨hda,hdb⟩ := lt_min_iff.mp hd'
    refine ⟨δ,hd,?_⟩
    filter_upwards [h₁,h₂,shrink hda ω,shrink hdb ω,eventually_ge_atTop (1:ℝ)] with
      X h₁' h₂' hc hd'' hx
    obtain ⟨U,hu,hu',hp⟩ := h₁'
    obtain ⟨V,hv,hv',hf⟩ := h₂'
    refine ⟨U ∪ V,union_subset hu hv,?_,?_⟩
    · have hcard := (Nat.cast_le (α := ℝ)).mpr (card_union_le U V)
      rw [Nat.cast_add] at hcard
      linarith
    intro q hq hn z hz
    rcases mem_insert.mp hz with rfl|hs'
    · exact weaken_length hda hx (hp q hq (fun hm ↦ hn (mem_union_left _ hm)))
    exact weaken_length hdb hx (hf q hq (fun hm ↦ hn (mem_union_right _ hm)) z hs')

end BrunTitchmarsh

end
end
end Axes
