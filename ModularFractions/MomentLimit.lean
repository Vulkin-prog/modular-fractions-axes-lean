module

public import ModularFractions.SievePowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reaching the limiting constants on the extended roughness interval -/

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

def budget (k : ℕ) (ω b : ℝ) :=
  Bilinear.limit k (min (left k ω) (level k ω-b)) / 2

theorem limit_equiv (hk : 2 ≤ k) :
    2*δ < Bilinear.limit k σ ↔ (2*δ)*(8*k:ℝ)/((k-1:ℕ):ℝ) < σ := by
  have hh : 0 < k-1 := by omega
  rw [Bilinear.limit,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]

theorem tradeoff (h : Branch k ω) (hb : 0 < b) (hz : b/4 ≤ z) (ht : z ≤ b/2)
    (hd : 0 < δ) (hu : δ < budget k ω b) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, AlmostAll X (X^ω) (X^z) (2/b + ε) (lower b z - ε)
      (X^(1-δ)) (8*X^ω*X^(-δ)) := by
  rw [budget,lt_div_iff₀ (by norm_num),mul_comm δ,limit_equiv h.size] at hu
  obtain ⟨σ,hσ,hb'⟩ := exists_between hu
  obtain ⟨hf,hr⟩ := lt_min_iff.mp hb'
  have hs : Choice k ω b σ :=
    ⟨h,hb,lt_of_le_of_lt (by positivity) hσ,hf.le,by linarith⟩
  exact hs.almost hz ht hd ((limit_equiv h.size).mpr hσ) he

theorem budget_pos (h : Branch k ω) (hb : b < level k ω) : 0 < budget k ω b := by
  have he := lt_min h.left_pos (sub_pos.mpr hb)
  exact div_pos ((by positivity : 0 < min (left k ω) (level k ω-b)/16).trans_le
    (Bilinear.one_sixteenth h.size he)) (by norm_num)

theorem lower_cont (hL : 0 < L) (hz : 0 < z) (ht : z < L/2) :
    ContinuousAt (fun b ↦ lower b z) L := by
  have hn : L/z-1 ≠ 0 := (sub_pos.mpr ((lt_div_iff₀ hz).mpr (by linarith))).ne'
  unfold lower
  exact (continuousAt_const.div continuousAt_id hL.ne').mul
    (((continuousAt_id.div_const z).sub continuousAt_const).log hn)

theorem choose_level (hL : 0 < L) (hz : L/4 ≤ z) (ht : z < L/2) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b < L ∧ b/4 ≤ z ∧ z ≤ b/2 ∧
      2/b+ε/2 ≤ 2/L+ε ∧ lower L z - ε ≤ lower b z - ε/2 := by
  have hp : 0 < z := by linarith
  have hu : ContinuousAt (fun b : ℝ ↦ 2/b) L := continuousAt_const.div continuousAt_id hL.ne'
  have hn := lower_cont hL hp ht
  have hu' : ∀ᶠ b : ℝ in 𝓝 L, 2/b < 2/L + ε/2 :=
    hu.eventually (gt_mem_nhds (by dsimp; linarith))
  have hn' : ∀ᶠ b : ℝ in 𝓝 L, lower L z - ε/2 < lower b z :=
    hn.eventually (lt_mem_nhds (by dsimp; linarith))
  have hall : ∀ᶠ b : ℝ in 𝓝[<] L,
      0 < b ∧ b < L ∧ b/4 ≤ z ∧ z ≤ b/2 ∧
        2/b+ε/2 ≤ 2/L+ε ∧ lower L z - ε ≤ lower b z - ε/2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show 2*z < L by linarith)).filter_mono nhdsWithin_le_nhds,
      hu'.filter_mono nhdsWithin_le_nhds,hn'.filter_mono nhdsWithin_le_nhds]
      with b hb hv hu₁ hn₁
    change b < L at hb
    exact ⟨by linarith,hb,by linarith,by linarith,by linarith,by linarith⟩
  exact hall.exists

theorem extended (h : Branch k ω) (hz : level k ω/4 ≤ z) (ht : z < level k ω/2)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      AlmostAll X (X^ω) (X^z) (2/level k ω + ε) (lower (level k ω) z - ε)
        (X^(1-δ)) (8*X^ω*X^(-δ)) := by
  obtain ⟨b,hb,hb',hz',ht',hu,hl⟩ := choose_level h.positive hz ht he
  obtain ⟨δ,hd,hd'⟩ := exists_between (budget_pos h hb')
  refine ⟨δ,hd,?_⟩
  filter_upwards [tradeoff h hb hz' ht' hd hd' (by positivity : 0 < ε/2),
    eventually_ge_atTop (1:ℝ)] with X hw hx
  exact relax hx hu hl hw

end BrunTitchmarsh

end
end
end Axes
