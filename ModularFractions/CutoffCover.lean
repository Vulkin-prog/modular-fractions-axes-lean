module

public import ModularFractions.MomentLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One finite family of cutoffs for the full compact range of the first lower-sieve formula -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace BrunTitchmarsh

open Filter
open scoped Topology
variable {k j d m n q p r l : ℕ} {X Y M N T A B C Q y z x L s ε t u v a b c σ ω δ τ : ℝ} {low : Bool}

def Close (L ε t : ℝ) :=
  {z : ℝ | lower L z < ε ∨ z ≤ t ∧ lower L z < lower L t + ε}

theorem cutoff_cont (hL : 0 < L) (hz : L/4 ≤ z) (ht : z ≤ L/2) :
    ContinuousAt (lower L) z := by
  have hp : 0 < z := by linarith
  have hn : L/z-1 ≠ 0 := (sub_pos.mpr ((lt_div_iff₀ hp).mpr (by linarith))).ne'
  unfold lower
  exact continuousAt_const.mul
    (((continuousAt_const.div continuousAt_id hp.ne').sub continuousAt_const).log hn)

theorem endpoint_lower (hL : 0 < L) : lower L (L/2) = 0 := by
  rw [lower,show L/(L/2)-1 = 1 by field_simp; ring,log_one,mul_zero]

theorem local_cover (hL : 0 < L) (hz : z ∈ Set.Icc (L/4) (L/2)) (he : 0 < ε) :
    ∃ t : ℝ, t ∈ Set.Ico (L/4) (L/2) ∧ Close L ε t ∈ 𝓝 z := by
  have hc := cutoff_cont hL hz.1 hz.2
  rcases hz.2.eq_or_lt with rfl'|ht
  · have hh : lower L z < ε := by rw [rfl',endpoint_lower hL]; exact he
    refine ⟨L/4,⟨le_rfl,by linarith⟩,?_⟩
    exact Filter.mem_of_superset (hc.preimage_mem_nhds (gt_mem_nhds hh)) fun _ h ↦ .inl h
  have hn : ∀ᶠ t : ℝ in 𝓝[>] z, z < t ∧ t < L/2 ∧ lower L z - ε < lower L t := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds,
      (hc.eventually (lt_mem_nhds (sub_lt_self _ he))).filter_mono nhdsWithin_le_nhds]
      with t ht ht' hh
    exact ⟨ht,ht',hh⟩
  obtain ⟨t,hzt,ht',hh⟩ := hn.exists
  have hu : lower L z < lower L t + ε := by linarith
  refine ⟨t,⟨hz.1.trans hzt.le,ht'⟩,?_⟩
  filter_upwards [eventually_lt_nhds hzt,hc.eventually (gt_mem_nhds hu)] with x hx hx'
  exact .inr ⟨hx.le,hx'⟩

theorem finite_cover (hL : 0 < L) (he : 0 < ε) :
    ∃ S : Finset ℝ, L/4 ∈ S ∧ (∀ t ∈ S, t ∈ Set.Ico (L/4) (L/2)) ∧
      ∀ z ∈ Set.Icc (L/4) (L/2), ∃ t ∈ S, z ∈ Close L ε t := by
  let K := Set.Icc (L/4) (L/2)
  choose t ht hc using fun z : K ↦ local_cover hL z.property he
  obtain ⟨U,hu⟩ := (show IsCompact K from isCompact_Icc).elim_nhds_subcover'
    (fun z hz ↦ Close L ε (t ⟨z,hz⟩)) (fun z hz ↦ hc ⟨z,hz⟩)
  refine ⟨insert (L/4) (U.image t),mem_insert_self ..,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hs
    · exact ⟨le_rfl,by linarith⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    exact ht z
  intro z hz
  obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (hu hz)
  exact ⟨t x,mem_insert_of_mem (mem_image_of_mem t hx),he⟩

end BrunTitchmarsh

end
end
end Axes
