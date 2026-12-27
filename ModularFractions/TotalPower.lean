module

public import ModularFractions.Total
public import ModularFractions.TreeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted summation of discrete moment bounds -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Maxima

variable {ι : Type*} {k j m r i n p : ℕ} {a : ArrayRows} {s : Shape}
    {C D Q T B K Y Y₀ η ε δ H N Z : ℝ} {I J : Finset ℕ}
    {q : ℕ} {x : ℤ} {t : ℝ} {c A L R u : ℝ}

open Axes.Tree

theorem power_sum {S : Finset ι} {f : Signal} {g : ι → Signal} {w : ι → ℝ}
    (hm : 0 < m) (hw : ∀ i ∈ S, 0 < w i)
    (he : ∀ q ∈ dyad Q, ∀ x ∈ residues q, f q x = ∑ i ∈ S, g i q x)
    (hb : ∀ i ∈ S, moment Q m (g i) ≤ B * w i^m) :
    moment Q m f ≤ (∑ i ∈ S, w i)^m * B := by
  rcases S.eq_empty_or_nonempty with h|hS
  · subst S
    refine le_trans (b := total Q (fun _ _ ↦ 0)) ?_ ?_
    · exact mono fun q hq x hx ↦ by simp [he q hq x hx,hm.ne']
    simp [total,hm.ne']
  let L := ∑ i ∈ S, w i
  have hl : 0 < L := sum_pos hw hS
  let v (i : ι) := (w i / L) / w i^m
  let G (i : ι) : Field := fun q x ↦ v i * ‖g i q x‖^m
  refine le_trans (b := total Q (fun q x ↦ L^m * ∑ i ∈ S, G i q x)) ?_ ?_
  · unfold moment
    refine mono fun q hq x hx ↦ ?_
    rw [he q hq x hx]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) m).trans ?_
    have h := Average.power_compare m (w := fun _ ↦ 1) (u := fun i ↦ ‖g i q x‖) hS
      (fun _ _ ↦ zero_lt_one) hw (fun _ _ ↦ norm_nonneg _)
    simpa only [one_mul] using h
  rw [times,commute]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl.le _)
  refine (sum_le_sum (g := fun i ↦ (w i/L)*B) ?_).trans_eq ?_
  · intro i hi
    have hh := hw i hi
    have hv : 0 ≤ v i := by unfold v; positivity
    unfold G
    rw [times]
    exact (mul_le_mul_of_nonneg_left (hb i hi) hv).trans_eq (by unfold v; field_simp)
  rw [← sum_mul,← sum_div,show (∑ i ∈ S, w i)/L = 1 from div_self hl.ne',one_mul]

theorem harmonic_loss (hm : 0 < m) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {H Y}, 2 ≤ Y → H ≤ Y →
      (∑ r ∈ base H, (r:ℝ)⁻¹)^m ≤ B*Y^ε := by
  obtain ⟨B,hB,h⟩ := Allowance.absorb (le_refl (2:ℝ)) (Nat.cast_pos.mpr hm) he
  refine ⟨B,zero_lt_one.trans_le hB,?_⟩
  intro H Y hy hh
  obtain ⟨L,hL,hl⟩ := h Y hy
  rw [Real.rpow_natCast] at hl
  have hs : base H ⊆ Icc 1 ⌊2*Y⌋₊ := by
    intro n hn
    obtain ⟨hu,hv⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨hu,hv.trans (Nat.floor_mono (by linarith))⟩
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans hL.harm) m).trans hl

end Maxima

end
end
end Axes
