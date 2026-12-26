module

public import ModularFractions.SampleMobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direct and reciprocal harmonic cutoffs -/

namespace Axes
open Finset PrimeVariance Real
open scoped Classical

@[expose] public section
noncomputable section

open intervalIntegral Filter
open scoped Topology

variable {W : ℝ → ℝ} {C B K : ℝ} {P : ℕ}

/-- Only one derivative will be used in the harmonic approximation. -/
structure Cutoff (C : ℝ) (W : ℝ → ℝ) : Prop where
  size : 1 ≤ C
  smooth : ContDiff ℝ 1 W
  support : ∀ x, W x ≠ 0 → C⁻¹ < x ∧ x < C

def turned (W : ℝ → ℝ) (x : ℝ) := W x⁻¹

def density (W : ℝ → ℝ) (x : ℝ) := W x / x

theorem grid_of_smooth {f : ℝ → ℝ} (hc : 0 < C) (hf : ContDiff ℝ 1 f) :
    ∃ K M, GridTest C K M f := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous.continuousOn (s := Set.Icc 0 C))
  obtain ⟨K,hk⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 C) isCompact_Icc
  refine ⟨K, M, hc, K.coe_nonneg, (norm_nonneg _).trans (hm _ ⟨le_rfl, hc.le⟩),
    hf.continuous, ?_, ?_⟩
  · intro x hx
    simpa [Real.norm_eq_abs] using hm x hx
  · intro x hx y hy
    simpa only [Real.dist_eq] using hk.dist_le_mul x hx y hy

namespace Cutoff

theorem pos (h : Cutoff C W) : 0 < C := zero_lt_one.trans_le h.size

theorem start (h : Cutoff C W) {x : ℝ} (hx : x ≤ C⁻¹) : W x = 0 :=
  Classical.byContradiction fun he ↦ (h.support x he).1.not_ge hx

theorem active (h : Cutoff C W) {x : ℝ} (hx : W x ≠ 0) : 0 < x :=
  (inv_pos.mpr h.pos).trans (h.support x hx).1

theorem turned_range (h : Cutoff C W) (x : ℝ) (hx : turned W x ≠ 0) :
    C⁻¹ < x ∧ x < C := by
  have hp := h.pos
  have hx' : 0 < x := inv_pos.mp (h.active hx)
  obtain ⟨ha,hb⟩ := h.support x⁻¹ hx
  exact ⟨by simpa using (inv_lt_inv₀ hp (inv_pos.mpr hx')).mpr hb,
    (inv_lt_inv₀ hp hx').mp ha⟩

theorem reciprocal (h : Cutoff C W) : Cutoff C (turned W) := by
  refine ⟨h.size,contDiff_iff_contDiffAt.mpr ?_, h.turned_range⟩
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (inv_pos.mpr h.pos)] with y hy
    exact Classical.byContradiction fun he ↦ (h.turned_range y he).1.not_ge hy.le
  exact h.smooth.contDiffAt.comp x (contDiffAt_id.inv hx)

theorem density_smooth (h : Cutoff C W) : ContDiff ℝ 1 (density W) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (inv_pos.mpr h.pos)] with y hy
    exact (show density W y = 0 by rw [density,h.start hy.le,zero_div])
  exact h.smooth.contDiffAt.div contDiffAt_id hx

theorem grid (h : Cutoff C W) : ∃ K M, GridTest C K M (density W) :=
  grid_of_smooth h.pos h.density_smooth

end Cutoff

def logIntegral (C : ℝ) (W : ℝ → ℝ) := ∫ x in (0:ℝ)..C, density W x

theorem Cutoff.log_eq (h : Cutoff C W) :
    logIntegral C W = ∫ x in C⁻¹..C, density W x := by
  have hc := h.density_smooth.continuous
  rw [logIntegral, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 C⁻¹)
    (hc.intervalIntegrable C⁻¹ C)]
  have he : ∫ x in (0:ℝ)..C⁻¹, density W x = 0 := by
    refine (integral_congr (g := fun _ ↦ 0) ?_).trans intervalIntegral.integral_zero
    intro x hx
    rw [Set.uIcc_of_le (inv_pos.mpr h.pos).le] at hx
    exact (show density W x = 0 by rw [density,h.start hx.2,zero_div])
  rw [he,zero_add]

theorem Cutoff.integral_turned (h : Cutoff C W) :
    logIntegral C (turned W) = logIntegral C W := by
  have hp := h.pos
  have hu : C⁻¹ ≤ C := (inv_le_one_of_one_le₀ h.size).trans h.size
  have hz (x : ℝ) (hx : x ∈ Set.uIcc C⁻¹ C) : x ≠ 0 := by
    rw [Set.uIcc_of_le hu] at hx
    exact ((inv_pos.mpr hp).trans_le hx.1).ne'
  have hc : ContinuousOn (fun x : ℝ ↦ -(x^2)⁻¹) (Set.uIcc C⁻¹ C) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx ↦ pow_ne_zero 2 (hz x hx))).neg
  have he := integral_comp_mul_deriv (f := fun x : ℝ ↦ x⁻¹)
    (fun x hx ↦ hasDerivAt_inv (hz x hx)) hc h.density_smooth.continuous
  rw [inv_inv, integral_symm C⁻¹] at he
  rw [h.reciprocal.log_eq,h.log_eq]
  have ht := congrArg Neg.neg he
  rw [neg_neg, ← intervalIntegral.integral_neg] at ht
  refine (integral_congr ?_).trans ht
  intro x hx
  have hn := hz x hx
  simp only [Function.comp_apply,density,turned]
  field_simp

end
end
end Axes
