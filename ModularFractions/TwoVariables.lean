module

public import ModularFractions.OneVariable
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interchanging two one-dimensional Fourier transforms -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open MeasureTheory PrimeVariance Filter
open scoped FourierTransform ContDiff Topology
namespace Signals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℂ} {K : Set E} {C : ℝ}

def slab (C : ℝ) := Set.Icc (-C) C

theorem slab_compact (C : ℝ) : IsCompact (slab C) := isCompact_Icc

structure Within (C : ℝ) (g : ℝ → ℝ → ℂ) : Prop where
  cont : Continuous (Function.uncurry g)
  support : ∀ x y, g x y ≠ 0 → x ∈ slab C ∧ y ∈ slab C

def inside (g : ℝ → ℝ → ℂ) (w z : ℝ) := 𝓕 (g z) w
def pairFT (g : ℝ → ℝ → ℂ) (t w : ℝ) := 𝓕 (inside g w) t

theorem Within.flip (h : Within C g) : Within C (fun x y ↦ g y x) :=
  ⟨h.cont.comp continuous_swap,fun x y hx ↦ (h.support y x hx).symm⟩

theorem Within.inner_support (h : Within C g) (w x : ℝ) (hx : x ∉ slab C) :
    inside g w x = 0 := by
  have he : g x = 0 := funext fun y ↦ by
    exact Classical.byContradiction fun hy ↦ hx (h.support x y hy).1
  simp [inside,he,transform]

theorem Within.inner_continuous (h : Within C g) (w : ℝ) : Continuous (inside g w) := by
  let G (x y : ℝ) := phase (y*(-w)) * g x y
  have hg : Continuous (Function.uncurry G) := by
    exact Continuous.mul (by unfold phase; fun_prop) h.cont
  have he : inside g w = fun x ↦ ∫ y in slab C, G x y := by
    funext x
    rw [inside, transform, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hh : g x y = 0 := Classical.byContradiction fun e ↦ hy (h.support x y e).2
    simp [G,hh]
  rw [he]
  exact continuous_parametric_integral_of_continuous hg (slab_compact _)

theorem Within.inner_int (h : Within C g) (w : ℝ) : Integrable (inside g w) :=
  (h.inner_continuous w).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (slab_compact C)
      fun x hx ↦ Classical.byContradiction fun nh ↦ hx (h.inner_support w x nh))

theorem Within.flip_ft (h : Within C g) (u w : ℝ) :
    pairFT g u w = pairFT (fun y x ↦ g x y) w u := by
  let F (x y : ℝ) := phase (x*(-u)) * (phase (y*(-w)) * g x y)
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ ↦ phase (p.1*(-u)) * (phase (p.2*(-w)) * g p.1 p.2))
    exact Continuous.mul (by unfold phase; fun_prop)
      (Continuous.mul (by unfold phase; fun_prop) h.cont)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact ((slab_compact C).prod (slab_compact C))
    rintro ⟨x,y⟩ hp
    apply h.support
    intro he
    exact hp (by simp [F,he])
  simp only [pairFT,inside,transform,← integral_const_mul]
  apply (integral_integral_swap (f := F) hi).trans
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  exact mul_left_comm _ _ _

end Signals

end
end
end Axes
