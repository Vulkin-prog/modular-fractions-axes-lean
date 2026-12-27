module

public import ModularFractions.IwaniecLinearSieve.EulerGamma.LemmaFive
public import ModularFractions.IwaniecLinearSieve.EulerGamma.TheoremFour
public import ModularFractions.IwaniecLinearSieve.General.RosserK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed ratios of logarithms in the 1971 main-term bounds -/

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

theorem mertens_limit :
    Tendsto (fun z ↦ R z * log z) atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨C,h⟩ := R_asymp_exp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_pntE.const_mul C)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
  exact h z hz

theorem product_limit (hs : 0 < s) :
    Tendsto (fun y : ℝ ↦ R (y^(1/s)) * log y) atTop (𝓝 (s / exp eulerMascheroniConstant)) := by
  have h := (mertens_limit.comp (tendsto_rpow_atTop (one_div_pos.mpr hs))).const_mul s
  rw [exp_neg,← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp only [Function.comp_apply,Real.log_rpow hy]
  field_simp

theorem delta_limit (s : ℝ) : Tendsto (delta s) atTop (𝓝 1) := by
  have hl := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_const_nhds (x := s^2*log s^5) |>.div_atTop hl)
  have he := h.rpow_const (p := 5*s) (Or.inl (by norm_num))
  unfold delta
  simpa [Function.comp_def] using he

def tailBound (low : Bool) (C s y : ℝ) : ℝ :=
  (mainMaj low s + C * |delta s y| * |errMaj low s| / log y) / exp eulerMascheroniConstant

theorem tail_limit (low : Bool) (C s : ℝ) :
    Tendsto (tailBound low C s) atTop (𝓝 (mainMaj low s / exp eulerMascheroniConstant)) := by
  have ht := (((delta_limit s).abs.const_mul C).mul_const |errMaj low s|).div_atTop
    Real.tendsto_log_atTop
  unfold tailBound
  simpa using ((ht.const_add (mainMaj low s)).div_const (exp eulerMascheroniConstant))

theorem fail_bound (hs : sMin low ≤ s) :
    ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, ∀ r : ℕ,
      fail low r y (y^(1/s)) * log y ≤ tailBound low C s y := by
  obtain ⟨C,hC,h⟩ := theorem4_exp
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_xi.eventually (eventually_ge_atTop s)]
    with y hy hξ
  intro r
  have hl := log_pos hy
  have ht : C * ((r:ℝ)/(r+1)) ≤ C := mul_le_of_le_one_right hC
    ((div_le_one (by positivity)).mpr (by linarith))
  have hd : C * ((r:ℝ)/(r+1)) * delta s y * errMaj low s ≤
      C * |delta s y| * |errMaj low s| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ C * ((r:ℝ)/(r+1)))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) (abs_nonneg _)
  have hh := (h r low y s hy hs hξ).trans
    (add_le_add_right (div_le_div_of_nonneg_right hd (sq_nonneg _)) _)
  rw [tailBound,le_div_iff₀ (exp_pos _)]
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hh hl.le).trans_eq ?_)
  field_simp

end Rosser

end
end
end Axes
