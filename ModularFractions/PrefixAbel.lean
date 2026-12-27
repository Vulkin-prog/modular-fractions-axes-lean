module

public import ModularFractions.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding a twisted interval by untwisted prefixes -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j m r i n p l b q w : ℕ} {a s z h t : ℤ}
    {X Y Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}


theorem phase_increment (x u : ℝ) :
    ‖phase x - phase (x+u)‖ ≤ 8*|u| := by
  rw [phase_add,← mul_one (phase x),mul_assoc,one_mul,← mul_sub,
    norm_mul,phase_norm,one_mul,norm_sub_rev,phase_ofReal,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |u * (2*π) / 2| = |u| * π := by
    rw [show u*(2*π)/2 = u*π by ring,abs_mul,abs_of_pos pi_pos]
  have ha := (Real.abs_sin_le_abs : |sin (u*(2*π)/2)| ≤ |u*(2*π)/2|)
  rw [he] at ha
  nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four (abs_nonneg u)]

theorem prefix_identity (f g : ℕ → ℂ) (l : ℕ) :
    (∑ i ∈ range l, f i * g i) =
      f l * (∑ i ∈ range l, g i) +
        ∑ i ∈ range l, (f i - f (i+1)) * ∑ j ∈ range (i+1), g j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i ↦ (f i - f (i+1)) * ∑ j ∈ range (i+1), g j)]
    simp only [sum_range_succ]
    ring

theorem twist_bound (g : ℕ → ℂ) (z : ℤ) (u : ℝ)
    (hg : ∀ i ≤ l, ‖∑ j ∈ range i, g j‖ ≤ C) :
    ‖∑ i ∈ range l, phase (((z+i:ℤ):ℝ)*u) * g i‖ ≤ (1+8*l*|u|)*C := by
  let f (i : ℕ) := phase (((z+i:ℤ):ℝ)*u)
  have he (i : ℕ) : ‖f i - f (i+1)‖ ≤ 8*|u| := by
    exact (by
      unfold f
      rw [show ((z+↑(i+1):ℤ):ℝ)*u = ((z+i:ℤ):ℝ)*u + u by push_cast; ring]
      exact phase_increment _ _)
  rw [prefix_identity f]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,show ‖f l‖ = 1 from phase_norm _,one_mul]
  have hi : ∑ i ∈ range l, ‖(f i - f (i+1)) * ∑ j ∈ range (i+1), g j‖ ≤
      ∑ _ ∈ range l, 8*|u| * C := by
    refine sum_le_sum fun i hi ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (he i) (hg _ (mem_range.mp hi)) (norm_nonneg _) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul] at hi
  exact (add_le_add (hg _ le_rfl) ((norm_sum_le _ _).trans hi)).trans_eq (by ring)

end Bilinear

end
end
end Axes
