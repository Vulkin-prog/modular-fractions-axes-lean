module

public import ModularFractions.TotientCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The main term in units of interval length divided by φ(q) log X -/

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

def normalized (q : ℕ) (low : Bool) (X y z : ℝ) :=
  ((q.totient:ℝ)/q) * rosserMainK q low y z * log X

theorem upper_compare (hx : 1 ≤ X) (hb : 0 ≤ b) (q : ℕ) (z : ℝ) :
    normalized q false X (X^b) z * b ≤
      density q z * (rosserMain false (X^b) z * log (X^b)) := by
  have hx' := zero_lt_one.trans_le hx
  have hh := rosserMainK_false_le (by positivity : 0 ≤ X^b) q z
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (q.totient:ℝ)/q)
  have hl := log_nonneg (one_le_rpow hx hb)
  rw [density]
  unfold normalized
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ht hl).trans_eq ?_)
  · rw [Real.log_rpow hx']
    ring
  ring

theorem lower_compare (hx : 1 ≤ X) (hb : 0 ≤ b) (q : ℕ) (z : ℝ) :
    density q z * (rosserMain true (X^b) z * log (X^b)) ≤
      normalized q true X (X^b) z * b := by
  have hx' := zero_lt_one.trans_le hx
  have hh := le_rosserMainK_true (by positivity : 0 ≤ X^b) q z
  have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (q.totient:ℝ)/q)
  have hl := log_nonneg (one_le_rpow hx hb)
  rw [density]
  unfold normalized
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ht hl).trans_eq ?_)
  · ring
  rw [Real.log_rpow hx']
  ring

theorem upper_main (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q →
      normalized q false X (X^b) (X^(b/3)) ≤ 2/b + ε := by
  filter_upwards [(tendsto_rpow_atTop hb).eventually (upper_constant (mul_pos he hb)),
    eventually_ge_atTop (1:ℝ)] with X ht hx
  intro q hq
  rw [← Real.rpow_mul (by positivity),← div_eq_mul_one_div] at ht
  apply le_of_mul_le_mul_right _ hb
  refine (upper_compare hx hb.le q _).trans ((mul_le_mul (density_le hq _) ht
    ?_ (by norm_num)).trans_eq ?_)
  · exact mul_nonneg ((R_pos _).le.trans (R_le_rosserMain_false ..))
      (log_nonneg (one_le_rpow hx hb.le))
  rw [one_mul,add_mul,div_mul_cancel₀ _ hb.ne']

theorem lower_main (ha : 0 < a) (hb : 0 < b)
    (hs : 2 ≤ b/a) (ht : b/a ≤ 4) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ 2*X →
      2/b * log (b/a-1) - ε ≤ normalized q true X (X^b) (X^a) := by
  let L := 2 * log (b/a-1)
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (log_nonneg (by linarith))
  let δ := ε*b/(1+L)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [(tendsto_rpow_atTop hb).eventually (lower_constant hs ht hd),
    density_limit ha hd,eventually_ge_atTop (1:ℝ)] with X hh hu hx
  intro q hq hq'
  rw [← Real.rpow_mul (by positivity),show b*(1/(b/a)) = a by field_simp] at hh
  apply le_of_mul_le_mul_right _ hb
  refine le_trans ?_ (lower_compare hx hb.le q (X^a))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (density_nn hq _))
  have h₁ := mul_le_mul_of_nonneg_right (hu hq hq') hL
  have h₂ := mul_le_mul_of_nonneg_right (density_le hq (X^a)) hd.le
  have heq : δ*(1+L) = ε*b := div_mul_cancel₀ _ (by positivity)
  have hev : (2/b*log (b/a-1)-ε)*b = L - ε*b := by unfold L; field_simp
  rw [hev]
  change L - ε*b ≤ density q (X^a)*(L-δ)
  linarith

end Rosser

end
end
end Axes
