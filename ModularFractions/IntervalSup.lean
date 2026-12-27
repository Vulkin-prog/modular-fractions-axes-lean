module

public import ModularFractions.BlockDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual supremum over all real endpoints and denominator intervals -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Bilinear

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree

def spread (X : ℝ) (P : Finset ℕ → Prop) (β : ℕ → ℂ) (q m r : ℕ) :=
  sSup {v : ℝ | ∃ y : ℝ, 0 ≤ y ∧ y ≤ X ∧ ∃ J, P J ∧ v = ‖remSum q m r y J β‖}

variable {P : Finset ℕ → Prop}

theorem spread_le (hC : 0 ≤ C)
    (h : ∀ y, 0 ≤ y → y ≤ X → ∀ J, P J → ‖remSum q m r y J β‖ ≤ C) :
    spread X P β q m r ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro _ ⟨y,hy,hy',J,hJ,rfl⟩
  exact h y hy hy' J hJ

theorem spread_nn (X : ℝ) (P : Finset ℕ → Prop) (β : ℕ → ℂ) (q m r : ℕ) :
    0 ≤ spread X P β q m r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y,hy,hy',J,hJ,rfl⟩
  exact norm_nonneg _

theorem spread_zero (hm : ¬m.Coprime q) (X : ℝ) (P : Finset ℕ → Prop) (β : ℕ → ℂ) (r : ℕ) :
    spread X P β q m r = 0 := by
  refine le_antisymm (spread_le le_rfl ?_) (spread_nn ..)
  intro y _ _ J _
  rw [remSum_zero hm,norm_zero]

theorem abs_rem (hq : 0 < q) (hy : 0 ≤ y) (d r : ℕ) :
    |remainder q d r y| ≤ 1 := by
  by_cases hd : d.Coprime q
  · have he := remainder_eq hq hd (Nat.coprime_one_left q) hy r
    rw [mul_one] at he
    rw [he]
    exact count_error _ (by positivity)
  simp [remainder,hd]

theorem segment_card (hN : 0 ≤ N) (hJ : Segment N J) : (J.card:ℝ) ≤ N := by
  refine (Nat.cast_le.mpr (card_le_card hJ.sub)).trans ?_
  rw [base,Nat.card_Ioc,tsub_zero]
  exact Nat.floor_le hN

theorem segment_bound (hq : 0 < q) (hy : 0 ≤ y) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (hN : 0 ≤ N) (hJ : Segment N J) (m r : ℕ) :
    ‖remSum q m r y J β‖ ≤ N := by
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ ∈ J, (1:ℝ)) ?_ ?_)
  · refine sum_le_sum fun n _ ↦ ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (hβ n) (abs_rem hq hy _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using segment_card hN hJ

theorem le_spread (hq : 0 < q) (hy : 0 ≤ y) (hy' : y ≤ X) (hβ : ∀ i, ‖β i‖ ≤ 1)
    (hN : 0 ≤ N) (hh : ∀ I, P I → Segment N I) (hJ : P J) (m r : ℕ) :
    ‖remSum q m r y J β‖ ≤ spread X P β q m r := by
  refine le_csSup ⟨N,?_⟩ ⟨y,hy,hy',J,hJ,rfl⟩
  rintro _ ⟨z,hz,_,I,hI,rfl⟩
  exact segment_bound hq hz hβ hN (hh I hI) m r

end Bilinear

end
end
end Axes
