module

public import ModularFractions.ModularMoment
public import ModularFractions.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An interval may be fixed independently in each numerator row -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Examples

variable {k j d m r i n p l b q w : ℕ} {a s z t : ℤ}
    {X Y U Q C D M N H Z A B R L K δ σ η ε x y u v : ℝ}

    {α : ℕ → ℕ} {Y₀ : ℕ → ℕ → ℝ} {F : ℕ → ℕ → Finset ℕ}
    {β : ℕ → ℂ} {I J : Finset ℕ} {S : Finset ℤ}

open Axes.Maxima Axes.Tree
variable {g : ArrayRows}

def bands (F : ℕ → Finset ℤ) (β : ℕ → ℂ) : ArrayRows :=
  fun n h ↦ β n / 3 * pulse (F n) h

theorem band_variation {F : ℕ → Finset ℤ} (hn : Axes.Window H (F n)) (hb : ‖β n‖ ≤ 1) :
    Variation (bands F β n) 1 := by
  intro m S
  simp only [bands,← mul_sub,norm_mul,← mul_sum,← mul_add]
  have hw : ‖β n/3‖ ≤ (1:ℝ)/3 := by
    rw [norm_div]
    norm_num
    linarith
  refine le_trans (mul_le_mul hw (hn.variation m S)
    (by positivity) (by norm_num)) (by norm_num)

theorem bands_panel {F : ℕ → Finset ℤ} (hw : ∀ n, Axes.Window H (F n))
    (hf : ∀ n, ∀ h : ℤ, h ∈ F n → 1 ≤ (h:ℝ) ∧ (h:ℝ) ≤ H) (hb : ∀ n, ‖β n‖ ≤ 1) (N : ℝ) :
    Panel N H (bands F β) := by
  refine ⟨fun n _ ↦ band_variation (hw n) (hb n),?_⟩
  intro n _ h hn
  by_cases hh : h ∈ F n
  · have hs := hf n h hh
    exact ⟨fun he ↦ by norm_num [he] at hs,by rw [abs_of_nonneg (by linarith : 0 ≤ (h:ℝ))]; exact hs.2⟩
  simp [bands,pulse,hh] at hn

def front (H : ℝ) := Ioc (0:ℤ) (⌊H⌋₊:ℤ)
def flat (H : ℝ) := bands (fun _ ↦ front H) (fun _ ↦ 1)

theorem front_mem (hh : 0 ≤ H) (ha : a ∈ front H) : 1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ H := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ha
  have he : (1:ℤ) ≤ a := by omega
  exact ⟨by exact_mod_cast he,(show (a:ℝ) ≤ (⌊H⌋₊:ℝ) by exact_mod_cast h₂).trans
    (Nat.floor_le hh)⟩

theorem flat_panel (hh : 0 ≤ H) (N : ℝ) : Panel N H (flat H) := by
  apply bands_panel _ (fun _ _ h ↦ front_mem hh h) (by simp)
  intro n
  constructor
  · exact fun _ ha _ hb _ hx hy ↦ mem_Ioc.mpr
      ⟨(mem_Ioc.mp ha).1.trans_le hx,hy.trans (mem_Ioc.mp hb).2⟩
  exact fun _ hi _ hj ↦ by linarith [(front_mem hh hi).2,(front_mem hh hj).1]

theorem front_card (H : ℝ) : (front H).card = ⌊H⌋₊ := by
  rw [front,Int.card_Ioc]
  simp

theorem flat_zero (hq : q.Prime) (hn : 0 ≤ N) (hn' : 2*N < q) (H : ℝ) :
    ‖rectangle N (flat H) q 0 (front H) (dyad N)‖ =
      (dyad N).card * (⌊H⌋₊:ℝ) / 3 := by
  have hc : (dyad N).filter (fun n ↦ n ∈ dyad N ∧ n.Coprime q) = dyad N := by
    refine filter_true_of_mem fun n h ↦ ⟨h,?_⟩
    obtain ⟨hl,hu⟩ := (mem_dyad hn).mp h
    have hp := Nat.cast_pos.mp (hn.trans_lt hl)
    have ht : n < q := by exact_mod_cast hu.trans_lt hn'
    exact (hq.coprime_iff_not_dvd.mpr fun hd ↦ ht.not_ge (Nat.le_of_dvd hp hd)).symm
  rw [rectangle_eq,hc]
  have he (n : ℕ) : rowSum (flat H) n q 0 (front H) = (⌊H⌋₊:ℂ)/3 := by
    unfold rowSum
    refine (sum_congr rfl (g := fun _ ↦ (1:ℂ)/3) ?_).trans ?_
    · intro h hh
      simp [flat,bands,pulse,hh,phase_zero]
    rw [sum_const,front_card,nsmul_eq_mul]
    ring
  simp only [he,sum_const,nsmul_eq_mul,norm_mul,norm_div,Complex.norm_natCast]
  norm_num
  ring

end Examples

end
end
end Axes
