module

public import ModularFractions.JointBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The maximum over reduced residue classes outside the first sum -/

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

def classMax (X M N : ℝ) (β : ℕ → ℂ) (q : ℕ) :=
  if h : (reduced q).Nonempty then
    (reduced q).sup' h fun r ↦ ∑ m ∈ base M, spread X (Segment N) β q m r
  else 0

def bilinear (X M N Q : ℝ) (β : ℕ → ℂ) := ∑ q ∈ dyad Q, classMax X M N β q

theorem le_classMax (hr : r ∈ reduced q) (X M N : ℝ) (β : ℕ → ℂ) :
    ∑ m ∈ base M, spread X (Segment N) β q m r ≤ classMax X M N β q := by
  rw [classMax,dite_eq_left (show (reduced q).Nonempty from ⟨r,hr⟩)]
  exact le_sup' (fun s ↦ ∑ m ∈ base M, spread X (Segment N) β q m s) hr

theorem classMax_nn (X M N : ℝ) (β : ℕ → ℂ) (q : ℕ) : 0 ≤ classMax X M N β q := by
  rcases (reduced q).eq_empty_or_nonempty with h|⟨r,hr⟩
  · simp [classMax,h]
  exact (sum_nonneg fun _ _ ↦ spread_nn ..).trans (le_classMax hr X M N β)

theorem bilinear_eq (hQ : 1 ≤ Q) (X M N : ℝ) (β : ℕ → ℂ) :
    ∃ α, Admissible Q α ∧ bilinear X M N Q β = group X Q (base M) (Segment N) α β := by
  have he (q : ℕ) : ∃ r : ℕ, q ∈ dyad Q → r ∈ reduced q ∧
      classMax X M N β q = ∑ m ∈ base M, spread X (Segment N) β q m r := by
    by_cases hq : q ∈ dyad Q
    · have hq' := hQ.trans_lt ((mem_dyad (zero_le_one.trans hQ)).mp hq).1
      have hn := reduced_nonempty (show 1 < q by exact_mod_cast hq')
      obtain ⟨r,hr,h⟩ := exists_mem_eq_sup' hn
        (fun s ↦ ∑ m ∈ base M, spread X (Segment N) β q m s)
      exact ⟨r, fun _ ↦ ⟨hr,by rw [classMax,dite_eq_left hn]; exact h⟩⟩
    exact ⟨0,fun h ↦ False.elim (hq h)⟩
  choose α hα using he
  exact ⟨α,fun q hq ↦ (hα q hq).1,sum_congr rfl fun q hq ↦ (hα q hq).2⟩

theorem Window.maximal_bound (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) (hB : 0 < B) (hp : PowerBound k ε B) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    bilinear X M N Q β ≤ (1+2*log X)^2 * (groupCost B p k * X / w) := by
  obtain ⟨α,ha,he⟩ := bilinear_eq h.qscale X M N β
  rw [he]
  exact h.uniform_bound hw hB hp ha hβ

end Bilinear

end
end
end Axes
