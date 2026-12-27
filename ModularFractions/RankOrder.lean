module

public import ModularFractions.NaturalOrder
public import ModularFractions.DyadicBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing arbitrary real-valued keys by their ranks -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
namespace Separation

variable {I J : Finset ℕ} {C D H X Y : ℝ} {a b k i j m n d e : ℕ}
    {f g : ℕ → ℕ → ℂ} {P Q : ℕ → ℕ → Prop}

def rank (J : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) := (J.filter fun j ↦ v j ≤ x).card

theorem rank_le (J : Finset ℕ) (v : ℕ → ℝ) (x : ℝ) : rank J v x ≤ J.card :=
  card_le_card (filter_subset _ _)

theorem rank_mono (J : Finset ℕ) (v : ℕ → ℝ) : Monotone (rank J v) := by
  intro x y h
  refine card_le_card (fun j hj ↦ mem_filter.mpr ?_)
  exact ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans h⟩

theorem rank_lt (v : ℕ → ℝ) (hj : j ∈ J) (x : ℝ) :
    rank J v x < rank J v (v j) ↔ x < v j := by
  refine ⟨fun h ↦ lt_of_not_ge (fun hx ↦ h.not_ge (rank_mono J v hx)),fun h ↦ ?_⟩
  apply card_lt_card
  refine ⟨?_,fun hh ↦ ?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h.le⟩
  exact h.not_ge (mem_filter.mp (hh (mem_filter.mpr ⟨hj,le_rfl⟩))).2

theorem compare_real (hx : 1 ≤ X) (hj : (J.card:ℝ) ≤ X) (I : Finset ℕ) (u v : ℕ → ℝ) :
    Rep I J (1+2*log X) (fun m n ↦ bit (u m < v n)) := by
  let d := Nat.log 2 ⌊X⌋₊+1
  have hh (t : ℝ) : rank J v t < 2^d :=
    lt_of_le_of_lt ((rank_le J v t).trans ((Nat.le_floor_iff (by linarith)).mpr hj))
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hc : (d:ℝ) ≤ 1+2*log X := by
    simpa only [Bilinear.indices,card_range] using Bilinear.index_card hx le_rfl
  refine ((rep_lt d (I := I) (J := J) (u := fun m ↦ rank J v (u m))
    (v := fun n ↦ rank J v (v n)) (fun _ _ ↦ hh _) (fun _ _ ↦ hh _)).mono hc).congr ?_
  intro m _ n hn
  exact congrArg bit (propext (rank_lt v hn (u m)))

end Separation

end
end
end Axes
