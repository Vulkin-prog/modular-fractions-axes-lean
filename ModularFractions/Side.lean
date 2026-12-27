module

public import ModularFractions.Panels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed numerator sums and their exact identification on each block -/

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

variable {d e : Bool} {U V : ℕ → ℤ → Finset ℕ}

def raw (N : ℝ) (a : ArrayRows) (h : ℤ) (n q : ℕ) (x : ℤ) :=
  if n ∈ dyad N ∧ n.Coprime q then
    a n h * phase (h*((x:ℝ) * n.gcdA q/q))
  else 0

def atom (e d : Bool) (N : ℝ) (a : ArrayRows) (u n q : ℕ) (x : ℤ) :=
  if e = true → u.Coprime n then raw N a (signed d u) n q x else 0

def column (e d : Bool) (N : ℝ) (a : ArrayRows) (V : ℕ → ℤ → Finset ℕ) (u : ℕ) : Signal :=
  fun q x ↦ ∑ n ∈ V q x, atom e d N a u n q x

def side (e d : Bool) (N : ℝ) (a : ArrayRows) (U V : ℕ → ℤ → Finset ℕ) : Signal :=
  fun q x ↦ ∑ u ∈ U q x, column e d N a V u q x

theorem clip_term (s : Shape) (a : ArrayRows) (d : Bool) (hI : I ⊆ base s.H) (n q : ℕ) (x : ℤ) :
    s.term (narrow a d I) q x 0 n = ∑ u ∈ I,
      if u.Coprime n then a n (signed d u)*phase ((signed d u:ℝ)*(x * n.gcdA q/(q:ℝ))) else 0 := by
  let G (h : ℤ) := if h.natAbs.Coprime n then a n h*phase (h*((x:ℝ)*n.gcdA q/q)) else 0
  calc
    _ = ∑ h ∈ box s.H, if h ∈ I.image (signed d) then G h else 0 := by
      unfold Shape.term wave Shape.primitive
      rw [sum_filter]
      refine sum_congr rfl fun h _ ↦ ?_
      unfold narrow clip G Shape.freq frequency Shape.theta
      split_ifs <;> simp
    _ = ∑ h ∈ I.image (signed d), G h := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (signed_box d hI s.Hpos.le)]
    _ = _ := by
      rw [sum_image (signed_inj d).injOn]
      simp only [G,signed_abs]

theorem clip_contribution (s : Shape) (a : ArrayRows) (d : Bool) (hI : I ⊆ base s.H)
    (n q : ℕ) (x : ℤ) :
    contribution s (narrow a d I) n q x = ∑ u ∈ I, atom true d s.N a u n q x := by
  unfold contribution Shape.Arow
  by_cases hn : n ∈ dyad s.N
  · by_cases hc : n.Coprime q
    · simp only [hn,ite_true,atom,raw,true_and,true_implies,clip_term s a d hI]
      rw [ite_eq_left hc]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [ite_eq_left hc]
    simp [hc,atom,raw]
  simp [hn,atom,raw]

theorem clip_selection (s : Shape) (a : ArrayRows) (d : Bool) (hI : I ⊆ base s.H)
    (V : ℕ → ℤ → Finset ℕ) :
    selection s (narrow a d I) V = side true d s.N a (fun _ _ ↦ I) V := by
  funext q x
  simp only [selection,clip_contribution s a d hI,side,column]
  rw [sum_comm]

end Maxima

end
end
end Axes
