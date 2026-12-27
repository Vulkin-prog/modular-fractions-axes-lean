module

public import ModularFractions.Shape
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A binary grid on the positive integers -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Tree

-- Adapted from FreeNumerator/{Mesh,Nodes}.lean, Apache-2.0, Brice Pouly.
-- See NOTICE for the revision. The grid now starts at zero and serves
-- denominators as well as both signs of the numerator.
variable {Y : ℝ} {a b i j u l e p t n : ℕ} {I J : Finset ℕ}
    {F : Type*} [AddCommMonoid F]

def base (Y : ℝ) := Ioc 0 ⌊Y⌋₊

theorem mem_base (hy : 0 ≤ Y) : n ∈ base Y ↔ 0 < (n:ℝ) ∧ (n:ℝ) ≤ Y := by
  rw [base,mem_Ioc,Nat.le_floor_iff hy,Nat.cast_pos]

structure Segment (Y : ℝ) (I : Finset ℕ) : Prop where
  sub : I ⊆ base Y
  between : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I

theorem Segment.all (Y : ℝ) : Segment Y (base Y) :=
  ⟨le_rfl,fun _ ha _ hb _ hx hy ↦ mem_Ioc.mpr
    ⟨(mem_Ioc.mp ha).1.trans_le hx,hy.trans (mem_Ioc.mp hb).2⟩⟩

def axis (i : ℕ) := range (2^i)

def edge (Y : ℝ) (i j : ℕ) := j*(Y/2^i)

def cell (Y : ℝ) (i j : ℕ) :=
  (base Y).filter fun n : ℕ => edge Y i j < n ∧ (n:ℝ) ≤ edge Y i (j+1)

lemma mem_cell : n ∈ cell Y i j ↔
    n ∈ base Y ∧ edge Y i j < n ∧ (n:ℝ) ≤ edge Y i (j+1) := mem_filter

lemma sub_cell (Y : ℝ) (i j : ℕ) : cell Y i j ⊆ base Y := filter_subset ..

lemma cell_segment (Y : ℝ) (i j : ℕ) : Segment Y (cell Y i j) := by
  refine ⟨sub_cell ..,fun a ha b hb k hl hu => mem_cell.mpr ?_⟩
  exact ⟨(Segment.all Y).between a ((sub_cell ..) ha) b ((sub_cell ..) hb) k hl hu,
    (mem_cell.mp ha).2.1.trans_le (Nat.cast_le.mpr hl),
    (Nat.cast_le.mpr hu).trans (mem_cell.mp hb).2.2⟩

lemma edge_gap (Y : ℝ) (i j : ℕ) : edge Y i (j+1) = edge Y i j + Y/2^i := by
  simp only [edge,Nat.cast_add,Nat.cast_one]; ring

lemma edge_mono (hy : 0 ≤ Y) (i : ℕ) : Monotone (edge Y i) := by
  intro j u hj; unfold edge; gcongr

lemma edge_first (Y : ℝ) (i : ℕ) : edge Y i 0 = 0 := by simp [edge]
lemma edge_last (Y : ℝ) (i : ℕ) : edge Y i (2^i) = Y := by
  unfold edge; push_cast; field_simp

lemma edge_double (Y : ℝ) (i j : ℕ) : edge Y (i+1) (2*j) = edge Y i j := by
  unfold edge; push_cast; rw [pow_succ]; field_simp

lemma edge_next (Y : ℝ) (i j : ℕ) : edge Y (i+1) (2*j+1+1) = edge Y i (j+1) := by
  rw [show 2*j+1+1=2*(j+1) by omega,edge_double]

theorem root (hy : 0 ≤ Y) : cell Y 0 0 = base Y := by
  ext n; rw [mem_cell,edge_first,show edge Y 0 (0+1) = Y from edge_last Y 0,
    ← mem_base hy,and_self]

lemma split_cell (hy : 0 ≤ Y) (i j : ℕ) :
    cell Y i j = cell Y (i+1) (2*j) ∪ cell Y (i+1) (2*j+1) := by
  have ha := edge_mono hy (i+1) (show 2*j ≤ 2*j+1 by omega)
  have hb := edge_mono hy (i+1) (show 2*j+1 ≤ 2*j+1+1 by omega)
  rw [edge_double] at ha; rw [edge_next] at hb
  ext n; rw [mem_union,mem_cell,mem_cell,mem_cell,edge_double,edge_next]
  constructor
  · intro h
    rcases le_or_gt (n:ℝ) (edge Y (i+1) (2*j+1)) with hh|hh
    · exact Or.inl ⟨h.1,h.2.1,hh⟩
    · exact Or.inr ⟨h.1,hh,h.2.2⟩
  · rintro (h|h)
    · exact ⟨h.1,h.2.1,h.2.2.trans hb⟩
    · exact ⟨h.1,ha.trans_lt h.2.1,h.2.2⟩

theorem ordered (hy : 0 ≤ Y) (hu : j < u) (ha : a ∈ cell Y i j)
    (hb : b ∈ cell Y i u) : a < b :=
  Nat.cast_lt.mp <| ((mem_cell.mp ha).2.2.trans (edge_mono hy i hu)).trans_lt (mem_cell.mp hb).2.1

theorem unique (hy : 0 ≤ Y) (ha : n ∈ cell Y i j) (hb : n ∈ cell Y i u) : j = u :=
  le_antisymm (le_of_not_gt fun h => (ordered hy h hb ha).false)
    (le_of_not_gt fun h => (ordered hy h ha hb).false)

theorem disjoint (hy : 0 ≤ Y) (i : ℕ) (h : j ≠ u) : Disjoint (cell Y i j) (cell Y i u) :=
  disjoint_left.mpr fun _ hj hu => h (unique hy hj hu)

theorem sum_cell (hy : 0 ≤ Y) (i j : ℕ) (f : ℕ → F) :
    ∑ n ∈ cell Y i j, f n =
      (∑ n ∈ cell Y (i+1) (2*j), f n) + ∑ n ∈ cell Y (i+1) (2*j+1), f n := by
  rw [split_cell hy,sum_union (disjoint hy _ (by omega))]

theorem pairs (i : ℕ) (f : ℕ → F) :
    ∑ j ∈ axis (i+1), f j = ∑ j ∈ axis i, (f (2*j)+f (2*j+1)) := by
  unfold axis; rw [pow_succ']
  generalize 2^i = p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2*(p+1)=2*p+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

theorem sum_level (hy : 0 ≤ Y) (i : ℕ) (f : ℕ → F) :
    ∑ j ∈ axis i, ∑ n ∈ cell Y i j, f n = ∑ n ∈ base Y, f n := by
  induction i with
  | zero => simp [axis,root hy]
  | succ i ih =>
    rw [pairs,← ih]; exact sum_congr rfl fun j _ => (sum_cell hy i j f).symm

lemma edge_nn (hy : 0 ≤ Y) (i j : ℕ) : 0 ≤ edge Y i j := by unfold edge; positivity

theorem card (hy : 0 ≤ Y) (i j : ℕ) :
    ((cell Y i j).card:ℝ) ≤ Y/2^i+1 := by
  have ha := edge_nn hy i j
  have hb := edge_nn hy i (j+1)
  have he := edge_mono hy i (Nat.le_succ j)
  have hs : cell Y i j ⊆ Ioc ⌊edge Y i j⌋₊ ⌊edge Y i (j+1)⌋₊ := by
    intro n hn
    rw [mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]
    exact (mem_cell.mp hn).2
  refine le_trans (Nat.cast_le.mpr <| card_le_card hs) ?_
  rw [Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono he)]
  linarith [Nat.floor_le hb,Nat.lt_floor_add_one (edge Y i j),edge_gap Y i j]

theorem short_card (hy : 0 ≤ Y) (h : (2:ℝ)^i ≤ Y) (j : ℕ) :
    ((cell Y i j).card:ℝ) ≤ 2*(Y/2^i) :=
  (card hy i j).trans (by linarith [(one_le_div (by positivity : 0 < (2:ℝ)^i)).mpr h])

theorem single (hi : Y ≤ (2:ℝ)^i) (ha : a ∈ cell Y i j) (hb : b ∈ cell Y i j) : a = b := by
  have h (u : ℕ) (hu : u ∈ cell Y i j) (v : ℕ) (hv : v ∈ cell Y i j) : u < v+1 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_one]
    linarith [(mem_cell.mp hu).2.2,(mem_cell.mp hv).2.1,edge_gap Y i j,
      (div_le_one (by positivity : 0 < (2:ℝ)^i)).mpr hi]
  exact Nat.le_antisymm (Nat.le_of_lt_succ (h a ha b hb)) (Nat.le_of_lt_succ (h b hb a ha))

lemma axis_card (i : ℕ) : ((axis i).card:ℝ) = 2^i := by simp [axis]

end Tree

end
end
end Axes
