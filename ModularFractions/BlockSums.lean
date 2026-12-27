module

public import ModularFractions.IntervalSup
public import ModularFractions.MeshSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the variable-endpoint bounds over every sampled pair in a block -/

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

def group (X Q : ℝ) (I : Finset ℕ) (P : Finset ℕ → Prop) (α : ℕ → ℕ) (β : ℕ → ℂ) :=
  ∑ q ∈ dyad Q, ∑ m ∈ I, spread X P β q m (α q)

theorem group_pairs (X Q : ℝ) (I : Finset ℕ) (P : Finset ℕ → Prop)
    (α : ℕ → ℕ) (β : ℕ → ℂ) :
    group X Q I P α β = ∑ u ∈ pairs Q I, spread X P β u.1 u.2 (α u.1) := by
  rw [group,sum_pairs]
  refine sum_congr rfl fun q _ ↦ Eq.symm (sum_subset (filter_subset _ _) ?_)
  intro i hi he
  exact spread_zero (fun hc ↦ he (mem_filter.mpr ⟨hi,hc⟩)) _ _ _ _

def mainError (X M N Q : ℝ) (w : ℕ) := 24*N*length X M N Q/w

theorem Window.main_nn (h : Window X M N Q U k) (w : ℕ) : 0 ≤ mainError X M N Q w :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.npos.le) h.len_pos.le) (Nat.cast_nonneg w)

theorem Window.main_le (h : Window X M N Q U k) (w : ℕ) (hI : Piece M I) :
    ((pairs Q I).card:ℝ) * mainError X M N Q w ≤ 96*X/w := by
  refine (mul_le_mul_of_nonneg_right (card_pairs h.qpos.le h.mpos.le hI) (h.main_nn w)).trans_eq ?_
  unfold mainError
  calc
    _ = 96*(length X M N Q * (Q*M*N))/w := by ring
    _ = _ := by rw [h.len_mul]

theorem Window.coarse (h : Window X M N Q U k) (hI : Piece M I)
    (hw : Padding p w k X U ε) (hc : (w:ℝ) ≤ 4*length X M N Q) (α : ℕ → ℕ)
    (hβ : ∀ i, ‖β i‖ ≤ 1) :
    group X Q I (Piece N) α β ≤ 96*X/w := by
  have hn := h.npos
  have hw' := hw.positive
  rw [group_pairs]
  refine le_trans (b := ∑ _ ∈ pairs Q I, mainError X M N Q w) ?_ ?_
  · refine sum_le_sum fun u hu ↦ spread_le (h.main_nn w) ?_
    have hq := h.qpos.trans ((mem_dyad h.qpos.le).mp (mem_pairs.mp hu).1.1).1
    intro y hy _ J hJ
    refine (hJ.trivial hn.le (by exact_mod_cast hq) hy hβ _ _).trans ?_
    rw [mainError,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc hn.le,h.len_pos]
  rw [sum_const,nsmul_eq_mul]
  exact h.main_le w hI

theorem Mesh.per_pair (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k)
    (hI : Piece M I) (hw : Padding p w k X U ε) (α : ℕ → ℕ)
    (hβ : ∀ i, ‖β i‖ ≤ 1) {u : ℕ × ℕ} (hu : u ∈ pairs Q I) :
    spread X (Piece N) β u.1 u.2 (α u.1) ≤ mainError X M N Q w +
      penalty p l w * jointMax N (band p l) k β u.1 (label u.1 (α u.1) u.2) := by
  obtain ⟨⟨hq,hm⟩,hc⟩ := mem_pairs.mp hu
  have hq' := ((mem_dyad h.qpos.le).mp hq).1
  have hi := hI.lower u.2 hm
  refine spread_le (add_nonneg (h.main_nn w) (mul_nonneg (penalty_nn ..) (jointMax_nn ..))) ?_
  intro y hy hy' J hJ
  refine (hJ.estimate h.npos (by exact_mod_cast h.qpos.trans hq') hc hy hβ _ h.order
    (g.accurate h hw) (h.interval_le hy' hq'.le hi) h.len_le (g.extent hw.one)).trans ?_
  exact add_le_add (g.small_error h.len_pos hw.positive h.npos.le) le_rfl

def groupCost (B : ℝ) (p k : ℕ) := 96 + 2 * singleCost B p k

theorem groupCost_pos (hB : 0 < B) (p k : ℕ) : 0 < groupCost B p k := by
  unfold groupCost
  linarith [singleCost_one hB p k]

theorem Mesh.aggregate (g : Mesh p l w (length X M N Q)) (h : Window X M N Q U k)
    (hw : Padding p w k X U ε) (hB : 0 < B) (hp : PowerBound k ε B)
    (hI : Piece M I) (hQ : I ⊆ base Q) (ha : Admissible Q α) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    group X Q I (Piece N) α β ≤ groupCost B p k * X / w := by
  rw [group_pairs]
  refine (sum_le_sum (fun _ hu ↦ g.per_pair h hI hw α hβ hu)).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  unfold jointMax
  rw [sum_add_distrib,mul_add]
  refine (add_le_add (h.main_le w hI)
    (add_le_add (g.weighted_samples h hw hB hp hI hQ ha hβ)
      (g.weighted_samples h hw hB hp hI hQ ha (modulus_bound hβ)))).trans_eq ?_
  unfold groupCost
  ring

theorem Window.block_bound (h : Window X M N Q U k) (hw : Padding p w k X U ε)
    (hB : 0 < B) (hp : PowerBound k ε B)
    (hI : Piece M I) (hQ : I ⊆ base Q) (ha : Admissible Q α) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    group X Q I (Piece N) α β ≤ groupCost B p k * X / w := by
  rcases le_total (w:ℝ) (4*length X M N Q) with hc|hc
  · refine (h.coarse hI hw hc α hβ).trans ?_
    have he : 96 ≤ groupCost B p k := by unfold groupCost; linarith [singleCost_one hB p k]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he h.positive.le) (by positivity)
  obtain ⟨l,g⟩ := mesh_exists p h.len_pos hw.one hc
  exact g.aggregate h hw hB hp hI hQ ha hβ

end Bilinear

end
end
end Axes
