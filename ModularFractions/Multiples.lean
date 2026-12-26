module

public import ModularFractions.Shape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summing the congruence costs over divisors -/

namespace Axes
open Finset

@[expose] public section
noncomputable section

def reduced (r f : ℕ) := r / r.gcd f

theorem reduced_pos {r : ℕ} (hr : 0 < r) (f : ℕ) : 0 < reduced r f :=
  Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hr)

theorem reduced_dvd {r f n : ℕ} (hr : 0 < r) (hrn : r ∣ n) (hfn : f ∣ n) :
    reduced r f ∣ n/f := by
  rw [Nat.dvd_div_iff_mul_dvd hfn, reduced]
  have he : f * (r / r.gcd f) = r.lcm f := by
    apply mul_left_cancel₀ (Nat.gcd_pos_of_pos_left f hr).ne'
    rw [mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.gcd_mul_lcm,
      mul_comm f]
  exact he.symm ▸ Nat.lcm_dvd hrn hfn

theorem inj_div {S : Finset ℕ} {f : ℕ} (h : ∀ i ∈ S, f ∣ i) :
    Set.InjOn (fun i ↦ i/f) ↑S := by
  intro i hi j hj he
  exact (Nat.div_mul_cancel (h i hi)).symm.trans
    ((congrArg (· * f) he).trans (Nat.div_mul_cancel (h j hj)))

theorem count_multiples {S : Finset ℕ} {r : ℕ} (hr : 0 < r) {U : ℝ} (hu : 0 ≤ U)
    (hs : ∀ n ∈ S, 0 < n ∧ r ∣ n ∧ (n:ℝ) ≤ U) :
    (S.card : ℝ) ≤ U/r := by
  have hc : S.card ≤ (Icc 1 ⌊U/r⌋₊).card := by
    apply card_le_card_of_injOn (fun i ↦ i/r) _ (inj_div fun i hi ↦ (hs i hi).2.1)
    intro n hn
    obtain ⟨h0,hd,he⟩ := hs n hn
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) hr, Nat.le_floor ?_⟩
    rw [Nat.cast_div hd (by positivity)]
    exact div_le_div_of_nonneg_right he (by positivity)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

def smallRange (Y : ℝ) := Icc 1 ⌊2*Y⌋₊

theorem mem_smallRange {Y : ℝ} (hy : 0 ≤ Y) {n : ℕ} :
    n ∈ smallRange Y ↔ 0 < n ∧ (n:ℝ) ≤ 2*Y := by
  rw [smallRange,mem_Icc,Nat.le_floor_iff (by positivity)]
  rfl

theorem sum_over_divisors {S : Finset ℕ} {Y : ℝ} (hy : 0 ≤ Y)
    (hs : ∀ n ∈ S, 0 < n ∧ (n:ℝ) ≤ 2*Y) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ S, ∑ f ∈ n.divisors, g n f =
      ∑ f ∈ smallRange Y, ∑ n ∈ S with f ∣ n, g n f := by
  simp only [sum_filter]
  rw [sum_comm (s := smallRange Y)]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [← sum_filter]
  have he : n.divisors = (smallRange Y).filter (fun f ↦ f ∣ n) := by
    ext f
    rw [mem_filter, Nat.mem_divisors, mem_smallRange hy]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 (hs n hn).1,
      (Nat.cast_le.mpr (Nat.le_of_dvd (hs n hn).1 h.1)).trans (hs n hn).2⟩,h.1⟩,
      fun h ↦ ⟨h.2,(hs n hn).1.ne'⟩⟩
  rw [he]

variable {r : ℕ} {Y P L : ℝ}

theorem gcd_harmonic (h : Allowance Y P L) (hr : 0 < r) :
    ∑ f ∈ smallRange Y, (r.gcd f : ℝ) / f ≤ tau r * L := by
  have hm : ∀ f ∈ smallRange Y, r.gcd f ∈ r.divisors :=
    fun _ _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hr.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm,tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd ↦ ?_
  let T := (smallRange Y).filter fun f ↦ r.gcd f = d
  have hg (f) (hf : f ∈ T) : d ∣ f := by
    rw [← (mem_filter.mp hf).2]
    exact Nat.gcd_dvd_right _ _
  have hx : T.image (fun i ↦ i/d) ⊆ smallRange Y := by
    intro x hmem
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hmem
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hf).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl (hg f hf)) (Nat.pos_of_mem_divisors hd),
      (Nat.div_le_self _ _).trans hu⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hx
    (f := fun i : ℕ ↦ (i : ℝ)⁻¹) (fun i _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg i))).trans h.harm)
  rw [sum_image (inj_div hg)]
  refine le_of_eq (sum_congr rfl fun f hf ↦ ?_)
  rw [(mem_filter.mp hf).2, Nat.cast_div (hg f hf) (by have := Nat.pos_of_mem_divisors hd; positivity),
    inv_div]

theorem reduced_harmonic (h : Allowance Y P L) (hr : 0 < r) (hr' : (r:ℝ) ≤ 2*Y) :
    ∑ f ∈ smallRange Y, ((f:ℝ) * reduced r f)⁻¹ ≤ L^2 / (r:ℝ) := by
  have he (f : ℕ) : ((f:ℝ) * reduced r f)⁻¹ = (r.gcd f : ℝ) / f / r := by
    have hg := Nat.gcd_pos_of_pos_left f hr
    rw [reduced,Nat.cast_div (Nat.gcd_dvd_left _ _) (by positivity),
      ← mul_div_assoc, inv_div, div_div]
  simp_rw [he]
  rw [← sum_div,sq]
  exact div_le_div_of_nonneg_right ((gcd_harmonic h hr).trans
    (mul_le_mul_of_nonneg_right (h.small hr') h.pos.le)) (Nat.cast_nonneg _)

end
end
end Axes
