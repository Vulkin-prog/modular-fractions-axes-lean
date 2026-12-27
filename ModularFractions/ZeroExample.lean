module

public import ModularFractions.PulseRows
public import ModularFractions.PrimeModuli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Size of the omitted residue at equal lengths -/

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

open BrunTitchmarsh Filter

theorem dyad_lower (hN : 2 ≤ N) : N/2 ≤ ((dyad N).card:ℝ) := by
  rw [dyad,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : N ≤ 2*N))]
  linarith [Nat.lt_floor_add_one (2*N),Nat.floor_le (by linarith : 0 ≤ N)]

theorem zero_lower (hq : q.Prime) (hN : 2 ≤ N) (hn : 2*N < q) :
    N^2/12 ≤ ‖rectangle N (flat N) q 0 (front N) (dyad N)‖ := by
  rw [flat_zero hq (by linarith) hn]
  have hh : N/2 ≤ (⌊N⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one N]
  have hl := mul_le_mul (dyad_lower hN) hh (by linarith) (by positivity)
  linarith

def zeroPart (Q N : ℝ) (k : ℕ) :=
  ∑ q ∈ primeBlock Q, ‖rectangle N (flat N) q 0 (front N) (dyad N)‖^(2*k) / (q:ℝ)

theorem one_prime (hk : 2 ≤ k) (hN : 2 ≤ N) (he : N^k = Q) (hq : q ∈ primeBlock Q) :
    (N^2/12)^(2*k)/(2*Q) ≤
      ‖rectangle N (flat N) q 0 (front N) (dyad N)‖^(2*k) / (q:ℝ) := by
  have hn : 0 < N := by linarith
  have hQ : 0 < Q := he ▸ pow_pos hn k
  obtain ⟨hl,hh⟩ := (mem_dyad hQ.le).mp (mem_filter.mp hq).1
  have hu : 2*N < q := by
    have hc := pow_le_pow_right₀ (by linarith : 1 ≤ N) hk
    nlinarith
  exact div_le_div₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (zero_lower (mem_filter.mp hq).2 hN hu) _)
    (hQ.trans hl) hh

theorem large_zero (hk : 2 ≤ k) :
    ∀ᶠ Q : ℝ in atTop,
      let N := Q^((1:ℝ)/k)
      Panel N N (flat N) ∧ Q^4/(8*12^(2*k)*log Q) ≤ zeroPart Q N k ∧
        price N N Q k = 2*Q^3 := by
  have hk' : 0 < k := by omega
  filter_upwards [prime_lower,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < (1:ℝ)/k)).eventually (eventually_ge_atTop 2)]
    with Q hp hQ hn
  let N := Q^((1:ℝ)/k)
  have he : N^k = Q := Bilinear.power_root (by linarith) hk'
  have hl := log_pos hQ
  have hq := zero_lt_one.trans hQ
  have hn' : 2 ≤ N := hn
  have hv : 0 < N := by linarith
  refine ⟨flat_panel hv.le _,?_,?_⟩
  · have hh := sum_le_sum fun q hq ↦ one_prime hk hn' he hq
    rw [sum_const,nsmul_eq_mul] at hh
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hp (by positivity :
      0 ≤ (N^2/12)^(2*k)/(2*Q))).trans hh)
    rw [div_pow,← pow_mul,show 2*(2*k) = k*4 by ring,pow_mul N,he]
    exact le_of_eq (by field_simp; norm_num)
  change price N N Q k = 2*Q^3
  rw [price,mul_pow,he,mul_comm 2 k,pow_mul,he]
  field_simp
  ring

theorem complementary_example :
    (3:ℚ)/5+3/7-3/8-4/9 = 527/2520 ∧ (527:ℕ) = 31*17 ∧
    (2520:ℕ) = 5*7*8*9 ∧ (2520:ℕ).Coprime 31 ∧ (2520:ℕ).Coprime 17 ∧
    (5:ℕ).Coprime 7 ∧ (5:ℕ).Coprime 8 ∧ (5:ℕ).Coprime 9 ∧
    (7:ℕ).Coprime 8 ∧ (7:ℕ).Coprime 9 ∧ (8:ℕ).Coprime 9 := by
  constructor
  · norm_num
  decide

end Examples

end
end
end Axes
