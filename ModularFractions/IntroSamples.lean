module

public import ModularFractions.SampledPairs
public import ModularFractions.ModularMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The application of the modular moment in the introductory sampling estimate -/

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
variable {g : ArrayRows}

def sampledClass (M N H : ℝ) (k : ℕ) (g : ArrayRows) (q r : ℕ) :=
  ∑ m ∈ base M with m.Coprime q, peak N H k (both N g q (label q r m))

def sampleMax (M N H : ℝ) (k : ℕ) (g : ArrayRows) (q : ℕ) :=
  if h : (reduced q).Nonempty then
    (reduced q).sup' h (sampledClass M N H k g q)
  else 0

def sampleTotal (Q M N H : ℝ) (k : ℕ) (g : ArrayRows) :=
  ∑ q ∈ dyad Q, sampleMax M N H k g q

theorem sample_eq (hq : 1 ≤ Q) (M N H : ℝ) (k : ℕ) (g : ArrayRows) :
    ∃ α, Admissible Q α ∧ sampleTotal Q M N H k g =
      ∑ u ∈ pairs Q (base M), peak N H k (both N g u.1 (label u.1 (α u.1) u.2)) := by
  have he (q : ℕ) : ∃ r : ℕ, q ∈ dyad Q → r ∈ reduced q ∧
      sampleMax M N H k g q = sampledClass M N H k g q r := by
    by_cases h : q ∈ dyad Q
    · have hq' := hq.trans_lt ((mem_dyad (zero_le_one.trans hq)).mp h).1
      have hn := reduced_nonempty (show 1 < q by exact_mod_cast hq')
      obtain ⟨r,hr,he⟩ := exists_mem_eq_sup' hn (sampledClass M N H k g q)
      exact ⟨r,fun _ ↦ ⟨hr,by rw [sampleMax,dite_eq_left hn]; exact he⟩⟩
    exact ⟨0,fun h' ↦ (h h').elim⟩
  choose α hα using he
  refine ⟨α,fun q h ↦ (hα q h).1,?_⟩
  rw [sampleTotal,sum_pairs]
  exact sum_congr rfl fun q h ↦ (hα q h).2

theorem samples_holder (hk : 0 < k) (hq : 1 ≤ Q) (hm : 1 ≤ M) (hu : M ≤ Q)
    (N H : ℝ) (g : ArrayRows) :
    sampleTotal Q M N H k g ^ (2*k) ≤ (2*Q*M)^(2*k-1) *
      (2*Q*peakSum N H Q k (both N g)) := by
  have hp := zero_le_one.trans hq
  have hp' := zero_le_one.trans hm
  let f (q : ℕ) (z : ℤ) := peak N H k (both N g q z)
  have hf (q : ℕ) (z : ℤ) : 0 ≤ f q z := by
    obtain ⟨w,hw⟩ := ranges_nonempty N H k
    exact (norm_nonneg _).trans (le_peak (both N g q z) hw)
  obtain ⟨α,ha,he⟩ := sample_eq hq M N H k g
  rw [he]
  have hcard : ((pairs Q (base M)).card:ℝ) ≤ 2*Q*M := by
    refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ?_
    rw [card_product,Nat.cast_mul,base,Nat.card_Ioc,tsub_zero]
    exact mul_le_mul (Shape.count_dyad hp) (Nat.floor_le hp') (by positivity) (by positivity)
  have hI : base M ⊆ base Q := Ioc_subset_Ioc le_rfl (Nat.floor_mono hu)
  have ht := pow_sum_le_card_mul_sum_pow (s := pairs Q (base M))
    (f := fun u ↦ f u.1 (label u.1 (α u.1) u.2)) (fun _ _ ↦ hf ..) (2*k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at ht
  exact ht.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hcard _)
    (sample_moment hp hI ha (f := fun q z ↦ f q z^(2*k)) (fun q z ↦ pow_nonneg (hf q z) _))
    (sum_nonneg fun _ _ ↦ pow_nonneg (hf ..) _) (by positivity))

/-- The sampling estimate in §2, raised to the power 2k. -/
theorem intro_bound (hk : 0 < k) (he : 0 < ε) :
    ∃ B, 0 < B ∧ ∀ {Q M N H : ℝ} {g : ArrayRows},
      1 ≤ H → H ≤ N → 1 ≤ M → M ≤ Q → N^k ≤ Q → Panel N H g →
      sampleTotal Q M N H k g ^ (2*k) ≤ B*Q^ε*(Q*M)^(2*k-1)*Q^2*(H*N)^k := by
  obtain ⟨B,hB,h⟩ := both_maxima hk he
  refine ⟨2^(2*k-1)*4*B*6^ε,by positivity,?_⟩
  intro Q M N H g hh hn hm hq hn' hg
  have hnq : N ≤ Q := (le_self_pow₀ (hh.trans hn) hk.ne').trans hn'
  have hq' := zero_lt_one.trans_le (hm.trans hq)
  have hh' := zero_lt_one.trans_le hh
  have hp := hh'.trans_le hn
  have hm' := zero_lt_one.trans_le hm
  have hs : size N H Q ^ ε ≤ 6^ε * Q^ε := by
    rw [← Real.mul_rpow (by norm_num) hq'.le]
    apply Real.rpow_le_rpow (by unfold size; positivity) _ he.le
    unfold size
    linarith
  have ht : price N H Q k ≤ (H*N)^k * (2*Q) := by
    have hu : N^(2*k)/Q ≤ Q := by
      rw [div_le_iff₀ hq',mul_comm 2 k,pow_mul,← sq]
      exact pow_le_pow_left₀ (by positivity) hn' _
    exact mul_le_mul_of_nonneg_left (by linarith : Q+N^(2*k)/Q ≤ 2*Q) (by positivity)
  have hw := (h hh hn (by linarith : 1/2 ≤ Q) hg).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hs hB.le) ht (by unfold price; positivity) (by positivity))
  refine (samples_holder hk (hm.trans hq) hm hq N H g).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity))
      (by positivity)).trans_eq ?_)
  rw [mul_assoc (2:ℝ) Q M,mul_pow 2]
  ring

theorem intro_ratio (hk : 2 ≤ k) (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N) (hx : 0 < X) :
    (Q*M)^(2*k-1)*Q^2*((M*N*Q/X)*N)^k / (Q*M*N)^(2*k) =
      M^(k-1)*Q^(k+1)/X^k := by
  have hc : 0 < Q*M := by positivity
  have h₁ := pow_sub₀ (Q*M) hc.ne' (show 1 ≤ 2*k by omega)
  have h₂ := pow_sub₀ M hm.ne' (show 1 ≤ k by omega)
  rw [h₁,h₂,pow_one,pow_one,pow_succ,mul_pow (Q*M) N,
    show M*N*Q/X*N = (M*N*Q*N)/X by ring,div_pow,mul_pow (M*N*Q) N,mul_pow (M*N) Q,mul_pow M N,mul_pow Q M]
  field_simp
  ring

end Bilinear

end
end
end Axes
