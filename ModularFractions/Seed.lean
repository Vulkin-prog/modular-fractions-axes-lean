module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Associated

/-!
Selected arguments from "Moments of modular fractions and the
Brun–Titchmarsh inequality for almost all moduli".

Brice Pouly. CC BY 4.0. Produced with substantial assistance from
OpenAI Codex (GPT-6). Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
This file proves local statements about finite sums, divisibility and
exponents. It does not formalize the analytic estimates or the sieve.
-/

@[expose] public section
namespace Axes

open Finset

section Pairs

variable {V E A : Type*} [DecidableEq V] [DecidableEq E]

/-- Endpoints of the edge carrying a shared variable. -/
def touches (a b : E → V) (i : V) (e : E) : Prop := i = a e ∨ i = b e

instance (a b : E → V) (i : V) (e : E) : Decidable (touches a b i e) := by
  unfold touches
  infer_instance

/-- Independence from all coordinates outside the incident edges. -/
def localRows (a b : E → V) (f : V → (E → A) → ℝ) : Prop :=
  ∀ i e x y, ¬ touches a b i e → f i (Function.update x e y) = f i x

/-- Summation over the specified coordinates of a finite array. -/
def sumEdges (T : Finset A) : List E → ((E → A) → ℝ) → (E → A) → ℝ
  | [], g => g
  | e :: l, g => sumEdges T l (fun x => ∑ y ∈ T, g (Function.update x e y))

/-- The same sum, retaining only coordinates incident to a vertex. -/
def sumHere (T : Finset A) (a b : E → V) (i : V) :
    List E → ((E → A) → ℝ) → (E → A) → ℝ
  | [], g => g
  | e :: l, g => sumHere T a b i l
      (if touches a b i e then (fun x => ∑ y ∈ T, g (Function.update x e y)) else g)

noncomputable def step (T : Finset A) (a b : E → V) (f : V → (E → A) → ℝ)
    (e : E) (i : V) (x : E → A) : ℝ :=
  if touches a b i e then Real.sqrt (∑ y ∈ T, f i (Function.update x e y) ^ 2)
  else f i x

theorem sumEdges_mono (T : Finset A) (l : List E) (g h : (E → A) → ℝ)
    (hyp : ∀ x, g x ≤ h x) (x : E → A) : sumEdges T l g x ≤ sumEdges T l h x := by
  induction l generalizing g h with
  | nil => exact hyp x
  | cons e l ih =>
    simp only [sumEdges]
    apply ih
    intro z
    exact sum_le_sum (fun y _ => hyp _)

theorem step_local (T : Finset A) (a b : E → V) (f : V → (E → A) → ℝ)
    (hf : localRows a b f) (e : E) : localRows a b (step T a b f e) := by
  intro i d x y hd
  by_cases hi : touches a b i e
  · have hde : d ≠ e := by
      intro h
      exact hd (h.symm ▸ hi)
    simp only [step, ite_eq_left hi]
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro z _
    rw [Function.update_comm hde, hf i d _ y hd]
  · simp only [step, ite_eq_right hi, hf i d x y hd]

theorem step_nonneg (T : Finset A) (a b : E → V) (f : V → (E → A) → ℝ)
    (hn : ∀ i x, 0 ≤ f i x) (e : E) : ∀ i x, 0 ≤ step T a b f e i x := by
  intro i x
  unfold step
  split
  · exact Real.sqrt_nonneg _
  · exact hn i x

/-- One step of the pair expansion. The two endpoints are distinct. -/
theorem one_edge (S : Finset V) (T : Finset A) (a b : E → V)
    (f : V → (E → A) → ℝ) (hf : localRows a b f) (hn : ∀ i x, 0 ≤ f i x)
    (e : E) (ha : a e ∈ S) (hb : b e ∈ S) (hab : a e ≠ b e) (x : E → A) :
    ∑ y ∈ T, (∏ i ∈ S, f i (Function.update x e y)) ≤
      ∏ i ∈ S, step T a b f e i x := by
  let R := (S.erase (a e)).erase (b e)
  let c := ∏ i ∈ R, f i x
  have hc : 0 ≤ c := prod_nonneg (fun i _ => hn i x)
  have he (i : V) (hi : i ∈ R) : ¬ touches a b i e := by
    obtain ⟨hb', ha'⟩ := mem_erase.mp hi
    exact not_or.mpr ⟨(mem_erase.mp ha').1, hb'⟩
  have hbe : b e ∈ S.erase (a e) := mem_erase.mpr ⟨hab.symm, hb⟩
  have decomp (p : V → ℝ) : ∏ i ∈ S, p i =
      p (a e) * p (b e) * ∏ i ∈ R, p i := by
    rw [← mul_prod_erase S p ha, ← mul_prod_erase _ p hbe, ← mul_assoc]
  have h1 (y : A) : ∏ i ∈ S, f i (Function.update x e y) =
      f (a e) (Function.update x e y) * f (b e) (Function.update x e y) * c := by
    rw [decomp]
    apply congrArg (fun u : ℝ => f (a e) (Function.update x e y) * f (b e) (Function.update x e y) * u)
    exact prod_congr rfl fun i hi => hf i e x y (he i hi)
  have h2 : ∏ i ∈ R, step T a b f e i x = c := by
    exact prod_congr rfl (fun i hi => ite_eq_right (he i hi))
  have ha' : touches a b (a e) e := Or.inl rfl
  have hb' : touches a b (b e) e := Or.inr rfl
  simp only [h1, ← sum_mul]
  rw [decomp, h2]
  apply mul_le_mul_of_nonneg_right _ hc
  simp only [step, ite_eq_left ha', ite_eq_left hb']
  rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq T
    (fun y => f (a e) (Function.update x e y))
    (fun y => f (b e) (Function.update x e y)))

/-- Iterated Cauchy–Schwarz. With one coordinate for each edge,
one gets a local square sum at each vertex, over its incident edges. -/
theorem pair_contraction (S : Finset V) (T : Finset A) (a b : E → V)
    (ha : ∀ e, a e ∈ S) (hb : ∀ e, b e ∈ S) (hab : ∀ e, a e ≠ b e)
    (l : List E) (f : V → (E → A) → ℝ) (hf : localRows a b f)
    (hn : ∀ i x, 0 ≤ f i x) (x : E → A) :
    sumEdges T l (fun z => ∏ i ∈ S, f i z) x ≤
      ∏ i ∈ S, Real.sqrt (sumHere T a b i l (fun z => f i z ^ 2) x) := by
  induction l generalizing f with
  | nil =>
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    simp [sumHere, Real.sqrt_sq (hn i x)]
  | cons e l ih =>
    rw [sumEdges]
    refine le_trans (sumEdges_mono T l _ _ (one_edge S T a b f hf hn e
        (ha e) (hb e) (hab e)) x) ?_
    refine le_trans (ih _ (step_local T a b f hf e) (step_nonneg T a b f hn e)) ?_
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    rw [sumHere]
    apply congrArg Real.sqrt
    apply congrArg (fun g => sumHere T a b i l g x)
    funext z
    by_cases h : touches a b i e
    · simp only [step, ite_eq_left h]
      exact Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
    · simp only [step, ite_eq_right h]

end Pairs

section Complement

variable {ι : Type*} [DecidableEq ι]

/-- Numerator over the product of the denominators. -/
def delta (s : Finset ι) (n h : ι → ℤ) : ℤ :=
  ∑ i ∈ s, h i * ∏ j ∈ s.erase i, n j

/-- At every prime of the product there is a unique contributing index,
provided the denominators are pairwise coprime and fractions reduced.
The two coprimality hypotheses are in their local form at p. -/
theorem complement (s : Finset ι) (n h : ι → ℤ) (p : ℤ) (hp : Prime p)
    (hred : ∀ i ∈ s, p ∣ n i → ¬ p ∣ h i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p ∣ n i → ¬ p ∣ n j)
    (hdiv : p ∣ ∏ i ∈ s, n i) : ¬ p ∣ delta s n h := by
  obtain ⟨i, hi, hpi⟩ := (hp.dvd_finsetProd_iff n).mp hdiv
  have hn : ¬ p ∣ ∏ j ∈ s.erase i, n j := by
    apply hp.not_dvd_finsetProd
    intro j hj
    obtain ⟨hji, hj'⟩ := mem_erase.mp hj
    exact hpair i hi j hj' hji.symm hpi
  have hother : p ∣ ∑ j ∈ s.erase i, h j * ∏ v ∈ s.erase j, n v := by
    apply dvd_sum
    intro j hj
    have hij := (mem_erase.mp hj).1.symm
    exact dvd_mul_of_dvd_right (dvd_trans hpi (dvd_prod_of_mem n
      (mem_erase.mpr ⟨hij, hi⟩))) _
  unfold delta
  rw [← add_sum_erase _ _ hi, dvd_add_left hother]
  exact fun H => (hp.dvd_or_dvd H).elim (hred i hi hpi) hn

/-- The arithmetic obstruction at shared primes. -/
theorem shared (s : Finset ι) (n h : ι → ℤ) (p : ℤ) (i j : ι)
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hpi : p ∣ n i) (hpj : p ∣ n j) :
    p ∣ delta s n h := by
  apply dvd_sum
  intro v _
  apply dvd_mul_of_dvd_right
  by_cases hv : i = v
  · subst v
    exact dvd_trans hpj (dvd_prod_of_mem n (mem_erase.mpr ⟨hne.symm, hj⟩))
  · exact dvd_trans hpi (dvd_prod_of_mem n (mem_erase.mpr ⟨hv, hi⟩))

/-- The product counted after a geometric sum cannot be zero,
including at a nonzero nonunit residue. -/
theorem residue_product {q : ℕ} (x : ZMod q) (m z : ℤ)
    (h : ((m * z : ℤ) : ZMod q) = x) (hx : x ≠ 0) : m * z ≠ 0 := by
  intro hz
  apply hx
  rw [← h, hz, Int.cast_zero]

/-- The scaling used after fixing r and f | r acts injectively and
cannot send a nonzero element to zero. -/
theorem scaling {q : ℕ} (r u f : ZMod q) (hru : r * u = 1) (hf : f ∣ r) :
    Function.Injective (fun x : ZMod q => x * f * u) ∧
       ∀ x : ZMod q, x ≠ 0 → x * f * u ≠ 0 := by
  have hr := IsUnit.of_mul_eq_one _ hru
  have hu := IsUnit.of_mul_eq_one r ((mul_comm u r).trans hru)
  have hfu := isUnit_of_dvd_unit hf hr
  have hinj : Function.Injective (fun x : ZMod q => x * f * u) :=
    fun _ _ h => hfu.mul_right_cancel (hu.mul_right_cancel h)
  refine ⟨hinj, fun x hx h => hx (hinj ?_)⟩
  simp only [zero_mul, h]

end Complement

section Scales

/-- At moment 2(k+1), the three costs at the smaller order. The
auxiliary variable A represents N^k. All three are expressed as
ratios to (Z*N)^(k+1) after paying N^2. The equality for D*S and
the inequality T ≤ S encode the scale comparison with unit constants. -/
theorem smaller_scale (A H N Z Q T S D : ℝ)
    (ha : 0 < A) (hh : 0 < H) (hn : 0 < N) (hz : 1 ≤ Z) (hq : 0 < Q)
    (ht : 0 < T) (hd : 0 < D)
    (hds : D*S = H*N*A^2/Q) (hst : T ≤ S) :
    N/Z * (D + A + H*A^2/(Z*D*S)) ≤
       Q + N*A + H*(N*A)^2/(Z*Q*T) := by
  have hz0 : 0 < Z := by linarith
  have first : N/Z * D ≤ H*(N*A)^2/(Z*Q*T) := by
    have hh' : D*T ≤ H*N*A^2/Q := (mul_le_mul_of_nonneg_left hst hd.le).trans_eq hds
    have h' := (le_div_iff₀ hq).mp hh'
    field_simp
    nlinarith
  have second : N/Z * A ≤ N*A := by
    have h := div_le_self hn.le hz
    exact mul_le_mul_of_nonneg_right h ha.le
  have third : N/Z * (H*A^2/(Z*D*S)) ≤ Q := by
    have hz2 : (1:ℝ) ≤ Z^2 := by nlinarith
    calc
      _ = Q/(Z^2) := by
        rw [mul_assoc Z D S, hds]
        field_simp
      _ ≤ Q := div_le_self hq.le hz2
  linarith

/-- When Z' = max(1,Z/f), the height-to-length ratio cannot grow. -/
theorem rescale (H Z f : ℝ) (hh : 0 ≤ H) (hz : 0 < Z) :
    (H/f) / max 1 (Z/f) ≤ H/Z := by
  have hm : 0 < max 1 (Z/f) := by positivity
  apply (div_le_div_iff₀ hm hz).mpr
  calc
    _ = H * (Z/f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hh

/-- The factor on the second term is (Z/H)^(k-2), for k at least 2. -/
theorem shifted_blocks (j : ℕ) (H Z N Q : ℝ)
    (hh : 0 < H) (hz : 0 < Z) (hzh : Z ≤ H)
    (hn : 0 < N) (hq : 0 < Q) :
    H/Z * (Z*N)^(j+2) * (Q + N^(j+2) + H*N^(2*(j+2))/(Z*Q)) ≤
      (H*N)^(j+2) * (Q + N^(j+2) + N^(2*(j+2))/Q) := by
  have h1 : Z^(j+1) ≤ H^(j+1) := pow_le_pow_left₀ hz.le hzh _
  have h2 : Z^j ≤ H^j := pow_le_pow_left₀ hz.le hzh _
  have qa : 0 ≤ Q + N^(j+2) := by positivity
  have qb : 0 ≤ N^(2*(j+2))/Q := by positivity
  calc
    _ = H * Z^(j+1) * N^(j+2) * (Q + N^(j+2)) +
         H^2 * Z^j * N^(j+2) * (N^(2*(j+2))/Q) := by
      rw [mul_pow]
      field_simp
      ring
    _ ≤ H * H^(j+1) * N^(j+2) * (Q + N^(j+2)) +
         H^2 * H^j * N^(j+2) * (N^(2*(j+2))/Q) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hh.le) (by positivity)) qa
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)) qb
    _ = _ := by ring

/-- Algebraic closure of the same-order recursion, with B = K^k. -/
theorem absorb (B c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : B^2 ≤ c + (1/4)*B^2 + d*B) :
    B ≤ 4*(1+c+d) := by
  by_contra! hB
  have h1 : 0 < B := by linarith
  have h2 : 0 < B * (B - 4*(1+c+d)) := mul_pos h1 (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith) hc]

end Scales

section Curve

/-- Here u is 1 minus the modulus exponent. -/
noncomputable def gain (k u : ℝ) : ℝ := ((k+1)*u-1)/(k*(k-1))

theorem lengths (k w : ℝ) (hk : 2 ≤ k) :
    (k-(k+1)*w)/(k-1) + w/k = 1-w + gain k (1-w) := by
  have hp : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  unfold gain
  field_simp
  ring

theorem consecutive (k u : ℝ) (hk : 2 ≤ k) :
    gain k u - gain (k+1) u = ((k+3)*u-2)/(k*(k-1)*(k+1)) := by
  have hp : 0 < k := by linarith
  have hm : 0 < k-1 := by linarith
  unfold gain
  rw [add_sub_cancel_right]
  field_simp
  ring

/-- The gap above the simple rational lower bound factors as the
product of the two slacks in the choice of k. -/
theorem chord (k u : ℝ) (hk : 2 ≤ k) (hm : u ≤ 1/2)
    (hl : 2 ≤ (k+3)*u) (hr : (k+2)*u ≤ 2) :
    u^2/(4-6*u) ≤ gain k u := by
  have hp : 0 < k := by linarith
  have h1 : 0 < k-1 := by linarith
  have hd : 0 < 4-6*u := by linarith
  unfold gain
  apply (div_le_div_iff₀ hd (mul_pos hp h1)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  linarith

theorem coefficient (k u : ℝ) (hk : 2 ≤ k) (hu : 0 < u) (hm : u ≤ 1/2)
    (hl : 2 ≤ (k+3)*u) (hr : (k+2)*u ≤ 2) :
    2/(u+gain k u) ≤ 2/u - 2/(4-5*u) ∧ 2/u - 2/(4-5*u) < 2/u - 1/2 := by
  have hg := chord k u hk hm hl hr
  have hd : 0 < 4-6*u := by linarith
  have he : 0 < 4-5*u := by linarith
  have hu' : 0 < u + u^2/(4-6*u) := by positivity
  constructor
  · calc
      _ ≤ 2/(u+u^2/(4-6*u)) :=
        div_le_div_of_nonneg_left (by norm_num) hu' (by linarith)
      _ = _ := by
        rw [div_eq_iff hu'.ne', div_sub_div _ _ hu.ne' he.ne',
            add_div_eq_mul_add_div _ _ hd.ne', div_mul_div_comm,
            eq_div_iff (mul_ne_zero (mul_ne_zero hu.ne' he.ne') hd.ne')]
        ring
  · have hh : 1/2 < 2/(4-5*u) := (lt_div_iff₀ he).mpr (by linarith)
    linarith

theorem samples :
    2/(1/2 + gain 2 (1/2)) = 8/3 ∧
    2/(49/100 + gain 2 (49/100)) = 80/29 ∧
    2/(1/3 + gain 4 (1/3)) = 36/7 ∧
    2/(1/4 + gain 6 (1/4)) = 80/11 ∧
    2/(1/10 + gain 18 (1/10)) = 136/7 := by
  norm_num [gain]

end Curve

/-- The example h=n in Section 8, with Q=N^k and Z=1.
The factors N^(2*k) and N^k are represented by Q^2 and Q. -/
theorem equal_fraction (N Q : ℝ) (hn : 0 < N) (hq : 0 < Q) :
    Q * (Q + Q + (2*N) * Q^2 / (Q * 1)) = 2*(1+N)*Q^2 ∧
    Q * (Q + Q + (2*N) * Q^2 / (Q * (2*N))) = 3*Q^2 := by
  constructor <;> field_simp <;> ring

/-- Budget for the smoothing exponents in the bilinear estimate.
The first inequality leaves half the saving before summing the blocks.
The endpoint costs use the third inequality. -/
theorem smoothing (k σ : ℝ) (hk : 2 ≤ k) (hs : 0 < σ) :
    2*k*(σ/100 + 8*(σ/100)) < (k-1)*σ/2 ∧
    2*(σ/100) < σ ∧ σ/200 < σ/100 ∧ 2*k*(σ/100) < (k-1)*σ/2 := by
  have hh : 2*σ ≤ k*σ := mul_le_mul_of_nonneg_right hk hs.le
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end Axes
