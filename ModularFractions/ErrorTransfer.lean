module

public import ModularFractions.RosserMatrix
public import ModularFractions.ProgressionMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From separated weights to a uniform majorant over all Bilinear.reduced classes and endpoints -/

namespace Axes
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open IwaniecLinearSieve
namespace Rosser

variable {d m n i j p q k a b : ℕ} {u v s t : List ℕ} {w w' : List Bool}
    {X Y M N T A B R y z x L : ℝ} {low : Bool}

open Separation Axes.Tree
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

open Bilinear
variable {Q C D U σ c ε : ℝ} {r l : ℕ} {α β : ℕ → ℂ}
    {f : ℕ → ℕ → ℂ}

def pairing (M N : ℝ) (q r : ℕ) (x : ℝ) (f : ℕ → ℕ → ℂ) :=
  ∑ m ∈ base M, ∑ n ∈ base N, f m n * (remainder q (m*n) r x:ℂ)

theorem one_term (hr : r ∈ Bilinear.reduced q) (hx : 0 ≤ x) (hx' : x ≤ X) (hn : 0 ≤ N)
    (ha : ∀ i, ‖α i‖ ≤ 1) (hb : ∀ i, ‖β i‖ ≤ 1) (a : ℂ) (M : ℝ) :
    ‖pairing M N q r x (fun m n ↦ a * α m * β n)‖ ≤ ‖a‖ * classMax X M N β q := by
  have hq : 0 < q := lt_of_le_of_lt (by omega : 0 ≤ r) (Bilinear.mem_reduced.mp hr).1.2
  refine le_trans (norm_sum_le ..) (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_classMax hr X M N β) (norm_nonneg a)))
  rw [mul_sum]
  refine sum_le_sum fun m _ ↦ ?_
  have h := le_spread hq hx hx' hb hn (fun _ h ↦ h) (Segment.all N) m r
  simp only [mul_assoc,← mul_sum,norm_mul]
  have h₁ := mul_le_mul_of_nonneg_right (ha m) (norm_nonneg (remSum q m r x (base N) β))
  rw [one_mul] at h₁
  exact mul_le_mul_of_nonneg_left (h₁.trans h) (norm_nonneg a)

theorem pairing_sum {ι : Type} (S : Finset ι) (g : ι → ℕ → ℕ → ℂ)
    (he : ∀ m ∈ base M, ∀ n ∈ base N, f m n = ∑ i ∈ S, g i m n)
    (q r : ℕ) (x : ℝ) :
    pairing M N q r x f = ∑ i ∈ S, pairing M N q r x (g i) := by
  unfold pairing
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun n hn ↦ by rw [he m hm n hn,sum_mul]

theorem envelope (hf : Rep (base M) (base N) C f) (hn : 0 ≤ N)
    (hd : 0 ≤ D) (hw : ∀ β, (∀ i, ‖β i‖ ≤ 1) → bilinear X M N Q β ≤ D) :
    ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧ (∑ q ∈ dyad Q, E q) ≤ C * D ∧
      ∀ {q r x}, r ∈ Bilinear.reduced q → 0 ≤ x → x ≤ X → ‖pairing M N q r x f‖ ≤ E q := by
  obtain ⟨ι,S,a,A,B,ha,hA,hB,he⟩ := hf
  refine ⟨fun q ↦ ∑ i ∈ S, ‖a i‖ * classMax X M N (B i) q,
    fun q ↦ sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (classMax_nn ..),?_,?_⟩
  · rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hd)
    rw [sum_mul]
    exact sum_le_sum fun i hi ↦ by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hw _ (hB i hi)) (norm_nonneg _)
  intro q r x hr hx hx'
  rw [pairing_sum S (fun i m n ↦ a i * A i m * B i n) he]
  exact (norm_sum_le ..).trans (sum_le_sum fun i hi ↦
    one_term hr hx hx' hn (hA i hi) (hB i hi) (a i) M)

def error (low : Bool) (y z : ℝ) (q r : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ rosserSet low y z, (μ d:ℝ) * remainder q d r x

def Bounds (low : Bool) (y z X Q C : ℝ) :=
  ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧ (∑ q ∈ dyad Q, E q) ≤ C ∧
    ∀ {q r x}, r ∈ Bilinear.reduced q → 0 ≤ x → x ≤ X → |error low y z q r x| ≤ E q

theorem Room.transfer (h : Room low y z T M N l) (hW : Bilinear.Window X M N Q U k)
    (hd : 0 ≤ D) (hw : ∀ β, (∀ i, ‖β i‖ ≤ 1) → bilinear X M N Q β ≤ D) :
    Bounds low y z X Q (price l X * D) := by
  obtain ⟨E,hE,hs,he⟩ := envelope (h.matrix hW.scale (hW.mq.trans hW.qx) hW.nx)
    hW.npos.le hd hw
  refine ⟨E,hE,hs,?_⟩
  intro q r x hr hx hx'
  have hu : (error low y z q r x:ℂ) =
      pairing M N q r x (entries low y z T M l) := by
    unfold error pairing
    push_cast
    exact h.entry (fun i ↦ (remainder q i r x:ℂ))
  rw [← Real.norm_eq_abs,← Complex.norm_real,hu]
  exact he hr hx hx'

end Rosser

end
end
end Axes
