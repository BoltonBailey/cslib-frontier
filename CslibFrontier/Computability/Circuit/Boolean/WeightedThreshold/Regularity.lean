/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.CriticalIndex
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Probability.BitString.Rademacher
import Mathlib.Algebra.BigOperators.Intervals -- shake: keep
import Mathlib.Analysis.Real.Sqrt -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity lemma for halfspaces (critical index)

Let `w₀, w₁, …` be weights sorted by absolute value, with tail masses `σ_i² = ∑_{i ≤ j < n} w_j²`
and `τ`-critical index `k* = critIdx τ w n` (both defined, with their basic estimates, in
`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.CriticalIndex`). Coordinates are
split as `Fin K ⊕ Fin (n - K)` (head ⊕ tail). Then for `ltfEval` one of two cases holds
(`ltf_regularity`, with explicit parameters `ltf_regularity_param`):

* `k* < K`, and every weight from `k*` on is small: `w_j² ≤ τ² σ_{k*}²`;
* outside an exceptional set of heads of density at most `2^(-⌊(K - M)/m⌋)`
  (`card_head_window_le`), the restriction to the tail is `1/(4t²)`-close to a constant
  (Chebyshev).

In the regular case Rademacher sums are anti-concentrated
(`Cslib.BitString.rademacher_antiConcentration_of_abs_le`). Sorting the weights is left to the
caller.

## Source correspondence

Neither source states the dichotomy as one numbered theorem; it is the case distinction of their
proofs.

* [DiakonikolasGopalanJaiswalServedioViola2010], Section 5 (arXiv:0902.3757v1, pp. 18-23): the
  critical index is Definition 5.1 (with `∞` in place of `n`), the small case is the proof of
  Theorem 5.3, and the large case is Lemma 5.5, Lemma 5.8 and display (⋆) in the proof of
  Theorem 5.4. For `τ = ε` and `t = 1/(8ε)` the window radius `2t σ_K` is the `σ_T/(4ε)` of (⋆) and
  `1/(4t²) = 16ε²` is the Chebyshev bound used there. The source takes `3`-lacunary weights and a
  fixed `K = L(ε)`; here the weights are `2`-lacunary and `K` is arbitrary.
* [Servedio2007], Section 4, Cases IIa and IIb: the same case distinction for `τ = ε/12`, with the
  decay of the tail masses as Lemma 4.5.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.steps`: a number of steps `N` with
  `(1 - τ²)^N ≤ q`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.regularity_dichotomy`,
  `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.ltf_regularity`,
  `Cslib.Circuits.Boolean.WeightedThreshold.Regularity.ltf_regularity_param`: the regularity
  lemma for halfspaces, with abstract and with explicit parameters.

## References

* [R. A. Servedio, *Every linear threshold function has a low-weight approximator*][Servedio2007]
* [I. Diakonikolas, P. Gopalan, R. Jaiswal, R. A. Servedio, E. Viola,
  *Bounded independence fools halfspaces*][DiakonikolasGopalanJaiswalServedioViola2010]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Regularity

open Finset

variable {τ : ℝ} {w : ℕ → ℝ} {n : ℕ}

/-! ## The tail is close to constant (Chebyshev) -/

section Tail
open Function Cslib.BitString
open scoped BigOperators

/-- A Rademacher sum `∑ ±cᵢ` is at least `s` away from `0` on at most a `(∑ cᵢ²)/s²` fraction of
the inputs. -/
private theorem dens_tail_dev_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) {s : ℝ}
    (hs : 0 < s) :
    (dens {y : ι → Bool | s ≤ |∑ i : ι, signVal (y i) * c i|} : ℝ) ≤
      (∑ i : ι, c i ^ 2) / s ^ 2 := by
  have h := Fintype.dens_le_abs_le_expect_sq_div_sq
    (fun y : ι → Bool => ∑ i : ι, signVal (y i) * c i) hs
  have e : (𝔼 y : ι → Bool, (∑ i : ι, signVal (y i) * c i) ^ 2) = ∑ i : ι, c i ^ 2 := by
    rw [← expect_sq_sum_mul_signVal c]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun i _ => mul_comm (signVal (y i)) (c i)]
  rwa [e] at h

/-- If the head value `h` is at least `r > 0` away from `θ`, the restriction `y ↦ [θ ≤ h + ∑ ±cⱼ]`
agrees with the constant `[θ ≤ h]` outside a `(∑ cⱼ²)/r²` fraction of the inputs. -/
private theorem dens_restrict_ne_const_le {β : Type*} [Fintype β] [DecidableEq β] (c : β → ℝ)
    {h θ r : ℝ} (hr : 0 < r) (hgood : r ≤ |h - θ|) :
    (dens {y : β → Bool | decide (θ ≤ h + ∑ j : β, signVal (y j) * c j) ≠ decide (θ ≤ h)} : ℝ) ≤
      (∑ j : β, c j ^ 2) / r ^ 2 := by
  refine le_trans ?_ (dens_tail_dev_le c hr)
  have hsub : (univ.filter fun y : β → Bool =>
      decide (θ ≤ h + ∑ j : β, signVal (y j) * c j) ≠ decide (θ ≤ h)) ⊆
      (univ.filter fun y : β → Bool => r ≤ |∑ j : β, signVal (y j) * c j|) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    by_contra hc
    push Not at hc
    apply hy
    rw [abs_lt] at hc
    rw [decide_eq_decide]
    rcases le_total 0 (h - θ) with h0 | h0
    · rw [abs_of_nonneg h0] at hgood
      constructor <;> intro _ <;> linarith [hc.1, hc.2]
    · rw [abs_of_nonpos h0] at hgood
      constructor <;> intro hh <;> exfalso <;> linarith [hc.1, hc.2]
  exact_mod_cast dens_le_dens hsub

end Tail

/-! ## The dichotomy -/

open Cslib.BitString in
private lemma signVal_eq_toNat (b : Bool) : signVal b = 1 - 2 * (b.toNat : ℝ) := by
  rw [signVal_eq_one_sub_two_mul_bitVal]
  cases b <;> simp [bitVal]

private lemma sum_tail_eq (w : ℕ → ℝ) (n K : ℕ) :
    ∑ j : Fin (n - K), w (K + j) ^ 2 = tail w n K := by
  rw [tail, sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => w (K + j) ^ 2)]

open Cslib.BitString in
/-- The head window in `±1` form. -/
private lemma head_window_iff (w : ℕ → ℝ) (K : ℕ) (θ r : ℝ) (x : Fin K → Bool) :
    |∑ i : Fin K, w i * signVal (x i) - θ| < r ↔
      |∑ i : Fin K, w i * (x i).toNat - (∑ i : Fin K, w i - θ) / 2| < r / 2 := by
  have h : ∑ i : Fin K, w i * signVal (x i) =
      ∑ i : Fin K, w i - 2 * ∑ i : Fin K, w i * (x i).toNat := by
    simp_rw [signVal_eq_toNat, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  have e : ∑ i : Fin K, w i - 2 * ∑ i : Fin K, w i * ((x i).toNat : ℝ) - θ =
      -2 * (∑ i : Fin K, w i * ((x i).toNat : ℝ) - (∑ i : Fin K, w i - θ) / 2) := by ring
  rw [e, abs_mul, abs_neg, abs_two]
  constructor <;> intro hh <;> linarith

open Cslib.BitString in
/-- **Regularity lemma, dichotomy form.** Let the weights be non-increasing in absolute value and
consider the halfspace `[θ ≤ ∑_{i<K} wᵢ xᵢ + ∑_{j<n-K} w_{K+j} yⱼ]` with signs `xᵢ, yⱼ = ±1`.
Either the critical index is `k* < K` and every weight from `k*` on is small
(`wⱼ² ≤ τ² σ_{k*}²`), or there is an exceptional set `B` of heads with `|B| ≤ 2^K / 2^|S|` outside
of which the restriction to the tail is constant up to a `σ_K² / r²` fraction. -/
theorem regularity_dichotomy (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|)
    {K m M : ℕ} (hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4)
    (t r θ : ℝ) (hr : 0 < r) (hr2 : (r / 2) ^ 2 ≤ t ^ 2 * tail w n K)
    (hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2) :
    (critIdx τ w n < K ∧
      ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n)) ∨
    (K ≤ critIdx τ w n ∧ ∃ B : Finset (Fin K → Bool),
      (#B : ℝ) ≤ (2 : ℝ) ^ K / (2 : ℝ) ^ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} ∧
      ∀ x ∉ B, (dens {y : Fin (n - K) → Bool |
        decide (θ ≤ ∑ i : Fin K, w i * signVal (x i) +
          ∑ j : Fin (n - K), signVal (y j) * w (K + j)) ≠
        decide (θ ≤ ∑ i : Fin K, w i * signVal (x i))} : ℝ) ≤ tail w n K / r ^ 2) := by
  rcases lt_or_ge (critIdx τ w n) K with hlt | hge
  · exact Or.inl ⟨hlt, regular_of_critIdx_lt hsorted⟩
  · right
    refine ⟨hge,
      univ.filter (fun x : Fin K → Bool => |∑ i : Fin K, w i * signVal (x i) - θ| < r), ?_, ?_⟩
    · have hc := card_head_window_le (w := w) (n := n) hge hm t (r / 2)
        ((∑ i : Fin K, w i - θ) / 2) hr2 hM
      have hEq : univ.filter (fun x : Fin K → Bool => |∑ i : Fin K, w i * signVal (x i) - θ| < r) =
          univ.filter (fun x : Fin K → Bool =>
            |∑ i : Fin K, w i * (x i).toNat - (∑ i : Fin K, w i - θ) / 2| < r / 2) := by
        ext x; simp only [mem_filter, mem_univ, true_and]; exact head_window_iff w K θ r x
      rw [hEq]; exact hc
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, not_lt] at hx
      have h := dens_restrict_ne_const_le (fun j : Fin (n - K) => w (K + j)) hr hx
      rw [sum_tail_eq] at h
      exact h

/-! ## The regularity lemma for `WeightedThreshold.ltfEval` -/

private lemma tail_neg (w : ℕ → ℝ) (n k : ℕ) : tail (fun i => -w i) n k = tail w n k := by
  simp [tail]

private lemma critIdx_neg : critIdx τ (fun i => -w i) n = critIdx τ w n := by
  have h : ∀ i, (n ≤ i ∨ (fun i => -w i) i ^ 2 ≤ τ ^ 2 * tail (fun i => -w i) n i) ↔
      (n ≤ i ∨ w i ^ 2 ≤ τ ^ 2 * tail w n i) := by
    intro i; simp [tail_neg]
  unfold critIdx
  exact le_antisymm (Nat.find_mono fun i hi => (h i).2 hi) (Nat.find_mono fun i hi => (h i).1 hi)

open Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold in
/-- `ltfEval` on the head/tail split, in `±1` form. -/
private lemma ltfEval_split (w : ℕ → ℝ) (K L : ℕ) (θ : ℝ) (x : Fin K → Bool) (y : Fin L → Bool) :
    ltfEval (Sum.elim (fun i : Fin K => w i) (fun j : Fin L => w (K + j))) θ (Sum.elim x y) =
      decide (2 * θ - (∑ i : Fin K, w i + ∑ j : Fin L, w (K + j)) ≤
        ∑ i : Fin K, (-w i) * signVal (x i) + ∑ j : Fin L, signVal (y j) * (-w (K + j))) := by
  unfold ltfEval
  apply decide_eq_decide.mpr
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have e1 : ∑ i : Fin K, (-w i) * signVal (x i) =
      2 * ∑ i : Fin K, w i * ((x i).toNat : ℝ) - ∑ i : Fin K, w i := by
    simp_rw [signVal_eq_toNat, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ j : Fin L, signVal (y j) * (-w (K + j)) =
      2 * ∑ j : Fin L, w (K + j) * ((y j).toNat : ℝ) - ∑ j : Fin L, w (K + j) := by
    simp_rw [signVal_eq_toNat, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  constructor <;> intro hh <;> linarith

open Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold in
/-- **Regularity lemma for `ltfEval`.** Let the weights be non-increasing in absolute value, with
coordinates split into head `Fin K` and tail `Fin (n - K)`. Either the weights from the critical
index on are `τ`-regular, or outside an exceptional set `B` of heads (`|B| ≤ 2^K / 2^|S|`) the
restriction of `ltfEval` to the tail is constant up to a `σ_K² / r²` fraction. -/
theorem ltf_regularity (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|)
    {K m M : ℕ} (hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4)
    (t r θ : ℝ) (hr : 0 < r) (hr2 : (r / 2) ^ 2 ≤ t ^ 2 * tail w n K)
    (hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2) :
    (critIdx τ w n < K ∧
      ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n)) ∨
    (K ≤ critIdx τ w n ∧ ∃ (B : Finset (Fin K → Bool)) (c : (Fin K → Bool) → Bool),
      (#B : ℝ) ≤ (2 : ℝ) ^ K / (2 : ℝ) ^ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} ∧
      ∀ x ∉ B, (dens (univ.filter fun y : Fin (n - K) → Bool =>
        ltfEval (Sum.elim (fun i : Fin K => w i) (fun j : Fin (n - K) => w (K + j))) θ
          (Sum.elim x y) ≠ c x) : ℝ) ≤ tail w n K / r ^ 2) := by
  have hsorted' : ∀ i j, i ≤ j → j < n → |(fun i => -w i) j| ≤ |(fun i => -w i) i| := by
    intro i j hij hj; simp only [abs_neg]; exact hsorted i j hij hj
  rcases regularity_dichotomy (w := fun i => -w i) hsorted' hm t r
      (2 * θ - (∑ i : Fin K, w i + ∑ j : Fin (n - K), w (K + j))) hr
      (by rw [tail_neg]; exact hr2) hM with ha | ⟨hge, B, hB, hx⟩
  · left
    rw [critIdx_neg] at ha
    refine ⟨ha.1, fun j hj hjn => ?_⟩
    have := ha.2 j hj hjn
    simpa [tail_neg] using this
  · right
    rw [critIdx_neg] at hge
    refine ⟨hge, B, fun x => decide (2 * θ - (∑ i : Fin K, w i + ∑ j : Fin (n - K), w (K + j)) ≤
      ∑ i : Fin K, (-w i) * signVal (x i)), hB, fun x hxB => ?_⟩
    have h := hx x hxB
    rw [tail_neg] at h
    refine le_of_eq_of_le ?_ h
    congr 3
    ext y
    rw [ltfEval_split]

/-- The lacunary index set of `card_head_window_le` has at least `⌊(K - M)/m⌋` elements. -/
private theorem card_lacunary_ge {K m M : ℕ} (hm : 0 < m) :
    (K - M) / m ≤ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} := by
  have hb : ∀ l < (K - M) / m, l * m + m ≤ K - M := fun l hl =>
    (Nat.succ_mul l m).symm.trans_le
      ((Nat.mul_le_mul_right m hl).trans (Nat.div_mul_le_self (K - M) m))
  simpa using card_le_card_of_injOn (s := univ)
    (t := {i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K})
    (fun l : Fin ((K - M) / m) => (⟨l * m, by have := hb l l.isLt; omega⟩ : Fin K))
    (fun l _ => by have := hb l l.isLt; simp; omega)
    (fun a _ b _ hab => Fin.ext (Nat.eq_of_mul_eq_mul_right hm (congrArg Fin.val hab)))

/-! ## Explicit parameters -/

/-- A number of steps `N` with `(1 - τ²)^N ≤ q` (see `one_sub_pow_steps_le`). -/
@[expose] noncomputable def steps (τ q : ℝ) : ℕ := ⌈Real.log (1 / q) / τ ^ 2⌉₊

lemma one_sub_pow_steps_le (hτ0 : 0 < τ ^ 2) (hτ : τ ^ 2 ≤ 1) {q : ℝ} (hq : 0 < q) :
    (1 - τ ^ 2) ^ steps τ q ≤ q := by
  have hN : Real.log (1 / q) / τ ^ 2 ≤ (steps τ q : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hτ0] at hN
  simpa using (Real.one_sub_pow_le_exp hτ hN).trans
    (Real.exp_neg_le_div_of_log one_pos hq le_rfl)

open Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold in
/-- **Regularity lemma with explicit parameters.** Let `0 < τ² ≤ 1`, `t > 0`,
`m = steps τ (τ²/4)`, `M = steps τ (τ²/(4t²))` and window radius `r = 2t σ_K`. Either the weights
from `k* < K` on are `τ`-regular, or outside an exceptional set of heads of density at most
`2^(-⌊(K - M)/m⌋)` the restriction to the tail is constant up to a `1/(4t²)` fraction. -/
theorem ltf_regularity_param (hτ0 : 0 < τ ^ 2) (hτ : τ ^ 2 ≤ 1)
    (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|) {K : ℕ}
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    (critIdx τ w n < K ∧
      ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n)) ∨
    (K ≤ critIdx τ w n ∧ ∃ (B : Finset (Fin K → Bool)) (c : (Fin K → Bool) → Bool),
      (#B : ℝ) ≤ (2 : ℝ) ^ K /
        (2 : ℝ) ^ ((K - steps τ (τ ^ 2 / (4 * t ^ 2))) / steps τ (τ ^ 2 / 4)) ∧
      ∀ x ∉ B, (dens (univ.filter fun y : Fin (n - K) → Bool =>
        ltfEval (Sum.elim (fun i : Fin K => w i) (fun j : Fin (n - K) => w (K + j))) θ
          (Sum.elim x y) ≠ c x) : ℝ) ≤ 1 / (4 * t ^ 2)) := by
  set m := steps τ (τ ^ 2 / 4)
  set M := steps τ (τ ^ 2 / (4 * t ^ 2))
  have ht2 : 0 < t ^ 2 := by positivity
  have hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4 := one_sub_pow_steps_le hτ0 hτ (by positivity)
  have hM' : (1 - τ ^ 2) ^ M ≤ τ ^ 2 / (4 * t ^ 2) := one_sub_pow_steps_le hτ0 hτ (by positivity)
  have hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 4 * t ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hm
    linarith
  rcases (tail_nonneg w n K).eq_or_lt with h0 | htail
  · -- Zero tail mass: the tail weights vanish, so `ltfEval` does not depend on the tail.
    rcases lt_or_ge (critIdx τ w n) K with hlt | hge
    · exact Or.inl ⟨hlt, regular_of_critIdx_lt hsorted⟩
    right
    have hz : ∀ j : Fin (n - K), w (K + j) = 0 := fun j => by
      have h := sum_tail_eq w n K
      rw [← h0] at h
      simpa using (sum_eq_zero_iff_of_nonneg fun (j : Fin (n - K)) _ => sq_nonneg (w (K + j))).1 h j
        (mem_univ _)
    refine ⟨hge, ∅, fun x => ltfEval (Sum.elim (fun i : Fin K => w i)
      (fun j : Fin (n - K) => w (K + j))) θ (Sum.elim x fun _ => false), ?_, fun x _ => ?_⟩
    · rw [card_empty, Nat.cast_zero]
      positivity
    refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ 1 / (4 * t ^ 2))
    norm_cast
    rw [dens_eq_zero, filter_eq_empty_iff]
    intro y _
    simp only [not_not]
    unfold ltfEval
    simp [Fintype.sum_sum_type, hz]
  set r := 2 * t * Real.sqrt (tail w n K)
  have hs : Real.sqrt (tail w n K) ^ 2 = tail w n K := Real.sq_sqrt htail.le
  have hr : 0 < r := by positivity
  have hr2 : (r / 2) ^ 2 ≤ t ^ 2 * tail w n K := by
    rw [show r / 2 = t * Real.sqrt (tail w n K) by ring, mul_pow, hs]
  rcases ltf_regularity hsorted hm t r θ hr hr2 hM with ha | ⟨hge, B, c, hB, hx⟩
  · exact Or.inl ha
  · right
    refine ⟨hge, B, c, le_trans hB ?_, fun x hxB => le_trans (hx x hxB) (le_of_eq ?_)⟩
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast pow_le_pow_right₀ (by norm_num) (card_lacunary_ge hm0)
    · rw [show r ^ 2 = 4 * t ^ 2 * tail w n K by
        rw [show r = 2 * t * Real.sqrt (tail w n K) from rfl, mul_pow, mul_pow, hs]; ring]
      field_simp

end Cslib.Circuits.Boolean.WeightedThreshold.Regularity

end
