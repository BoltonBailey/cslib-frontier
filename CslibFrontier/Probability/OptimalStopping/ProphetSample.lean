/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.OptimalStopping.Prophet
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# The single-sample prophet inequality

When the laws `μ₀, …, μₙ₋₁` of `n` independent nonnegative values are unknown to the gambler,
a single offline sample `sᵢ ~ μᵢ` from each law suffices to recover the optimal `1/2` prophet
guarantee: set the threshold to the maximum of the `n` samples and accept the first online value
that beats it ([RubinsteinWangWeinberg2020], Definition 1 and Theorem 1, §1–§3, pp. 1–4; the
order-oblivious case dates to Azar, Kleinberg and Weinberg, 2014).

When the laws have atoms, ties between online values and the sample maximum must be broken
randomly: if `X₀ = 1` deterministically (`PMF.pure 1`), then `S₀ = 1` as well, so accepting only
values strictly above `maxⱼ Sⱼ` collects `0` (`expectedReward_strictSampleRule_pure_eq_zero`),
whereas accepting all values at least `maxⱼ Sⱼ` fails on `tightLaws k` in the same way as a naive
greedy rule. Following [RubinsteinWangWeinberg2020], §2 ("Continuous vs. Discrete Distributions",
p. 2), the gambler draws a uniform permutation `π : Equiv.Perm (Fin (2 * n))` of the `2n` sample
and online slots and compares pairs `(value, rank)` lexicographically:

* Sample `j` receives rank `π (2j)`, online step `i` receives rank `π (2i + 1)`.
* `singleSampleRule s π : List ℝ≥0 → Bool` is an online stopping rule in the sense of
  `Cslib.Probability.OptimalStopping.payoff`: at step `i` (`past.length = i`) it stops iff
  `(x, π (2i + 1))` exceeds `(s j, π (2j))` lexicographically for all `j`. Strictly larger values
  always beat the sample maximum and strictly smaller ones never do; `π` only breaks exact ties.

The proof uses the deferred-decisions coupling of [RubinsteinWangWeinberg2020], §3 (Observation 3,
Propositions 4 and 5, and Proof of Theorem 1, pp. 3–4), turned into an explicit 2-to-1 injection on
the `2ⁿ` fair-coin assignments `c : Fin n → Bool` so that all expectations remain in `ℝ≥0∞` with no
integrability hypothesis (`E[max]` may be `⊤`). Because `μ : Fin n → PMF ℝ≥0` is arbitrary, the
same `1/2` bound holds under any arrival permutation `σ : Equiv.Perm (Fin n)`
(`expectedMax_le_two_mul_singleSampleExpectedReward_perm`).

## Main definitions

* `Cslib.Probability.OptimalStopping.Prophet.singleSampleRule`: the online stopping rule induced by
  a sample vector `s` and tie-breaking permutation `π`.
* `Cslib.Probability.OptimalStopping.Prophet.singleSampleExpectedReward`: expected reward of the
  single-sample algorithm over `s ~ piFin μ`, `π ~ uniformOfFintype (Equiv.Perm (Fin (2 * n)))`,
  and online arrivals `x ~ jointLaw (List.ofFn μ)`.
* `Cslib.Probability.OptimalStopping.Prophet.strictSampleRule`,
  `Cslib.Probability.OptimalStopping.Prophet.strictSampleExpectedReward`: the deterministic rule
  accepting the first online value strictly above `maxⱼ sⱼ`.

## Main results

* `Cslib.Probability.OptimalStopping.Prophet.expectedMax_le_two_mul_singleSampleExpectedReward`:
  **the single-sample prophet inequality** (`E[max] ≤ 2 · E[ALG]`).
* `expectedMax_le_two_mul_singleSampleExpectedReward_perm`:
  invariance under arbitrary arrival permutations.
* `Cslib.Probability.OptimalStopping.Prophet.expectedReward_strictSampleRule_pure_eq_zero`:
  without randomized tie-breaking, strict comparison against the sample maximum collects `0` on
  point-mass distributions.

## References

* [A. Rubinstein, J. Z. Wang, S. M. Weinberg, *Optimal single-choice prophet inequalities from
  samples*][RubinsteinWangWeinberg2020], Definition 1, Observation 3, Propositions 4–5, Theorem 1
-/

public section

namespace Cslib.Probability.OptimalStopping.Prophet

open Cslib.Probability.PMF
open scoped ENNReal NNReal

/-- Slot `2 * i` in `Fin (2 * n)`, assigned to offline sample `i`. -/
def sampleSlot {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- Slot `2 * i + 1` in `Fin (2 * n)`, assigned to online observation `i`. -/
def onlineSlot {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- A value in `ℝ≥0` paired lexicographically with its tie-breaking rank in `Fin (2 * n)`. -/
abbrev TaggedValue (n : ℕ) : Type := ℝ≥0 ×ₗ Fin (2 * n)

/-- Tag sample `j` with its rank under `π`. -/
@[expose] def sampleTag {n : ℕ} (s : Fin n → ℝ≥0) (π : Equiv.Perm (Fin (2 * n))) (j : Fin n) :
    TaggedValue n :=
  toLex (s j, π (sampleSlot j))

/-- Tag an online value `x` at step `i` with its rank under `π`. -/
@[expose] def onlineTag {n : ℕ} (x : ℝ≥0) (π : Equiv.Perm (Fin (2 * n))) (i : Fin n) :
    TaggedValue n :=
  toLex (x, π (onlineSlot i))

/-- **The single-sample stopping rule** ([RubinsteinWangWeinberg2020], §2, p. 2): given offline
samples `s : Fin n → ℝ≥0` and a tie-breaking permutation `π : Equiv.Perm (Fin (2 * n))`, stop at
step `i` (`past.length = i`) iff `(x, π (2i + 1))` exceeds every tagged sample `(s j, π (2j))` in
lexicographic order. -/
noncomputable def singleSampleRule {n : ℕ} (s : Fin n → ℝ≥0)
    (π : Equiv.Perm (Fin (2 * n))) : List ℝ≥0 → Bool
  | [] => false
  | x :: past =>
      if hk : past.length < n then
        decide (∀ j : Fin n, sampleTag s π j < onlineTag x π ⟨past.length, hk⟩)
      else
        false

/-- Expected reward of the single-sample stopping algorithm on `n` independent distributions `μ`:
draw one sample vector `s ~ piFin μ`, an independent uniform permutation `π`, and run
`singleSampleRule s π` online on `jointLaw (List.ofFn μ)`. -/
noncomputable def singleSampleExpectedReward {n : ℕ} (μ : Fin n → PMF ℝ≥0) : ℝ≥0∞ :=
  ∑' s, piFin μ s *
    ∑' π, uniformOfFintype (Equiv.Perm (Fin (2 * n))) π *
      expectedReward (singleSampleRule s π) (List.ofFn μ)

/-- Unfolding equation for `singleSampleExpectedReward`. -/
theorem singleSampleExpectedReward_eq {n : ℕ} (μ : Fin n → PMF ℝ≥0) :
    singleSampleExpectedReward μ =
      ∑' s, piFin μ s *
        ∑' π, uniformOfFintype (Equiv.Perm (Fin (2 * n))) π *
          expectedReward (singleSampleRule s π) (List.ofFn μ) := by
  unfold singleSampleExpectedReward
  rfl

/-- Deterministic strict-maximum rule: accept the first online value strictly exceeding every
offline sample `s j` (and positive when `n = 0`). -/
noncomputable def strictSampleRule {n : ℕ} (s : Fin n → ℝ≥0) : List ℝ≥0 → Bool :=
  acceptRule fun x => decide ((∀ j : Fin n, s j < x) ∧ (n = 0 → 0 < x))

/-- Expected reward of the deterministic strict-maximum rule over `s ~ piFin μ`. -/
noncomputable def strictSampleExpectedReward {n : ℕ} (μ : Fin n → PMF ℝ≥0) : ℝ≥0∞ :=
  ∑' s, piFin μ s * expectedReward (strictSampleRule s) (List.ofFn μ)

/-! ### Relationship between `piFin` and `jointLaw` -/

/-- Pushing `piFin μ` along `List.ofFn` gives `jointLaw (List.ofFn μ)`. -/
theorem piFin_map_ofFn {α : Type*} :
    ∀ {n : ℕ} (μ : Fin n → PMF α), (piFin μ).map List.ofFn = jointLaw (List.ofFn μ)
  | 0, _ => by simp [piFin]
  | n + 1, μ => by
      rw [piFin, List.ofFn_succ, jointLaw_cons, PMF.map_bind]
      congr 1 with a : 1
      rw [← piFin_map_ofFn (fun j => μ j.succ), map_map_eq_map _ fun v => List.ofFn_cons a v]
      exact (map_map_eq_map _ fun _ => rfl).symm

/-- Expectations under `jointLaw (List.ofFn μ)` rewrite as expectations under `piFin μ`. -/
theorem tsum_jointLaw_ofFn_mul {α : Type*} {n : ℕ} (μ : Fin n → PMF α) (f : List α → ℝ≥0∞) :
    ∑' xs, jointLaw (List.ofFn μ) xs * f xs = ∑' x, piFin μ x * f (List.ofFn x) := by
  rw [← piFin_map_ofFn μ, tsum_map_mul]

private theorem listMax_ofFn_eq_sup' {n : ℕ} [NeZero n] (x : Fin n → ℝ≥0) :
    listMax (List.ofFn x) = Finset.univ.sup' Finset.univ_nonempty x := by
  apply le_antisymm
  · rw [listMax_le_iff]
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact Finset.le_sup' x (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ => ?_
    exact (listMax_le_iff _ _).mp le_rfl (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-! ### Online execution on a tuple -/

/-- The reward collected by scanning `i = 0, …, n - 1` and taking the first `x i` whose tag beats
every sample tag. -/
@[expose] noncomputable def firstBeatReward {n : ℕ} (x s : Fin n → ℝ≥0)
    (π : Equiv.Perm (Fin (2 * n))) : ℝ≥0∞ :=
  let W := Finset.univ.filter fun i : Fin n => ∀ j : Fin n, sampleTag s π j < onlineTag (x i) π i
  if hW : W.Nonempty then (x (W.min' hW) : ℝ≥0∞) else 0

/-- On `List.ofFn x`, `singleSampleRule s π` collects `firstBeatReward x s π`. -/
theorem payoff_singleSampleRule_ofFn {n : ℕ} (x s : Fin n → ℝ≥0)
    (π : Equiv.Perm (Fin (2 * n))) :
    payoff (singleSampleRule s π) reward [] (List.ofFn x) = firstBeatReward x s π := by
  let W := Finset.univ.filter fun i : Fin n => ∀ j : Fin n, sampleTag s π j < onlineTag (x i) π i
  have htake (m : ℕ) (hm : m < n) :
      ((List.ofFn x).take (m + 1)).reverse = x ⟨m, hm⟩ :: ((List.ofFn x).take m).reverse := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm]), Option.toList_some,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.getElem_ofFn]
  have hrule (m : ℕ) (hm : m < n) :
      singleSampleRule s π (((List.ofFn x).take (m + 1)).reverse ++ []) =
        decide (⟨m, hm⟩ ∈ W) := by
    rw [List.append_nil, htake m hm, singleSampleRule]
    have hlen : ((List.ofFn x).take m).reverse.length = m := by simp [hm.le]
    simp [W, hlen, hm]
  rw [payoff_eq_stopIndex, firstBeatReward]
  change _ = if hW : W.Nonempty then (x (W.min' hW) : ℝ≥0∞) else 0
  by_cases hW : W.Nonempty
  · have hstop : stopIndex (singleSampleRule s π) [] (List.ofFn x) = some (W.min' hW).val := by
      rw [stopIndex_eq_some_iff _ _ _ _ (by simp)]
      refine ⟨fun j hj => ?_, ?_⟩
      · have hjn : j < n := hj.trans (W.min' hW).isLt
        rw [hrule j hjn, decide_eq_false_iff_not]
        exact fun hmem => not_le.mpr hj (Fin.le_def.mp (Finset.min'_le W ⟨j, hjn⟩ hmem))
      · rw [hrule _ (W.min' hW).isLt, decide_eq_true_eq]
        exact Finset.min'_mem W hW
    simp [hW, hstop, htake _ (W.min' hW).isLt, reward]
  · have hnone : stopIndex (singleSampleRule s π) [] (List.ofFn x) = none := by
      cases hs : stopIndex (singleSampleRule s π) [] (List.ofFn x) with
      | none => rfl
      | some m =>
          have hmn : m < n := by simpa using stopIndex_lt _ [] (List.ofFn x) hs
          have hacc := ((stopIndex_eq_some_iff _ m [] (List.ofFn x) (by simp [hmn])).mp hs).2
          rw [hrule m hmn, decide_eq_true_eq] at hacc
          exact (hW ⟨⟨m, hmn⟩, hacc⟩).elim
    simp [hW, hnone]

/-! ### Combinatorial 2-to-1 coin pairing (Observation 3, Propositions 4–5, Theorem 1) -/

section CoinPairing

variable {n : ℕ}

private def tagVal (t : TaggedValue n) : ℝ≥0∞ := ((ofLex t).1 : ℝ≥0∞)

private theorem tagVal_mono {t₁ t₂ : TaggedValue n} (h : t₁ ≤ t₂) : tagVal t₁ ≤ tagVal t₂ :=
  ENNReal.coe_le_coe.mpr (Prod.Lex.monotone_fst t₁ t₂ h)

/-- Given strictly ordered candidate pairs `Z i < Y i` at each coordinate and coin flips `c`,
the online tagged values `X_c` and sample tagged values `S_c`. -/
private def onlineChoice (Y Z : Fin n → TaggedValue n) (c : Fin n → Bool) (i : Fin n) :
    TaggedValue n :=
  if c i then Y i else Z i

private def sampleChoice (Y Z : Fin n → TaggedValue n) (c : Fin n → Bool) (i : Fin n) :
    TaggedValue n :=
  onlineChoice Y Z (fun j => !c j) i

private theorem onlineChoice_le_Y {Y Z : Fin n → TaggedValue n} (hZY : ∀ i, Z i < Y i)
    (c : Fin n → Bool) (i : Fin n) : onlineChoice Y Z c i ≤ Y i := by
  unfold onlineChoice
  split_ifs
  exacts [le_rfl, (hZY i).le]

private theorem Z_le_onlineChoice {Y Z : Fin n → TaggedValue n} (hZY : ∀ i, Z i < Y i)
    (c : Fin n → Bool) (i : Fin n) : Z i ≤ onlineChoice Y Z c i := by
  unfold onlineChoice
  split_ifs
  exacts [(hZY i).le, le_rfl]

/-- Enumerate a subset `K : Finset (Fin n)` in strictly decreasing order of an injective map `Y`. -/
private theorem exists_decreasing_enum {α : Type*} [LinearOrder α]
    {Y : Fin n → α} (hY : Function.Injective Y) (K : Finset (Fin n)) :
    ∃ e : Fin K.card ≃ {i // i ∈ K}, StrictAnti fun r => Y (e r) := by
  let f : Fin n ↪ α := ⟨Y, hY⟩
  let o := (K.map f).orderIsoOfFin (Finset.card_map f)
  let e : Fin K.card ≃ {i // i ∈ K} := Fin.revPerm.trans (o.toEquiv.trans (K.equivMap f).symm)
  refine ⟨e, fun r s hrs => ?_⟩
  have hval (t : Fin K.card) : Y (e t) = o t.rev :=
    congrArg Subtype.val ((K.equivMap f).apply_symm_apply (o t.rev))
  simp only [hval]
  exact o.strictMono (Fin.rev_lt_rev.mpr hrs)

/-- Shift coins one step down an enumeration `e` of `K`, negating each shifted bit and setting
`e 0` to `true`, while leaving coins outside `K` unchanged. -/
private def shiftCoins {k : ℕ} (K : Finset (Fin n)) (e : Fin k ≃ {i // i ∈ K})
    (c : Fin n → Bool) (i : Fin n) : Bool :=
  if hi : i ∈ K then
    match e.symm ⟨i, hi⟩ with
    | ⟨0, _⟩ => true
    | ⟨r + 1, hr⟩ => !(c (e ⟨r, Nat.lt_of_succ_lt hr⟩))
  else c i

private theorem shiftCoins_of_not_mem {k : ℕ} {K : Finset (Fin n)} (e : Fin k ≃ {i // i ∈ K})
    (c : Fin n → Bool) {i : Fin n} (hi : i ∉ K) : shiftCoins K e c i = c i := by
  simp [shiftCoins, hi]

private theorem shiftCoins_zero {k : ℕ} (hk : 0 < k) (K : Finset (Fin n))
    (e : Fin k ≃ {i // i ∈ K}) (c : Fin n → Bool) : shiftCoins K e c (e ⟨0, hk⟩) = true := by
  simp only [shiftCoins, (e ⟨0, hk⟩).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]

private theorem shiftCoins_succ {k : ℕ} (K : Finset (Fin n)) (e : Fin k ≃ {i // i ∈ K})
    (c : Fin n → Bool) {r : ℕ} (hr : r + 1 < k) :
    shiftCoins K e c (e ⟨r + 1, hr⟩) = !(c (e ⟨r, Nat.lt_of_succ_lt hr⟩)) := by
  simp only [shiftCoins, (e ⟨r + 1, hr⟩).property, ↓reduceDIte, Subtype.coe_eta,
    Equiv.symm_apply_apply]

/-- Pairing `shiftCoins K e c` with the dropped bottom bit `c (e (k - 1))` is injective, giving
an explicit 2-to-1 map on `Fin n → Bool`. -/
private theorem shiftCoins_pair_injective {k : ℕ} (hk : 0 < k) (K : Finset (Fin n))
    (e : Fin k ≃ {i // i ∈ K}) :
    Function.Injective fun c => (shiftCoins K e c, c (e ⟨k - 1, Nat.sub_lt hk one_pos⟩)) := by
  intro c₁ c₂ heq
  funext i
  by_cases hi : i ∈ K
  · obtain ⟨r, rfl⟩ : ∃ r : Fin k, (e r : Fin n) = i :=
      ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
    by_cases hr : r.val + 1 < k
    · simpa only [shiftCoins_succ, Bool.not_inj_iff] using
        congrFun (congrArg Prod.fst heq) (e ⟨r.val + 1, hr⟩)
    · obtain rfl : r = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := Fin.ext <| by
        dsimp
        have := r.isLt
        omega
      exact congrArg Prod.snd heq
  · simpa only [shiftCoins_of_not_mem e _ hi] using congrFun (congrArg Prod.fst heq) i

variable [NeZero n]

private noncomputable def prophetCoinVal (Y Z : Fin n → TaggedValue n) (c : Fin n → Bool) :
    ℝ≥0∞ :=
  tagVal (Finset.univ.sup' Finset.univ_nonempty (onlineChoice Y Z c))

private noncomputable def coinWinSet (Y Z : Fin n → TaggedValue n) (c : Fin n → Bool) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    Finset.univ.sup' Finset.univ_nonempty (sampleChoice Y Z c) < onlineChoice Y Z c i

private noncomputable def gamblerCoinVal (Y Z : Fin n → TaggedValue n) (c : Fin n → Bool) :
    ℝ≥0∞ :=
  let W := coinWinSet Y Z c
  if hW : W.Nonempty then tagVal (onlineChoice Y Z c (W.min' hW)) else 0

private noncomputable def candSet (Y Z : Fin n → TaggedValue n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => Finset.univ.sup' Finset.univ_nonempty Z < Y i

/-- Pointwise dominance along `shiftCoins`: every prophet configuration `c` is bounded by the
gambler's reward at `shiftCoins (candSet Y Z) e c`. -/
private theorem prophetCoinVal_le_gamblerCoinVal {Y Z : Fin n → TaggedValue n}
    (hZY : ∀ i, Z i < Y i) {k : ℕ} (hk : 0 < k) (e : Fin k ≃ {i // i ∈ candSet Y Z})
    (hanti : StrictAnti fun r => Y (e r)) (c : Fin n → Bool) :
    prophetCoinVal Y Z c ≤ gamblerCoinVal Y Z (shiftCoins (candSet Y Z) e c) := by
  set zmax := Finset.univ.sup' Finset.univ_nonempty Z
  have hKgt (r : Fin k) : zmax < Y (e r) := (Finset.mem_filter.mp (e r).property).2
  have hmem (j : Fin n) (hj : j ∈ candSet Y Z) : ∃ t : Fin k, (e t : Fin n) = j :=
    ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)⟩
  let A := Finset.univ.filter fun t : Fin k => c (e t) = true
  let r : Fin k := if hA : A.Nonempty then A.min' hA else ⟨k - 1, Nat.sub_lt hk one_pos⟩
  have hr_false (t : Fin k) (ht : t < r) : c (e t) = false := by
    by_contra h
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h⟩
    exact not_le.mpr (by simpa only [r, show A.Nonempty from ⟨t, htA⟩, ↓reduceDIte] using ht)
      (Finset.min'_le A t htA)
  have hr_true (h : r.val + 1 < k) : c (e r) = true := by
    by_cases hA : A.Nonempty
    · simpa only [r, hA, ↓reduceDIte] using (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
    · simp only [r, hA, ↓reduceDIte] at h
      omega
  set c' := shiftCoins (candSet Y Z) e c
  have hc'_true : ∀ t : Fin k, t ≤ r → c' (e t) = true := by
    rintro ⟨_ | m, hm⟩ ht
    · exact shiftCoins_zero hk _ e c
    · simp only [c', shiftCoins_succ, hr_false ⟨m, Nat.lt_of_succ_lt hm⟩
        (lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_succ_self m)) ht), Bool.not_false]
  have hchoice_lt (b : Fin n → Bool) (hb : ∀ t : Fin k, t < r → b (e t) = false)
      (j : Fin n) (hj : j ≠ e r) : onlineChoice Y Z b j < Y (e r) := by
    by_cases hK : j ∈ candSet Y Z
    · obtain ⟨t, rfl⟩ := hmem j hK
      rcases lt_or_gt_of_ne (fun ht => hj (congrArg Subtype.val (congrArg e ht))) with hlt | hgt
      · simpa [onlineChoice, hb t hlt] using
          (Finset.le_sup' Z (Finset.mem_univ _)).trans_lt (hKgt r)
      · exact (onlineChoice_le_Y hZY b _).trans_lt (hanti hgt)
    · exact (onlineChoice_le_Y hZY b j).trans_lt
        ((not_lt.mp fun h => hK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).trans_lt (hKgt r))
  have hprophet : Finset.univ.sup' Finset.univ_nonempty (onlineChoice Y Z c) ≤ Y (e r) :=
    Finset.sup'_le _ _ fun j _ => if h : j = e r then h ▸ onlineChoice_le_Y hZY c _
      else (hchoice_lt c hr_false j h).le
  set smax := Finset.univ.sup' Finset.univ_nonempty (sampleChoice Y Z c')
  have hsmax_lt : smax < Y (e r) :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => if h : j = e r then by
      subst h
      simpa [sampleChoice, onlineChoice, hc'_true r le_rfl] using
        (Finset.le_sup' Z (Finset.mem_univ _)).trans_lt (hKgt r)
    else hchoice_lt (fun i => !c' i) (fun t ht => by simp [hc'_true t ht.le]) j h
  have hWne : (coinWinSet Y Z c').Nonempty :=
    ⟨e r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [onlineChoice, hc'_true r le_rfl, ↓reduceIte] using hsmax_lt⟩⟩
  set w := (coinWinSet Y Z c').min' hWne
  have hwY : smax < Y w :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hWne)).2.trans_le (onlineChoice_le_Y hZY c' w)
  have hz_smax : zmax ≤ smax := Finset.sup'_le _ _ fun j _ =>
    (Z_le_onlineChoice hZY (fun i => !c' i) j).trans (Finset.le_sup' _ (Finset.mem_univ j))
  obtain ⟨t, hwt⟩ := hmem w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_smax.trans_lt hwY⟩)
  have htr : t ≤ r := not_lt.mp fun hgt => not_le.mpr (hwt ▸ hwY) <| by
    have h : r.val + 1 < k := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hgt) t.isLt
    have hval : sampleChoice Y Z c' (e ⟨r.val + 1, h⟩) = Y (e ⟨r.val + 1, h⟩) := by
      simp [sampleChoice, onlineChoice, c', shiftCoins_succ, hr_true h]
    have hle : (⟨r.val + 1, h⟩ : Fin k) ≤ t := Fin.le_def.mpr (Nat.succ_le_of_lt hgt)
    exact (hanti.antitone hle).trans (hval ▸ Finset.le_sup' _ (Finset.mem_univ _))
  simp only [prophetCoinVal, gamblerCoinVal, hWne, ↓reduceDIte]
  exact tagVal_mono <| hprophet.trans <| show Y (e r) ≤ onlineChoice Y Z c' w from by
    rw [← hwt]
    simpa only [onlineChoice, hc'_true t htr, ↓reduceIte] using hanti.antitone htr

/-- Summing over all `2ⁿ` coin configurations: `∑_c prophet ≤ 2 * ∑_c gambler`. -/
private theorem sum_prophetCoinVal_le_two_mul_sum_gamblerCoinVal {Y Z : Fin n → TaggedValue n}
    (hZY : ∀ i, Z i < Y i) (hY : Function.Injective Y) :
    ∑ c : Fin n → Bool, prophetCoinVal Y Z c ≤ 2 * ∑ c : Fin n → Bool, gamblerCoinVal Y Z c := by
  obtain ⟨istar, -, histar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
  have hk : 0 < (candSet Y Z).card :=
    Finset.card_pos.mpr ⟨istar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, histar ▸ hZY istar⟩⟩
  obtain ⟨e, hanti⟩ := exists_decreasing_enum hY (candSet Y Z)
  let φ : (Fin n → Bool) → (Fin n → Bool) × Bool :=
    fun c => (shiftCoins (candSet Y Z) e c, c (e ⟨(candSet Y Z).card - 1, Nat.sub_lt hk one_pos⟩))
  calc ∑ c : Fin n → Bool, prophetCoinVal Y Z c
      ≤ ∑ c : Fin n → Bool, gamblerCoinVal Y Z (φ c).1 :=
        Finset.sum_le_sum fun c _ => prophetCoinVal_le_gamblerCoinVal hZY hk e hanti c
    _ = ∑ p ∈ Finset.univ.image φ, gamblerCoinVal Y Z p.1 := by
        rw [Finset.sum_image fun _ _ _ _ h => shiftCoins_pair_injective hk _ e h]
    _ ≤ ∑ p : (Fin n → Bool) × Bool, gamblerCoinVal Y Z p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le
    _ = ∑ c : Fin n → Bool, ∑ _b : Bool, gamblerCoinVal Y Z c :=
        Fintype.sum_prod_type fun p => gamblerCoinVal Y Z p.1
    _ = 2 * ∑ c : Fin n → Bool, gamblerCoinVal Y Z c := by
        simp only [Fintype.sum_bool, ← two_mul, Finset.mul_sum]

end CoinPairing

/-! ### The sampling experiment and its sample/online symmetry -/

/-- A real-valued statistic of online values `x`, samples `s` and tie-breaking permutation `π`. -/
private abbrev SampleStat (n : ℕ) : Type :=
  (Fin n → ℝ≥0) → (Fin n → ℝ≥0) → Equiv.Perm (Fin (2 * n)) → ℝ≥0∞

/-- Expectation of a `SampleStat` over `s ~ piFin μ`, uniform `π` and `x ~ piFin μ`. -/
private noncomputable def sampleExp {n : ℕ} (μ : Fin n → PMF ℝ≥0) (F : SampleStat n) : ℝ≥0∞ :=
  ∑' s, piFin μ s * ∑' π, uniformOfFintype (Equiv.Perm (Fin (2 * n))) π *
    ∑' x, piFin μ x * F x s π

/-- The coordinate `m / 2` owning slot `m`. -/
private def slotOwner {n : ℕ} (m : Fin (2 * n)) : Fin n := ⟨m / 2, by omega⟩

/-- The other slot of the coordinate owning `m` (`2i ↔ 2i + 1`). -/
private def slotPartner {n : ℕ} (m : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (m / 2) + (1 - m % 2), by omega⟩

/-- Swap `(2i)` and `(2i + 1)` at each coordinate `i` where `c i = false`. -/
private def slotSwapPerm {n : ℕ} (c : Fin n → Bool) : Equiv.Perm (Fin (2 * n)) :=
  Function.Involutive.toPerm (fun m => if c (slotOwner m) then m else slotPartner m) fun m => by
    have hown : slotOwner (slotPartner m) = slotOwner m :=
      Fin.ext (by simp only [slotOwner, slotPartner]; omega)
    have hpart : slotPartner (slotPartner m) = m := Fin.ext (by simp only [slotPartner]; omega)
    by_cases hc : c (slotOwner m) <;> simp [hc, hown, hpart]

private theorem slotSwapPerm_apply {n : ℕ} (c : Fin n → Bool) {m m' : Fin (2 * n)} {i : Fin n}
    (hown : slotOwner m = i) (hpart : slotPartner m = m') :
    slotSwapPerm c m = if c i then m else m' := by
  subst hown hpart
  rfl

private theorem slotSwapPerm_onlineSlot {n : ℕ} (c : Fin n → Bool) (i : Fin n) :
    slotSwapPerm c (onlineSlot i) = if c i then onlineSlot i else sampleSlot i :=
  slotSwapPerm_apply c (Fin.ext (by simp only [slotOwner, onlineSlot]; omega))
    (Fin.ext (by simp only [slotPartner, onlineSlot, sampleSlot]; omega))

private theorem slotSwapPerm_sampleSlot {n : ℕ} (c : Fin n → Bool) (i : Fin n) :
    slotSwapPerm c (sampleSlot i) = if c i then sampleSlot i else onlineSlot i :=
  slotSwapPerm_apply c (Fin.ext (by simp only [slotOwner, sampleSlot]; omega))
    (Fin.ext (by simp only [slotPartner, onlineSlot, sampleSlot]; omega))

/-- Coordinatewise exchange `(s, x) ↦ (if c i then s i else x i, if c i then x i else s i)`. -/
private def swapTuples {α : Type*} {n : ℕ} (c : Fin n → Bool) :
    Equiv.Perm ((Fin n → α) × (Fin n → α)) :=
  Function.Involutive.toPerm
    (fun p => (fun i => if c i then p.1 i else p.2 i, fun i => if c i then p.2 i else p.1 i))
    fun p => Prod.ext (funext fun i => by dsimp only; cases c i <;> rfl)
      (funext fun i => by dsimp only; cases c i <;> rfl)

/-- Deferred decisions: exchange `(x i, onlineSlot i)` with `(s i, sampleSlot i)` wherever
`c i = false`. -/
private def coinSwap {n : ℕ} (c : Fin n → Bool) (F : SampleStat n) : SampleStat n :=
  fun x s π => F (fun i => if c i then x i else s i) (fun i => if c i then s i else x i)
    (π * slotSwapPerm c)

/-- `sampleExp` as an expectation over `π` of a sum over sample-online pairs `(s, x)`. -/
private theorem sampleExp_eq_tsum_pair {n : ℕ} (μ : Fin n → PMF ℝ≥0) (F : SampleStat n) :
    sampleExp μ F = ∑' π, uniformOfFintype (Equiv.Perm (Fin (2 * n))) π *
      ∑' p : (Fin n → ℝ≥0) × (Fin n → ℝ≥0), piFin μ p.1 * piFin μ p.2 * F p.2 p.1 π := by
  simp only [sampleExp, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun π => ?_
  rw [tsum_prod']
  exact tsum_congr fun s => tsum_congr fun x => by ring

/-- **Deferred-decisions invariance**: `coinSwap c` preserves every `sampleExp`. -/
private theorem sampleExp_coinSwap {n : ℕ} (μ : Fin n → PMF ℝ≥0) (c : Fin n → Bool)
    (F : SampleStat n) : sampleExp μ (coinSwap c F) = sampleExp μ F := by
  rw [sampleExp_eq_tsum_pair, sampleExp_eq_tsum_pair]
  conv_rhs => rw [← (Equiv.mulRight (slotSwapPerm c)).tsum_eq]
  refine tsum_congr fun π => ?_
  conv_rhs => rw [← (swapTuples c).tsum_eq]
  simp only [Equiv.coe_mulRight, uniformOfFintype_apply, coinSwap, swapTuples,
    Function.Involutive.toPerm, Equiv.coe_fn_mk, piFin_apply, ← Finset.prod_mul_distrib]
  congr 1
  refine tsum_congr fun p => congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) rfl
  cases c i <;> simp [mul_comm]

private theorem sampleExp_sum {n : ℕ} (μ : Fin n → PMF ℝ≥0) {ι : Type*} (S : Finset ι)
    (F : ι → SampleStat n) :
    sampleExp μ (fun x s π => ∑ c ∈ S, F c x s π) = ∑ c ∈ S, sampleExp μ (F c) := by
  simp only [sampleExp, Finset.mul_sum, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]

private theorem sampleExp_le_mul {n : ℕ} (μ : Fin n → PMF ℝ≥0) {F G : SampleStat n} (a : ℝ≥0∞)
    (h : ∀ x s π, F x s π ≤ a * G x s π) : sampleExp μ F ≤ a * sampleExp μ G := by
  simp only [sampleExp, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun s => tsum_le_tsum fun π => tsum_le_tsum fun x => ?_
  calc _ ≤ piFin μ s * (uniformOfFintype _ π * (piFin μ x * (a * G x s π))) := by
        gcongr
        exact h x s π
    _ = _ := by ring

/-! ### Main theorem -/

/-- The prophet's value under a coin configuration, read off the online tags. -/
private theorem listMax_eq_prophetCoinVal {n : ℕ} [NeZero n] {x : Fin n → ℝ≥0}
    {π : Equiv.Perm (Fin (2 * n))} {Y Z : Fin n → TaggedValue n} {c : Fin n → Bool}
    (hX : ∀ i, onlineTag (x i) π i = onlineChoice Y Z c i) :
    (listMax (List.ofFn x) : ℝ≥0∞) = prophetCoinVal Y Z c := by
  have hx : x = fun i => (ofLex (onlineChoice Y Z c i)).1 := funext fun i => by
    rw [← hX]
    rfl
  rw [prophetCoinVal, tagVal, listMax_ofFn_eq_sup', hx]
  exact congrArg _ (Finset.apply_sup'_eq_sup'_comp _ (fun t : TaggedValue n => (ofLex t).1)
    fun _ _ => Monotone.map_max fun _ _ => Prod.Lex.monotone_fst _ _).symm

/-- The gambler's value under a coin configuration, read off the online and sample tags. -/
private theorem firstBeatReward_eq_gamblerCoinVal {n : ℕ} [NeZero n] {x s : Fin n → ℝ≥0}
    {π : Equiv.Perm (Fin (2 * n))} {Y Z : Fin n → TaggedValue n} {c : Fin n → Bool}
    (hX : ∀ i, onlineTag (x i) π i = onlineChoice Y Z c i)
    (hS : ∀ j, sampleTag s π j = sampleChoice Y Z c j) :
    firstBeatReward x s π = gamblerCoinVal Y Z c := by
  have hx : ∀ i, (x i : ℝ≥0∞) = tagVal (onlineChoice Y Z c i) := fun i => by
    rw [← hX]
    rfl
  simp only [firstBeatReward, gamblerCoinVal, coinWinSet, hX, hS, hx, Finset.sup'_lt_iff,
    Finset.mem_univ, forall_const]

/-- Pointwise coin averaging: for fixed `(x, s, π)`, the prophet's maximum summed over all `2ⁿ`
deferred-decision swaps is at most twice the gambler's reward summed over them. -/
private theorem sum_coinSwap_listMax_le {n : ℕ} [NeZero n] (x s : Fin n → ℝ≥0)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∑ c, coinSwap c (fun x _ _ => (listMax (List.ofFn x) : ℝ≥0∞)) x s π ≤
      2 * ∑ c, coinSwap c firstBeatReward x s π := by
  let p₀ : Fin n → TaggedValue n := fun i => onlineTag (x i) π i
  let p₁ : Fin n → TaggedValue n := fun i => sampleTag s π i
  -- Orient each pair: `Y i` is the larger of `p₀ i, p₁ i` and `Z i` the smaller.
  let d : Fin n → Bool := fun i => decide (p₁ i < p₀ i)
  let Y : Fin n → TaggedValue n := fun i => if d i then p₀ i else p₁ i
  let Z : Fin n → TaggedValue n := fun i => if d i then p₁ i else p₀ i
  have hrank : ∀ i, (ofLex (Y i)).2 = π (if d i then onlineSlot i else sampleSlot i) :=
    fun i => by
      simp only [Y]
      split <;> rfl
  have hne : ∀ i, p₀ i ≠ p₁ i := fun i h => by
    have := π.injective (congrArg (fun t => (ofLex t).2) h)
    simp [onlineSlot, sampleSlot, Fin.ext_iff] at this
  have hZY : ∀ i, Z i < Y i := fun i => by
    by_cases h : p₁ i < p₀ i
    · simp [Y, Z, d, h]
    · simpa [Y, Z, d, h] using lt_of_le_of_ne (not_lt.mp h) (hne i)
  have hY : Function.Injective Y := fun i j h => by
    have := π.injective ((hrank i).symm.trans ((congrArg (fun t => (ofLex t).2) h).trans (hrank j)))
    ext
    split_ifs at this <;> simp [onlineSlot, sampleSlot, Fin.ext_iff] at this <;> omega
  -- Reindex the coins by `c ↦ (c == d)`, so that `c i = true` puts `Y i` online.
  let e : Equiv.Perm (Fin n → Bool) := Function.Involutive.toPerm (fun c i => c i == d i)
    fun c => funext fun i => by
      dsimp only
      cases c i <;> cases d i <;> rfl
  have htag : ∀ c i,
      onlineTag (if e c i then x i else s i) (π * slotSwapPerm (e c)) i = onlineChoice Y Z c i ∧
        sampleTag (fun j => if e c j then s j else x j) (π * slotSwapPerm (e c)) i =
          sampleChoice Y Z c i := fun c i => by
    simp only [onlineTag, sampleTag, Equiv.Perm.mul_apply, slotSwapPerm_onlineSlot,
      slotSwapPerm_sampleSlot, onlineChoice, sampleChoice, Y, Z, p₀, p₁, e,
      Function.Involutive.toPerm, Equiv.coe_fn_mk]
    by_cases hc : c i <;> by_cases hd : d i <;> simp [hc, hd]
  calc _ = ∑ c, prophetCoinVal Y Z c := by
        rw [← Equiv.sum_comp e]
        exact Finset.sum_congr rfl fun c _ => listMax_eq_prophetCoinVal fun i => (htag c i).1
    _ ≤ 2 * ∑ c, gamblerCoinVal Y Z c := sum_prophetCoinVal_le_two_mul_sum_gamblerCoinVal hZY hY
    _ = _ := by
        rw [← Equiv.sum_comp e fun c => coinSwap c firstBeatReward x s π]
        exact congrArg _ <| Finset.sum_congr rfl fun c _ =>
          (firstBeatReward_eq_gamblerCoinVal (fun i => (htag c i).1) fun i => (htag c i).2).symm

/-- **The single-sample prophet inequality** ([RubinsteinWangWeinberg2020], Theorem 1, p. 1, and
Proof of Theorem 1, §3, p. 4).

For any `n` independent nonnegative distributions `μ : Fin n → PMF ℝ≥0`, given one offline sample
`sᵢ ~ μᵢ` from each distribution and an independent uniform tie-breaking permutation `π`, the
online stopping rule `singleSampleRule s π` collects in expectation at least half of the prophet's
expected maximum `expectedMax (List.ofFn μ)`. No finiteness or atom-freeness hypothesis is
needed. -/
theorem expectedMax_le_two_mul_singleSampleExpectedReward {n : ℕ} (μ : Fin n → PMF ℝ≥0) :
    expectedMax (List.ofFn μ) ≤ 2 * singleSampleExpectedReward μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [expectedMax, listMax]
  have : NeZero n := ⟨hn.ne'⟩
  have hLHS : expectedMax (List.ofFn μ) =
      sampleExp μ fun x _ _ => (listMax (List.ofFn x) : ℝ≥0∞) := by
    simp only [sampleExp, expectedMax, tsum_jointLaw_ofFn_mul, tsum_mul_const]
  have hRHS : singleSampleExpectedReward μ = sampleExp μ firstBeatReward := by
    simp only [sampleExp, singleSampleExpectedReward, expectedReward, tsum_jointLaw_ofFn_mul,
      payoff_singleSampleRule_ofFn]
  -- Average both sides over the `2ⁿ` deferred-decision swaps `coinSwap c`.
  have havg : ∀ F, (Fintype.card (Fin n → Bool) : ℝ≥0∞) * sampleExp μ F =
      sampleExp μ fun x s π => ∑ c, coinSwap c F x s π := fun F => by
    simp only [sampleExp_sum, sampleExp_coinSwap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by simp
  rw [← ENNReal.mul_le_mul_iff_right hcard (ENNReal.natCast_ne_top _), mul_left_comm, hLHS, hRHS,
    havg, havg]
  exact sampleExp_le_mul μ 2 (sum_coinSwap_listMax_le · · ·)

/-! ### Arrival-order invariance and atom-boundary witness -/

private theorem expectedMax_perm {n : ℕ} (μ : Fin n → PMF ℝ≥0) (σ : Equiv.Perm (Fin n)) :
    expectedMax (List.ofFn (μ ∘ σ)) = expectedMax (List.ofFn μ) := by
  rw [expectedMax, expectedMax, tsum_jointLaw_ofFn_mul, tsum_jointLaw_ofFn_mul,
    ← (Equiv.arrowCongr σ.symm (Equiv.refl ℝ≥0)).tsum_eq]
  refine tsum_congr fun x => ?_
  have hp : (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := σ.ofFn_comp_perm x
  have hle : ∀ {l l' : List ℝ≥0}, l.Perm l' → listMax l ≤ listMax l' := fun h =>
    (listMax_le_iff _ _).mpr fun v hv => (listMax_le_iff _ _).mp le_rfl v (h.subset hv)
  have hmax : listMax (List.ofFn (x ∘ σ)) = listMax (List.ofFn x) :=
    le_antisymm (hle hp) (hle hp.symm)
  change piFin (μ ∘ σ) (x ∘ σ) * (listMax (List.ofFn (x ∘ σ)) : ℝ≥0∞) = _
  rw [hmax, piFin_apply, piFin_apply, ← Equiv.prod_comp σ fun i => μ i (x i)]
  rfl

/-- **Arrival-order invariance**: under any fixed arrival permutation `σ : Equiv.Perm (Fin n)`,
running the single-sample algorithm on `μ ∘ σ` achieves at least half of
`expectedMax (List.ofFn μ)`. -/
theorem expectedMax_le_two_mul_singleSampleExpectedReward_perm {n : ℕ} (μ : Fin n → PMF ℝ≥0)
    (σ : Equiv.Perm (Fin n)) :
    expectedMax (List.ofFn μ) ≤ 2 * singleSampleExpectedReward (μ ∘ σ) := by
  rw [← expectedMax_perm μ σ]
  exact expectedMax_le_two_mul_singleSampleExpectedReward (μ ∘ σ)

/-- Without randomized tie-breaking, the deterministic strict-maximum rule `strictSampleRule`
collects `0` on `n ≥ 1` identical point-mass distributions `PMF.pure a`, since every online value
equals the sample maximum `a`. -/
theorem expectedReward_strictSampleRule_pure_eq_zero {n : ℕ} [NeZero n] (a : ℝ≥0) :
    strictSampleExpectedReward (fun _ : Fin n => PMF.pure a) = 0 := by
  have hpi : piFin (fun _ : Fin n => PMF.pure a) = PMF.pure (fun _ => a) := by
    ext s
    rw [piFin_apply, PMF.pure_apply]
    by_cases hs : s = fun _ => a
    · simp [hs]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
      rw [ite_eq_right hs]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])
  rw [strictSampleExpectedReward, hpi, tsum_pure_mul, expectedReward, tsum_jointLaw_ofFn_mul, hpi,
    tsum_pure_mul, List.ofFn_const]
  suffices ∀ (m : ℕ) (past : List ℝ≥0),
      payoff (strictSampleRule (fun _ : Fin n => a)) reward past (List.replicate m a) = 0 from
    this n []
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
      intro past
      have hf : strictSampleRule (fun _ : Fin n => a) (a :: past) = false := by
        simp [strictSampleRule, acceptRule]
      simp [List.replicate_succ, payoff_cons, hf, ih]

end Cslib.Probability.OptimalStopping.Prophet
