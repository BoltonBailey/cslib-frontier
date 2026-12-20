/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Languages.Probabilistic.Concentration
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Targeted hitting-set generators, refutation, and PromiseBPP derandomization

This module formalizes the three-way equivalence of [Chen, Tell, and Williams][ChenTellWilliams2023]
(FOCS 2023) between:

1. **Full `PromiseBPP` derandomization:** `PromiseBPP encBits ⊆ PromiseP encBits`
   ([Goldreich][Goldreich2006]);
2. **Targeted hitting-set generators (`TargetedHSGExists`):** every polynomial-time verifier `V`
   with coin polynomial `p` admits a deterministic polynomial-time generator `H` outputting a list
   of `p(|x|)`-bit candidates that hits `V (x, ·)` whenever its acceptance density is at least
   `1 / 2`;
3. **Deterministic single-witness refutation (`SingleWitnessRefuterExists`):** every
   polynomial-time predicate `P_bad` admits a deterministic polynomial-time refuter `R` producing a
   single `p(|x|)`-bit witness satisfying `P_bad (x, R x) = true` whenever `P_bad (x, ·)` has
   density at least `1 / 2`.

The cycle of implications proceeds as follows:

* **`PromiseBPP ⊆ PromiseP → SingleWitnessRefuterExists`
  (`singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP`):** define an internal prefix-density
  promise problem deciding whether the acceptance density of random suffixes extending a prefix
  `pref` is at least `1 / 2 - step / (4 * m)` or at most `1 / 2 - (step + 1) / (4 * m)`, prove it
  lies in `PromiseBPP encBits` by independent repeated sampling ([Hoeffding][Hoeffding1963]), and
  run bit-by-bit greedy prefix search using the resulting deterministic polynomial-time decider.
* **`SingleWitnessRefuterExists → TargetedHSGExists`
  (`targetedHSGExists_of_singleWitnessRefuterExists`):** wrap the single witness `R x` into a
  singleton candidate list (filtering to length `p(|x|)`).
* **`TargetedHSGExists → PromiseBPP ⊆ PromiseP`
  (`PromiseBPP_subset_PromiseP_of_targetedHSGExists`):** following [Andreev, Clementi, and
  Rolim][AndreevClementiRolim1998] and Lautemann's shift-covering argument [Lautemann1983],
  [AroraBarak09], amplify a
  `PromiseBPP` verifier to error at most `2 ^ (-q(n))` and apply targeted hitting-set generators
  twice—first to eliminate the inner shift-covering quantifier and second to hit a good shift tuple.

We also include the direct `PromiseRP` derandomization
(`PromiseRP_subset_PromiseP_of_targetedHSGExists`), the language corollary
`BPP_eq_P_of_targetedHSGExists`, and the slice-inhabited infinitely-often companions
(`IsFrequentlyTargetedHSG`, `mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG`,
`RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG`).

## Main definitions

* `Cslib.Complexity.IsTargetedHSG`, `Cslib.Complexity.TargetedHSGExists`
* `Cslib.Complexity.IsWitnessRefuter`, `Cslib.Complexity.SingleWitnessRefuterExists`
* `Cslib.Complexity.IsFrequentlyTargetedHSG`, `Cslib.Complexity.FrequentlyTargetedHSGExists`

## Main results

* `Cslib.Complexity.singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP`
* `Cslib.Complexity.targetedHSGExists_of_singleWitnessRefuterExists`
* `Cslib.Complexity.PromiseRP_subset_PromiseP_of_targetedHSGExists`
* `Cslib.Complexity.PromiseBPP_subset_PromiseP_of_targetedHSGExists`
* `Cslib.Complexity.PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation`
* `Cslib.Complexity.BPP_eq_P_of_targetedHSGExists`
* `Cslib.Complexity.mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG`
* `Cslib.Complexity.RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG`

## References

* [A. E. Andreev, A. E. F. Clementi, J. D. P. Rolim, *A New General Derandomization
  Method*][AndreevClementiRolim1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Chen, R. Tell, R. R. Williams, *Derandomization vs Refutation: A Unified Framework for
  Characterizing Derandomization*][ChenTellWilliams2023]
* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [C. Lautemann, *BPP and the polynomial hierarchy*][Lautemann1983]
* [M. Sipser, *A complexity theoretic approach to randomness*][Sipser1983]
-/

public section

namespace Cslib.Complexity

open Filter Finset Probability PromiseProblem Turing.MultiTapeTM

/-! ### Core definitions: targeted HSGs, witness refuters, and generator refutation -/

/-- A deterministic polynomial-time generator `H` is a **targeted hitting-set generator** for a
verifier `V` with coin-length polynomial `p` when, on every input `x`, `H x` outputs a list of
`p(|x|)`-bit strings containing at least one accepted string whenever `V (x, ·)` accepts at least
half of all `p(|x|)`-bit strings. -/
@[expose]
def IsTargetedHSG (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (H : List Bool → List (List Bool)) : Prop :=
  ComputableInPolyTime H encBits (encList encBits) ∧
    (∀ x, ∀ r ∈ H x, r.length = p.eval x.length) ∧
    ∀ x, 2 ^ p.eval x.length ≤ 2 * acceptCount V x (p.eval x.length) →
      ∃ r ∈ H x, V (x, r) = true

/-- **Targeted hitting-set generators exist** for every polynomial-time verifier on standard
bitstrings `encBits` [ChenTellWilliams2023]. -/
@[expose]
def TargetedHSGExists : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComputableInPolyTime V (encProd encBits encBits) encBool →
      ∃ H, IsTargetedHSG p V H

/-- A deterministic polynomial-time algorithm `R` is a **single-witness refuter** for a predicate
`P_bad` with witness-length polynomial `p` when, on every input `x` for which `P_bad (x, ·)` holds
on at least half of all `p(|x|)`-bit strings, `R x` is a `p(|x|)`-bit string satisfying
`P_bad (x, R x) = true`. -/
@[expose]
def IsWitnessRefuter (p : Polynomial ℕ) (P_bad : List Bool × List Bool → Bool)
    (R : List Bool → List Bool) : Prop :=
  ComputableInPolyTime R encBits encBits ∧
    ∀ x, 2 ^ p.eval x.length ≤ 2 * acceptCount P_bad x (p.eval x.length) →
      (R x).length = p.eval x.length ∧ P_bad (x, R x) = true

/-- **Deterministic single-witness refuters exist** for every polynomial-time bad-witness predicate
on standard bitstrings `encBits` [ChenTellWilliams2023]. -/
@[expose]
def SingleWitnessRefuterExists : Prop :=
  ∀ (p : Polynomial ℕ) (P_bad : List Bool × List Bool → Bool),
    ComputableInPolyTime P_bad (encProd encBits encBits) encBool →
      ∃ R, IsWitnessRefuter p P_bad R

/-! ### Prefix-density promise problem -/

/-- A query for bit-by-bit prefix search: an input instance `inst`, the random-bit prefix `pref`
fixed so far, and the search step index `step` encoded in unary. -/
private structure PrefixDensityQuery where
  /-- The input instance to the verifier. -/
  inst : List Bool
  /-- The prefix of random bits fixed so far. -/
  pref : List Bool
  /-- The prefix-search step index determining the additive density threshold. -/
  step : ℕ
  deriving DecidableEq

/-- Encoding of `PrefixDensityQuery` as the framed tuple `(inst, pref, step)` with `step` in
unary. -/
private enc_structure encPrefixDensityQuery : PrefixDensityQuery where
  inst : encBits,
  pref : encBits,
  step : encUnary

/-- Total polynomial-time decoder for `encPrefixDensityQuery`. -/
private def prefixDensityQueryDecoder : Decoder encPrefixDensityQuery :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.unary)).map
    (fun (inst, pref, step) => ⟨inst, pref, step⟩)
    (fun q => (q.inst, q.pref, q.step))
    (fun _ => rfl)
    (fun _ => rfl)

/-- The number of `rem`-bit suffixes `suf` such that `V (inst, pref ++ suf) = true`. -/
private def suffixAcceptCount (V : List Bool × List Bool → Bool) (inst pref : List Bool)
    (rem : ℕ) : ℕ :=
  (Finset.univ.filter fun suf : Fin rem → Bool => V (inst, pref ++ List.ofFn suf) = true).card

private theorem suffixAcceptCount_nil (V : List Bool × List Bool → Bool) (inst : List Bool)
    (m : ℕ) :
    suffixAcceptCount V inst [] m = acceptCount V inst m := by
  simp [suffixAcceptCount, acceptCount]

private theorem suffixAcceptCount_zero (V : List Bool × List Bool → Bool) (inst pref : List Bool) :
    suffixAcceptCount V inst pref 0 = if V (inst, pref) = true then 1 else 0 := by
  simp only [suffixAcceptCount, Finset.univ_unique, Finset.filter_singleton, List.ofFn_zero,
    List.append_nil]
  split_ifs <;> simp

private theorem suffixAcceptCount_succ (V : List Bool × List Bool → Bool) (inst pref : List Bool)
    (d : ℕ) :
    suffixAcceptCount V inst pref (d + 1) =
      suffixAcceptCount V inst (pref ++ [true]) d +
        suffixAcceptCount V inst (pref ++ [false]) d := by
  simpa only [suffixAcceptCount, List.append_assoc, List.singleton_append] using
    BitString.card_filter_ofFn_succ d (fun w => V (inst, pref ++ w) = true)

/-- The **prefix-density promise problem** on standard bitstrings `encBits`: given an encoded
`PrefixDensityQuery` `q = ⟨inst, pref, step⟩` with `|pref| ≤ m` and `step < m` (where
`m = p(|inst|)`), decide whether the acceptance density of random suffixes extending `pref` to
length `m` is at least `1 / 2 - step / (4 * m)` (yes-instance) or at most
`1 / 2 - (step + 1) / (4 * m)` (no-instance), expressed exactly over `ℕ`. -/
private def prefixDensityPromise (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) :
    PromiseProblem (List Bool) where
  yes := {u | ∃ q : PrefixDensityQuery, u = encPrefixDensityQuery q ∧
    let m := p.eval q.inst.length
    q.pref.length ≤ m ∧ q.step < m ∧
    (2 * m - q.step) * 2 ^ (m - q.pref.length) ≤
      4 * m * suffixAcceptCount V q.inst q.pref (m - q.pref.length)}
  no := {u | ∃ q : PrefixDensityQuery, u = encPrefixDensityQuery q ∧
    let m := p.eval q.inst.length
    q.pref.length ≤ m ∧ q.step < m ∧
    4 * m * suffixAcceptCount V q.inst q.pref (m - q.pref.length) ≤
      (2 * m - (q.step + 1)) * 2 ^ (m - q.pref.length)}
  disjoint := Set.disjoint_left.2 fun u hyes hno => by
    rcases hyes with ⟨q₁, rfl, _, hstep, hge⟩
    rcases hno with ⟨q₂, heq, _, _, hle⟩
    obtain rfl : q₁ = q₂ := encPrefixDensityQuery.injective heq
    have hpow : 0 < 2 ^ (p.eval q₁.inst.length - q₁.pref.length) := Nat.two_pow_pos _
    have hlt : 2 * p.eval q₁.inst.length - (q₁.step + 1) <
        2 * p.eval q₁.inst.length - q₁.step := by omega
    have hstrict :
        (2 * p.eval q₁.inst.length - (q₁.step + 1)) *
          2 ^ (p.eval q₁.inst.length - q₁.pref.length) <
        (2 * p.eval q₁.inst.length - q₁.step) *
          2 ^ (p.eval q₁.inst.length - q₁.pref.length) :=
      Nat.mul_lt_mul_of_pos_right hlt hpow
    omega

/-! ### `prefixDensityPromise ∈ PromiseBPP encBits` -/

/-- One random suffix trial for an arbitrary bitstring decoded as a `PrefixDensityQuery`. -/
private noncomputable def prefixDensityTrial (p : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (u : List Bool) : ProbComp Bool :=
  let q := prefixDensityQueryDecoder.decode u
  (fun suf => V (q.inst, q.pref ++ suf)) <$>
    BitString.sampleList (p.eval q.inst.length - q.pref.length)

private theorem isPPTOn_prefixDensityTrial (p : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    IsPPTOn encBits encBool (prefixDensityTrial p V) := by
  have := prefixDensityQueryDecoder.computableInPolyTime
  exact IsPPTOn.of_seeded (f := fun x : List Bool × List Bool =>
    V ((prefixDensityQueryDecoder.decode x.1).inst,
      (prefixDensityQueryDecoder.decode x.1).pref ++ x.2)) (by polytime) (by polytime)

private theorem eval_prefixDensityTrial_true_toReal (p : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (q : PrefixDensityQuery) :
    (ProbComp.eval (prefixDensityTrial p V (encPrefixDensityQuery q)) true).toReal =
      (suffixAcceptCount V q.inst q.pref (p.eval q.inst.length - q.pref.length) : ℝ) /
        2 ^ (p.eval q.inst.length - q.pref.length) := by
  simpa only [prefixDensityTrial, prefixDensityQueryDecoder.decode_enc, suffixAcceptCount,
    acceptCount] using probability_sampleList_verifier
      (V := fun x : PrefixDensityQuery × List Bool => V (x.1.inst, x.1.pref ++ x.2))
      q (p.eval q.inst.length - q.pref.length)

private theorem testProbabilityLT_outcome_le_quarter {p : ProbComp Bool}
    {invTol num denom : ℕ} (hinv : 0 < invTol) (hdenom : 0 < denom) (b : Bool)
    (hbad : ¬ if b then
      (ProbComp.eval p true).toReal ≤ (num : ℝ) / denom + 1 / invTol
      else (num : ℝ) / denom - 1 / invTol ≤ (ProbComp.eval p true).toReal) :
    (ProbComp.eval (OracleComp.testProbabilityLT ((2 + 1) * invTol ^ 2) num denom p) b).toReal ≤
      1 / 4 := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (le_trans (Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
    (ProbComp.testProbabilityLT_error_pow 2 invTol num denom hinv hdenom p)).trans_eq (by norm_num)
  exact Set.singleton_subset_iff.2 hbad

private theorem prefixDensity_midpoint_gap {m step : ℕ} (hstep : step < m) :
    ((4 * m - 2 * step - 1 : ℕ) : ℝ) / (8 * m : ℕ) + 1 / (16 * m : ℕ) <
      ((2 * m - step : ℕ) : ℝ) / (4 * (m : ℝ)) ∧
    ((2 * m - (step + 1) : ℕ) : ℝ) / (4 * (m : ℝ)) <
      ((4 * m - 2 * step - 1 : ℕ) : ℝ) / (8 * m : ℕ) - 1 / (16 * m : ℕ) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Nat.sub_sub, Nat.cast_sub (by omega : 2 * step + 1 ≤ 4 * m),
    Nat.cast_sub (by omega : step ≤ 2 * m), Nat.cast_sub (by omega : step + 1 ≤ 2 * m)]
  push_cast
  constructor <;> field_simp
  all_goals linarith

/-- **Prefix-density estimation lies in `PromiseBPP encBits`**: independently sampling
`3 * (16 * max 1 m) ^ 2` random suffixes of length `m - |pref|` and comparing the empirical
acceptance count against the midpoint threshold `(4 * m - 2 * step - 1) / (8 * m)` decides
`prefixDensityPromise p V` with error at most `1 / 4 < 1 / 3` by Hoeffding's inequality
[Hoeffding1963]. -/
private theorem prefixDensityPromise_mem_PromiseBPP (p : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    prefixDensityPromise p V ∈ PromiseBPP encBits := by
  let dec := prefixDensityQueryDecoder.decode
  let mFn (u : List Bool) : ℕ := p.eval (dec u).inst.length
  let test (u : List Bool) : ProbComp Bool :=
    OracleComp.testProbabilityLT (3 * (16 * max 1 (mFn u)) ^ 2)
      (4 * mFn u - 2 * (dec u).step - 1) (8 * max 1 (mFn u)) (prefixDensityTrial p V u)
  have htest_eq (q : PrefixDensityQuery) (hm : 0 < p.eval q.inst.length) :
      test (encPrefixDensityQuery q) =
        OracleComp.testProbabilityLT ((2 + 1) * (16 * p.eval q.inst.length) ^ 2)
          (4 * p.eval q.inst.length - 2 * q.step - 1) (8 * p.eval q.inst.length)
          (prefixDensityTrial p V (encPrefixDensityQuery q)) := by
    simp only [test, mFn, dec, prefixDensityQueryDecoder.decode_enc, Nat.max_eq_right hm]
  refine mem_PromiseBPP_iff_exists_isPPTOn.2 ⟨fun u => Bool.not <$> test u,
    ((isPPTOn_prefixDensityTrial p hV).testProbabilityLT (by polytime [mFn, dec])
      (by polytime [mFn, dec]) (by polytime [mFn, dec])).map ComputableInPolyTime.bool_not,
    ?_, ?_⟩
  · rintro _ ⟨q, rfl, _, hqstep, hge⟩
    have htr := eval_prefixDensityTrial_true_toReal p V q
    set m := p.eval q.inst.length
    have hm_pos : 0 < m := by omega
    have hμ_ge := htr.symm ▸ (div_le_div_iff₀ (a := ((2 * m - q.step : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < 4 * m) (by positivity)).2 (by cast_linarith [hge])
    have htrue_le : Pr[test (encPrefixDensityQuery q)] ≤ 1 / 4 :=
      htest_eq q hm_pos ▸ testProbabilityLT_outcome_le_quarter (by positivity) (by positivity)
        true (by
          simpa only [ite_true, not_le] using (prefixDensity_midpoint_gap hqstep).1.trans_le hμ_ge)
    change 2 / 3 ≤ Pr[Bool.not <$> test (encPrefixDensityQuery q)]
    linarith [ProbComp.probability_not (test (encPrefixDensityQuery q))]
  · rintro _ ⟨q, rfl, _, hqstep, hle⟩
    have htr := eval_prefixDensityTrial_true_toReal p V q
    set m := p.eval q.inst.length
    have hm_pos : 0 < m := by omega
    have hμ_le := htr.symm ▸ (div_le_div_iff₀ (c := ((2 * m - (q.step + 1) : ℕ) : ℝ))
      (by positivity) (by positivity : (0 : ℝ) < 4 * m)).2 (by cast_linarith [hle])
    have hfalse_le : (ProbComp.eval (test (encPrefixDensityQuery q)) false).toReal ≤ 1 / 4 :=
      htest_eq q hm_pos ▸ testProbabilityLT_outcome_le_quarter (by positivity) (by positivity)
        false (by simpa only [Bool.false_eq_true, ite_false, not_le] using
          hμ_le.trans_lt (prefixDensity_midpoint_gap hqstep).2)
    have hprob_false : Pr[Bool.not <$> test (encPrefixDensityQuery q)] =
        (ProbComp.eval (test (encPrefixDensityQuery q)) false).toReal := by
      simp [ProbComp.eval_map, PMF.map_apply, tsum_fintype]
    change 2 / 3 ≤ Pr[Bool.not <$> (Bool.not <$> test (encPrefixDensityQuery q))]
    rw [Functor.map_map]
    simpa using show (2 / 3 : ℝ) ≤ Pr[test (encPrefixDensityQuery q)] by
      linarith [ProbComp.probability_not (test (encPrefixDensityQuery q))]

/-! ### `PromiseBPP ⊆ PromiseP → SingleWitnessRefuterExists` -/

/-- One step of greedy bit-by-bit prefix search using a decider `D` for `prefixDensityPromise`. -/
private def prefixSearchStep (D : List Bool → Bool) (inst pref : List Bool) (k : ℕ) :
    List Bool :=
  if D (encPrefixDensityQuery ⟨inst, pref ++ [false], k⟩) then
    pref ++ [false]
  else
    pref ++ [true]

private theorem prefixSearchStep_invariant {p : Polynomial ℕ}
    {P_bad : List Bool × List Bool → Bool} {D : List Bool → Bool}
    (hD_yes : ∀ u ∈ (prefixDensityPromise p P_bad).yes, D u = true)
    (hD_no : ∀ u ∈ (prefixDensityPromise p P_bad).no, D u = false)
    (x : List Bool) (hx : 2 ^ p.eval x.length ≤ 2 * acceptCount P_bad x (p.eval x.length))
    (k : ℕ) (hk : k ≤ p.eval x.length) :
    let m := p.eval x.length
    let pref := (List.range k).foldl (prefixSearchStep D x) []
    pref.length = k ∧
      (2 * m - k) * 2 ^ (m - k) ≤ 4 * m * suffixAcceptCount P_bad x pref (m - k) := by
  set m := p.eval x.length with hm_def
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.sub_zero, suffixAcceptCount_nil]
    exact ⟨rfl, by linarith [Nat.mul_le_mul_left (2 * m) hx]⟩
  | succ k ih =>
    obtain ⟨hlen, hdens⟩ := ih (by omega)
    set pref := (List.range k).foldl (prefixSearchStep D x) []
    rw [show (List.range (k + 1)).foldl (prefixSearchStep D x) [] = prefixSearchStep D x pref k by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]]
    set d := m - (k + 1)
    have hq_pref : (pref ++ [false]).length ≤ m := by simp [hlen]; omega
    have hq_rem : m - (pref ++ [false]).length = d := by simp [hlen]; omega
    unfold prefixSearchStep
    refine ⟨by split_ifs <;> simp [hlen], ?_⟩
    cases hDq : D (encPrefixDensityQuery ⟨x, pref ++ [false], k⟩) with
    | true =>
      simp only [↓reduceIte]
      by_contra hlt
      exact Bool.false_ne_true
        ((hD_no _ ⟨⟨x, pref ++ [false], k⟩, rfl, hq_pref, show k < m by omega, by
        simpa only [← hm_def, hq_rem, d] using (Nat.lt_of_not_ge hlt).le⟩).symm.trans hDq)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0_lt : 4 * m * suffixAcceptCount P_bad x (pref ++ [false]) d <
          (2 * m - k) * 2 ^ d := by
        by_contra hge
        exact Bool.false_ne_true (hDq.symm.trans (hD_yes _ ⟨⟨x, pref ++ [false], k⟩, rfl, hq_pref,
          show k < m by omega, by simpa only [← hm_def, hq_rem] using Nat.le_of_not_lt hge⟩))
      rw [show m - k = d + 1 by omega, pow_succ', suffixAcceptCount_succ] at hdens
      linarith [Nat.mul_le_mul_right (2 ^ d) (show 2 * m - (k + 1) ≤ 2 * m - k by omega)]

/-- **Deterministic refutation from `PromiseBPP ⊆ PromiseP`** [ChenTellWilliams2023]: if
`PromiseBPP encBits ⊆ PromiseP encBits`, then every polynomial-time predicate `P_bad` admits a
deterministic polynomial-time single-witness refuter. -/
theorem singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP
    (hDerand : PromiseBPP encBits ⊆ PromiseP encBits) :
    SingleWitnessRefuterExists := by
  intro p P_bad hP
  obtain ⟨D, hD_poly, hD_yes, hD_no⟩ :=
    mem_PromiseP_iff.1 (hDerand (prefixDensityPromise_mem_PromiseBPP p hP))
  let R (x : List Bool) := (List.range (p.eval x.length)).foldl (prefixSearchStep D x) []
  have := ComputableInPolyTime.encoding_comp
    (by polytime : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => (⟨q.1.1, q.1.2 ++ [false], q.2⟩ : PrefixDensityQuery))
      (encProd (encProd encBits encBits) encUnary) encPrefixDensityQuery)
  refine ⟨R, ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
      (encL := encList encUnary) (encB := encBits) (encP := encBits) (par := id)
      (list := fun x => List.range (p.eval x.length)) (init := fun _ => [])
      (step := prefixSearchStep D) (by polytime) (by polytime) (.const [])
      (by polytime [prefixSearchStep])
      (growth := fun _ => 1) (.const 1) fun _ _ _ _ => by
        simp only [prefixSearchStep, encBits_apply]
        split_ifs <;> simp,
    fun x hx => ?_⟩
  set m := p.eval x.length with hm_def
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, acceptCount_zero] at hx
    exact ⟨by simp [R, ← hm_def, hm0], by split_ifs at hx <;> simp_all [R, ← hm_def]⟩
  · obtain ⟨hlen, hdens⟩ := prefixSearchStep_invariant hD_yes hD_no x hx m le_rfl
    rw [Nat.sub_self, pow_zero, mul_one, suffixAcceptCount_zero] at hdens
    exact ⟨hlen, by split_ifs at hdens with htrue <;> first | exact htrue | omega⟩

/-! ### `SingleWitnessRefuterExists → TargetedHSGExists` and `PromiseRP` derandomization -/

/-- **Targeted HSGs from deterministic refutation**: wrapping a single-witness refuter `R` into a
singleton list (filtering to length `p(|x|)`) yields a targeted hitting-set generator. -/
theorem targetedHSGExists_of_singleWitnessRefuterExists
    (hRef : SingleWitnessRefuterExists) : TargetedHSGExists := by
  intro p V hV
  obtain ⟨R, hR_poly, hR_hit⟩ := hRef p V hV
  refine ⟨fun x => if (R x).length == p.eval x.length then [R x] else [], by polytime,
    fun x r hr => ?_, fun x hx => ?_⟩
  · dsimp only at hr
    split_ifs at hr with hlen
    · simpa only [List.mem_singleton.1 hr] using beq_iff_eq.1 hlen
    · simp at hr
  · obtain ⟨hlen, htrue⟩ := hR_hit x hx
    exact ⟨R x, by simp [hlen], htrue⟩

/-- **One-sided derandomization from targeted HSGs**: if targeted hitting-set generators exist,
then `PromiseRP encBits ⊆ PromiseP encBits`. -/
theorem PromiseRP_subset_PromiseP_of_targetedHSGExists
    (hHSG : TargetedHSGExists) : PromiseRP encBits ⊆ PromiseP encBits := by
  intro Q hQ
  obtain ⟨p, V, hV, hsol⟩ := mem_PromiseRP_iff.1 hQ
  obtain ⟨H, hH_poly, hH_len, hH_hit⟩ := hHSG p V hV
  refine mem_PromiseP_iff.2 ⟨fun x => (H x).any fun r => V (x, r),
    ComputableInPolyTime.anyWithInput hH_poly hV,
    fun x hx => List.any_eq_true.2 (hH_hit x ((hsol x).1 hx)),
    fun x hx => List.any_eq_false.2 fun r hr => by
      simp [hsol.exists_certificate.2 x hx r (hH_len x r hr)]⟩

/-! ### `TargetedHSGExists → PromiseBPP ⊆ PromiseP` via two-round Lautemann shifts -/

/-- Total polynomial-time decoder for framed pairs of bitstrings. -/
private def pairBitsDecoder : Decoder (encProd encBits encBits) :=
  Decoder.bits.pair Decoder.bits

/-- The inner Lautemann shift-refutation verifier: given an encoded pair `(x, s)` (representing an
instance `x` and `q(|x|)` shift vectors of `p'(|x|)` bits packed into `s`) and a candidate seed
`r`, test whether every shifted seed `r ⊕ s_i` causes `V'` to reject. -/
private def lautemannInnerVerifier (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (ur : List Bool × List Bool) : Bool :=
  let xs := pairBitsDecoder.decode ur.1
  let m := p'.eval xs.1.length
  let k := q.eval xs.1.length
  !(List.range k).any fun i =>
    V' (xs.1, List.zipWith Bool.xor (BitString.listRow m 0 ur.2) (BitString.listRow m i xs.2))

private theorem computableInPolyTime_lautemannInnerVerifier (q p' : Polynomial ℕ)
    {V' : List Bool × List Bool → Bool}
    (hV' : ComputableInPolyTime V' (encProd encBits encBits) encBool) :
    ComputableInPolyTime (lautemannInnerVerifier q p' V') (encProd encBits encBits) encBool := by
  have := pairBitsDecoder.computableInPolyTime
  polytime [lautemannInnerVerifier]

private theorem lautemannInnerVerifier_eq_true_iff (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (x s r : List Bool) :
    lautemannInnerVerifier q p' V' (encProd encBits encBits (x, s), r) = true ↔
      ∀ i : Fin (q.eval x.length),
        V' (x, List.ofFn (BitString.ofList (p'.eval x.length) r +
          BitString.block (BitString.ofList (q.eval x.length * p'.eval x.length) s) i)) =
            false := by
  simp only [lautemannInnerVerifier, pairBitsDecoder.decode_enc, Bool.not_eq_true',
    List.any_eq_false, List.mem_range, Bool.not_eq_true, Fin.forall_iff]
  refine forall₂_congr fun i hi => ?_
  rw [BitString.listRow_zero, BitString.listRow_eq_ofFn (count := q.eval x.length) _ ⟨i, hi⟩,
    ← BitString.ofFn_add]

private theorem acceptCount_lautemannInnerVerifier (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (x s : List Bool) {L : ℕ}
    (hL : p'.eval x.length ≤ L) :
    acceptCount (lautemannInnerVerifier q p' V') (encProd encBits encBits (x, s)) L =
      2 ^ (L - p'.eval x.length) *
        (Finset.univ.filter fun r : BitString (p'.eval x.length) =>
          ∀ i : Fin (q.eval x.length),
            V' (x, List.ofFn (r +
              BitString.block (BitString.ofList (q.eval x.length * p'.eval x.length) s) i)) =
              false).card := by
  set m := p'.eval x.length
  set k := q.eval x.length
  set shifts := BitString.block (BitString.ofList (k * m) s)
  rw [acceptCount,
    Finset.filter_congr (q := fun r : BitString L =>
      ∀ i : Fin k, V' (x, List.ofFn (BitString.ofList m ((List.ofFn r).take m) + shifts i)) = false)
      fun r _ => by simpa only [BitString.ofList_take] using
        lautemannInnerVerifier_eq_true_iff q p' V' x s (List.ofFn r),
    BitString.card_filter_take hL
      (fun w => ∀ i : Fin k, V' (x, List.ofFn (BitString.ofList m w + shifts i)) = false)]
  exact congrArg (2 ^ (L - m) * Finset.card ·)
    (Finset.filter_congr fun r _ => by simp only [BitString.ofList_ofFn])

private theorem lautemann_yes_acceptCount_ge (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (H₁ : List Bool → List (List Bool))
    (x : List Bool) (hm_lt : p'.eval x.length < q.eval x.length * q.eval x.length)
    (hS_err : 2 ^ q.eval x.length *
      (Finset.univ.filter fun r : BitString (p'.eval x.length) =>
        V' (x, List.ofFn r) = false).card ≤ 2 ^ p'.eval x.length) :
    let W := lautemannInnerVerifier q p' V'
    let U (xs : List Bool × List Bool) : Bool :=
      !(H₁ (encProd encBits encBits xs)).any fun r => W (encProd encBits encBits xs, r)
    2 ^ (q * p').eval x.length ≤ 2 * acceptCount U x ((q * p').eval x.length) := by
  intro W U
  set m := p'.eval x.length
  set k := q.eval x.length
  set S_err : Finset (BitString m) := Finset.univ.filter fun r => V' (x, List.ofFn r) = false
  have hbad := BitString.two_mul_card_filter_exists_forall_add_mem_le S_err hS_err hm_lt
  rw [← Finset.card_equiv BitString.blocksEquiv
    (s := Finset.univ.filter fun s : BitString (k * m) =>
      ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err)
    fun s => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.blocksEquiv_apply]] at hbad
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString (k * m))))
    (fun s => ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err)
  rw [Finset.card_univ, BitString.card] at hsum
  have hgood_le : (Finset.univ.filter fun s : BitString (k * m) =>
      ¬ ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err).card ≤
      acceptCount U x (k * m) :=
    Finset.card_le_card fun s hs => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_forall, U,
        Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hs ⊢
      intro r _
      by_contra hW
      obtain ⟨i, hi⟩ := hs (BitString.ofList m r)
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa only [BitString.ofList_ofFn] using
          (lautemannInnerVerifier_eq_true_iff q p' V' x (List.ofFn s) r).1
            (Bool.eq_true_of_not_eq_false hW) i⟩)
  rw [Polynomial.eval_mul]
  change 2 ^ (k * m) ≤ 2 * acceptCount U x (k * m)
  omega

private theorem lautemann_no_inner_acceptCount_ge (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (x s : List Bool)
    (hS_bad : 2 ^ q.eval x.length *
      (Finset.univ.filter fun r : BitString (p'.eval x.length) =>
        V' (x, List.ofFn r) = true).card ≤ 2 ^ p'.eval x.length) :
    let u := encProd encBits encBits (x, s)
    2 ^ p'.eval u.length ≤
      2 * acceptCount (lautemannInnerVerifier q p' V') u (p'.eval u.length) := by
  intro u
  set m := p'.eval x.length
  set k := q.eval x.length
  set L := p'.eval u.length
  have hm_le_L : m ≤ L := Polynomial.eval_mono p' (by
    simpa only [u, encBits_apply] using length_le_encProd_left encBits encBits (x, s))
  set S_bad : Finset (BitString m) := Finset.univ.filter fun r => V' (x, List.ofFn r) = true
  have h2k : 2 * k ≤ 2 ^ k := by
    cases k with
    | zero => omega
    | succ n => exact (pow_succ' 2 n).symm ▸ Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
  have hcover := BitString.two_mul_card_filter_exists_add_mem_le S_bad hS_bad h2k
    (BitString.block (BitString.ofList (k * m) s))
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString m)))
    (fun r => ∃ i : Fin k, r + BitString.block (BitString.ofList (k * m) s) i ∈ S_bad)
  rw [Finset.card_univ, BitString.card] at hsum
  rw [acceptCount_lautemannInnerVerifier q p' V' x s hm_le_L,
    show 2 ^ L = 2 ^ (L - m) * 2 ^ m by rw [← pow_add, Nat.sub_add_cancel hm_le_L],
    Nat.mul_left_comm, ← Finset.filter_congr (p := fun r : BitString m =>
      ¬ ∃ i : Fin k, r + BitString.block (BitString.ofList (k * m) s) i ∈ S_bad)
      fun r _ => by
        simp only [not_exists, S_bad, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_true]
        rfl]
  exact Nat.mul_le_mul_left (2 ^ (L - m)) (by omega)

/-- **Full `PromiseBPP` derandomization from targeted HSGs** ([AndreevClementiRolim1998],
[ChenTellWilliams2023]; via Lautemann's shift-covering argument [Lautemann1983], [AroraBarak09]):
if targeted hitting-set generators exist, then `PromiseBPP encBits ⊆ PromiseP encBits`. -/
theorem PromiseBPP_subset_PromiseP_of_targetedHSGExists
    (hHSG : TargetedHSGExists) : PromiseBPP encBits ⊆ PromiseP encBits := by
  intro Q hQ
  obtain ⟨p₀, V₀, hV₀, hQ₀⟩ := mem_PromiseBPP_iff.1 hQ
  let q : Polynomial ℕ := 12 * p₀ + 1
  let p' : Polynomial ℕ := 12 * q * p₀
  let V' := Complexity.repeatMajority encBits (6 * q) p₀ V₀
  have hQ' := hQ₀.repeatMajority q
  let W := lautemannInnerVerifier q p' V'
  have hW_poly := computableInPolyTime_lautemannInnerVerifier q p'
    (computableInPolyTime_repeatMajority hV₀ (6 * q) p₀)
  obtain ⟨H₁, hH₁_poly, _, hH₁_hit⟩ := hHSG p' W hW_poly
  let U (xs : List Bool × List Bool) : Bool :=
    !(H₁ (encProd encBits encBits xs)).any fun r => W (encProd encBits encBits xs, r)
  have : ComputableInPolyTime (fun xs : List Bool × List Bool => encProd encBits encBits xs)
      (encProd encBits encBits) encBits := .of_eq fun _ => rfl
  have hU_poly : ComputableInPolyTime U (encProd encBits encBits) encBool := by polytime
  obtain ⟨H₂, hH₂_poly, _, hH₂_hit⟩ := hHSG (q * p') U hU_poly
  refine mem_PromiseP_iff.2 ⟨fun x => (H₂ x).any fun s => U (x, s),
    ComputableInPolyTime.anyWithInput hH₂_poly hU_poly,
    fun x hx => List.any_eq_true.2 (hH₂_hit x (lautemann_yes_acceptCount_ge q p' V' H₁ x
      (by simp only [p', q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
            Polynomial.eval_one]; nlinarith) ((hQ' x).1 hx))),
    fun x hx => List.any_eq_false.2 fun s _ => by
      simpa only [U, Bool.not_eq_true, Bool.not_eq_false', List.any_eq_true] using
        hH₁_hit (encProd encBits encBits (x, s))
          (lautemann_no_inner_acceptCount_ge q p' V' x s ((hQ' x).2 hx))⟩

/-! ### Main 3-way equivalence and `BPP = P` corollary -/

/-- **Chen–Tell–Williams three-way equivalence** [ChenTellWilliams2023]: on standard bitstrings
`encBits`, full `PromiseBPP` derandomization (`PromiseBPP encBits ⊆ PromiseP encBits`), existence
of targeted hitting-set generators (`TargetedHSGExists`), and existence of deterministic
single-witness refuters (`SingleWitnessRefuterExists`) are all equivalent. -/
theorem PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation :
    (PromiseBPP encBits ⊆ PromiseP encBits ↔ TargetedHSGExists) ∧
      (TargetedHSGExists ↔ SingleWitnessRefuterExists) :=
  ⟨⟨fun h => targetedHSGExists_of_singleWitnessRefuterExists
      (singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP h),
    PromiseBPP_subset_PromiseP_of_targetedHSGExists⟩,
   ⟨fun h => singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP
      (PromiseBPP_subset_PromiseP_of_targetedHSGExists h),
    targetedHSGExists_of_singleWitnessRefuterExists⟩⟩

/-- **`BPP = P` from targeted HSGs**: if targeted hitting-set generators exist, then
`BPP encBits = P encBits`. -/
theorem BPP_eq_P_of_targetedHSGExists (hHSG : TargetedHSGExists) :
    BPP encBits = P encBits :=
  Set.Subset.antisymm (fun _ hA => ofSet_mem_PromiseP.1
    (PromiseBPP_subset_PromiseP_of_targetedHSGExists hHSG (ofSet_mem_PromiseBPP.2 hA)))
    P_subset_BPP

/-! ### Infinitely-often (`i.o.`) targeted hitting-set generators -/

/-- A deterministic polynomial-time generator `H` is an **infinitely-often targeted hitting-set
generator** for a verifier `V` with coin-length polynomial `p` when `H x` always outputs strings of
length `p(|x|)` and, for infinitely many input lengths `N`, hits `V (x, ·)` on every length-`N`
input `x` whose acceptance density is at least `1 / 2`. -/
@[expose]
def IsFrequentlyTargetedHSG (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (H : List Bool → List (List Bool)) : Prop :=
  ComputableInPolyTime H encBits (encList encBits) ∧
    (∀ x, ∀ r ∈ H x, r.length = p.eval x.length) ∧
    ∃ᶠ N : ℕ in atTop, ∀ x : List Bool, x.length = N →
      2 ^ p.eval x.length ≤ 2 * acceptCount V x (p.eval x.length) →
        ∃ r ∈ H x, V (x, r) = true

/-- Every targeted hitting-set generator is in particular an infinitely-often targeted
hitting-set generator. -/
theorem IsTargetedHSG.isFrequentlyTargetedHSG {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {H : List Bool → List (List Bool)}
    (hH : IsTargetedHSG p V H) : IsFrequentlyTargetedHSG p V H :=
  ⟨hH.1, hH.2.1, (Filter.Eventually.of_forall fun _ x _ hx => hH.2.2 x hx).frequently⟩

/-- **Infinitely-often targeted hitting-set generators exist** for every polynomial-time verifier on
standard bitstrings `encBits`. -/
@[expose]
def FrequentlyTargetedHSGExists : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComputableInPolyTime V (encProd encBits encBits) encBool →
      ∃ H, IsFrequentlyTargetedHSG p V H

/-- **Per-verifier infinitely-often `PromiseRP` derandomization**: if `V` is a polynomial-time
one-sided-error solver for `Q` with coin-length polynomial `p`, `H` is an infinitely-often targeted
hitting-set generator for `(p, V)`, and `Q.yes ∪ Q.no` is nonempty at all sufficiently large input
lengths (`hinh`), then `Q` lies in slice-inhabited `i.o.-PromiseP`
(`Q ∈ InfinitelyOftenPromise encBits (P encBits)`). -/
theorem mem_InfinitelyOftenPromise_P_of_solvesWithOneSidedError_isFrequentlyTargetedHSG
    {Q : PromiseProblem (List Bool)} {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {H : List Bool → List (List Bool)}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hQ : Q.SolvesWithOneSidedError encBits p V)
    (hH : IsFrequentlyTargetedHSG p V H)
    (hinh : ∀ᶠ N : ℕ in atTop, ∃ x : List Bool, (x ∈ Q.yes ∨ x ∈ Q.no) ∧ x.length = N) :
    Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  obtain ⟨hH_poly, hH_len, hH_freq⟩ := hH
  refine ⟨{x | ((H x).any fun r => V (x, r)) = true},
    ⟨_, ComputableInPolyTime.anyWithInput hH_poly hV, fun _ => Iff.rfl⟩,
    (hH_freq.and_eventually hinh).mono fun N ⟨hN, hN_inh⟩ =>
      ⟨hN_inh, fun x hx =>
        ⟨fun hxy => List.any_eq_true.2 (hN x hx ((hQ x).1 hxy)),
         fun hxn => by
           simp only [Set.mem_ofPred_eq, Bool.not_eq_true, List.any_eq_false]
           exact fun r hr => hQ.exists_certificate.2 x hxn r (hH_len x r hr)⟩⟩⟩

/-- **Infinitely-often `PromiseRP` derandomization from infinitely-often targeted HSGs**: if every
polynomial-time verifier admits an infinitely-often targeted hitting-set generator, then every
`Q ∈ PromiseRP encBits` whose promise domain is eventually slice-inhabited lies in
`InfinitelyOftenPromise encBits (P encBits)`. -/
theorem mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG
    (hHSG : FrequentlyTargetedHSGExists)
    {Q : PromiseProblem (List Bool)} (hQ : Q ∈ PromiseRP encBits)
    (hinh : ∀ᶠ N : ℕ in atTop, ∃ x : List Bool, (x ∈ Q.yes ∨ x ∈ Q.no) ∧ x.length = N) :
    Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  obtain ⟨p, V, hV, hsol⟩ := mem_PromiseRP_iff.1 hQ
  obtain ⟨H, hH⟩ := hHSG p V hV
  exact mem_InfinitelyOftenPromise_P_of_solvesWithOneSidedError_isFrequentlyTargetedHSG
    hV hsol hH hinh

/-- **Infinitely-often `RP ⊆ i.o.-P` on canonical bitstrings (`encBits`)** from infinitely-often
targeted hitting-set generators: discharges slice nonemptiness unconditionally via
`List.replicate N false`. -/
theorem RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG
    (hHSG : FrequentlyTargetedHSGExists)
    {A : Set (List Bool)} (hA : A ∈ RP encBits) :
    A ∈ InfinitelyOften encBits (P encBits) :=
  ofSet_mem_InfinitelyOftenPromise.1 <|
    mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG hHSG (ofSet_mem_PromiseRP.2 hA)
      (Eventually.of_forall fun N =>
        ⟨List.replicate N false, Classical.em _, List.length_replicate⟩)

end Cslib.Complexity
