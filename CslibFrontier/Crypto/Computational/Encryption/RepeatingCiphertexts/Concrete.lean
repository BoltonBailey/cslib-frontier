/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# Query-Only Concrete Security, Key-Length Barrier, and Attacks for Repeating Ciphertexts

Query-only (information-theoretic) concrete transfers, Shannon key-length barriers, and
deterministic collision attacks complementing
`CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts` ([BonehShoup2023], Section 5.8,
Exercise 5.12, printed p. 211):

* **Query-only `Game.WithinQueries` transfer**
  (`succProbability_repeatCiphertextGame_eq_zero_of_le_one`,
  `repeatCiphertextGame_withinQueries_of_cpa`):
  for `q ≤ 1`, `repeatCiphertextGame` logs at most one ciphertext and therefore succeeds with
  probability `0` unconditionally (even at `n = 0`). For `2 ≤ q`, `Game.WithinQueries` CPA
  indistinguishability at advantage bound `ε n q` yields `Game.SuccWithin` security in
  `repeatCiphertextGame` with error `if 1 ≤ n then 2 * ε n q else 1` (at `n = 0`, `|M| = 1`, so
  any two `0`-bit queries collide trivially with probability `1` while CPA advantage is `0`).
  Because `Game.WithinQueries` bounds only oracle query count without charging running time or
  machine description size, this transfer is **not** a computational concrete version of Exercise
  5.12; uniform strict oracle-PPT computational security lives in
  `INDCPA.negligible_repeatCiphertextGame`, and finite-control oracle concrete predicates are
  tracked under `#5285`.
* **Shannon key-length barrier** (`cpaKeyEnumDist`, `withinQueries_cpaKeyEnumDist`,
  `cpaKeyEnum_advantage_ge`, `cpa_withinQueries_shortKey_collapse`,
  `exists_keyLen_cpa_withinQueries_collapse`):
  under `Game.WithinQueries`, exhaustive key search over candidate keys forces large CPA advantage
  once the query budget exceeds the key length:
  * for every `SymmetricCipher` whose supported keys at parameter `n` have length `keyLen ≤ n`
    (every standard `n`-bit-key cipher) and every non-trivial query budget `2 ≤ q`, a `2`-query
    key-enumeration distinguisher forces `1 - 1 / 2 ^ n ≤ ε n q`, so `1 ≤ 2 * ε n q` for every
    `1 ≤ n` and `3 / 2 ≤ 2 * ε n q` for every `2 ≤ n`;
  * unconditionally for every `SymmetricCipher`, `E.keyGen_ppt` yields a polynomially bounded
    key-length cap `K : ℕ → ℕ` such that for every `n` and query budget `q` with
    `K n + 3 ≤ n * q` (which automatically entails `1 ≤ n`), key enumeration forces `3 / 4 ≤ ε n q`
    and `3 / 2 ≤ 2 * ε n q`.
  Consequently, the non-trivial (`< 1`) multi-query (`2 ≤ q`) regime of
  `repeatCiphertextGame_withinQueries_of_cpa` is strictly the information-theoretic long-key regime
  (`1 ≤ n`, `2 ≤ q`, and `n * q < K n + 3`, requiring `keyLen > n`).
* **Deterministic repeated-ciphertext attack** (`twoZeroRepeatAdversary`,
  `isQueryBounded_twoZeroRepeatAdversary`, `isOraclePPT_twoZeroRepeatAdversary`,
  `succProbability_repeatCiphertextGame_twoZeroRepeatAdversary`,
  `le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat`): any cipher with deterministic
  encryption on `0^n` loses `repeatCiphertextGame` with probability `1` to a 2-query oracle-PPT
  adversary and suffers CPA advantage at least `1 / 2` for `1 ≤ n` against the 2-query wrapper
  `repeatToCPAAdversary ctBound twoZeroRepeatAdversary`.

## Main definitions

* `Cslib.Crypto.SymmetricCipher.cpaKeyEnumDist`: time-unbounded `t n`-query Shannon key-enumeration
  CPA distinguisher over a finite candidate key set `keys n`.
* `Cslib.Crypto.SymmetricCipher.twoZeroRepeatAdversary`: two-query uniform strict oracle-PPT
  repeated-ciphertext adversary querying `0^n` twice.

## Main results

* `Cslib.Crypto.SymmetricCipher.succProbability_repeatCiphertextGame_eq_zero_of_le_one`,
  `Cslib.Crypto.SymmetricCipher.repeatCiphertextGame_withinQueries_of_cpa`: unconditional `0` bound
  at `q ≤ 1` and query-only concrete repeated-ciphertext bound from `Game.WithinQueries` CPA
  security.
* `Cslib.Crypto.SymmetricCipher.withinQueries_cpaKeyEnumDist`,
  `Cslib.Crypto.SymmetricCipher.cpaKeyEnum_advantage_ge`,
  `Cslib.Crypto.SymmetricCipher.cpa_withinQueries_shortKey_collapse`,
  `Cslib.Crypto.SymmetricCipher.exists_keyLen_cpa_withinQueries_collapse`: Shannon key-length
  lower bounds on `Game.WithinQueries` IND-CPA security for short-key and general
  `SymmetricCipher` instances.
* `Cslib.Crypto.SymmetricCipher.isQueryBounded_twoZeroRepeatAdversary`,
  `Cslib.Crypto.SymmetricCipher.isOraclePPT_twoZeroRepeatAdversary`,
  `Cslib.Crypto.SymmetricCipher.succProbability_repeatCiphertextGame_twoZeroRepeatAdversary`,
  `Cslib.Crypto.SymmetricCipher.le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat`:
  deterministic-encryption collision and CPA advantage lower bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 5.8, Exercise 5.12 (printed p. 211) for the underlying
  repeated-ciphertext reduction; the query-only transfer, Shannon key-length barriers, and
  deterministic collision attacks here are original.
-/

public section

namespace Cslib.Crypto.SymmetricCipher

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section QueryBoundedReduction

private theorem length_log_le_of_isQueryBounded {α : Type} (E : SymmetricCipher) (n : ℕ)
    (k : List Bool) {p : FunctionOracleComp Unit α} {q : ℕ} (hq : p.IsQueryBounded q)
    (seen : List (List Bool)) (out : α × List (List Bool))
    (hout : out ∈ (ProbOracleComp.runWith
      (fun req s => ProbComp.eval (E.ciEncryptionOracle n k req s)) p seen).support) :
    out.2.length ≤ seen.length + q := by
  have h := hq.run_interpret_invariant
    (fun req s => ProbComp.eval (E.ciEncryptionOracle n k req s))
    (fun rem s => s.length + rem ≤ seen.length + q)
    (fun _ _ hr => by omega)
    (fun rem req s hs ans s' hstep => by
      unfold ciEncryptionOracle at hstep
      split_ifs at hstep
      · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hstep
        obtain ⟨ct, -, hmk⟩ := hstep
        cases hmk
        simp only [List.length_cons]
        omega
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
        cases hstep
        omega)
    le_rfl out.1 out.2 (ProbOracleComp.runWith_eq_run_interpret _ p seen ▸ hout)
  omega

/-- Any adversary making at most `1` encryption oracle query logs at most one ciphertext and
therefore wins `repeatCiphertextGame` with probability `0` (even at `n = 0`). -/
theorem succProbability_repeatCiphertextGame_eq_zero_of_le_one {α : Type} (E : SymmetricCipher)
    (A : ℕ → List Bool → FunctionOracleComp Unit α) {n q : ℕ}
    (hq : (A n []).IsQueryBounded q) (hq1 : q ≤ 1) :
    Game.succProbability (E.repeatCiphertextGame A n) = 0 := by
  have hpure : E.repeatCiphertextGame A n = PMF.pure false := by
    simp only [repeatCiphertextGame, ProbOracleComp.eval_runState]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun out hout => ?_
    have hlen : out.2.length ≤ 1 := by
      have h := length_log_le_of_isQueryBounded E n k hq [] out hout
      simp only [List.length_nil, zero_add] at h
      omega
    have hnodup : out.2.Nodup := by
      rcases hlog : out.2 with _ | ⟨_, _ | _⟩
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · rw [hlog] at hlen
        simp at hlen
    rw [decide_eq_true hnodup]
    rfl
  rw [hpure]
  simp [Game.succProbability]

/-- **Query-only / information-theoretic** concrete repeated-ciphertext bound from
`Game.WithinQueries` CPA indistinguishability (not a computational concrete version of
[BonehShoup2023], Exercise 5.12; uniform strict oracle-PPT computational security lives in
`INDCPA.negligible_repeatCiphertextGame`, and finite-control oracle concrete predicates are tracked
under `#5285`).

For `q ≤ 1`, collision probability is `0` unconditionally. For `2 ≤ q`, `Game.WithinQueries` leaves
running time and description size unbounded, so exhaustive key search collapses `2 * ε n q ≥ 1`
for every short-key cipher (`keyLen ≤ n`, `cpa_withinQueries_shortKey_collapse`) and
unconditionally for every `SymmetricCipher` once `K n + 3 ≤ n * q`
(`exists_keyLen_cpa_withinQueries_collapse`). The non-trivial (`< 1`) multi-query regime is
therefore strictly the information-theoretic long-key regime (`1 ≤ n`, `2 ≤ q`, `n * q < K n + 3`).
-/
theorem repeatCiphertextGame_withinQueries_of_cpa {α : Type} (E : SymmetricCipher)
    {ε : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      Game.WithinQueries ε) :
    Game.SuccWithin (E.repeatCiphertextGame (α := α)) Game.WithinQueries
      (fun n q => if q ≤ 1 then 0 else if 1 ≤ n then 2 * ε n q else 1) := by
  obtain ⟨ctBound, _, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q A hq
  dsimp only
  split_ifs with hq1 hn
  · rw [succProbability_repeatCiphertextGame_eq_zero_of_le_one E A hq hq1]
  · have hq' : Game.WithinQueries n q (repeatToCPAAdversary ctBound A) :=
      isQueryBounded_repeatToCPAAdversary ctBound [] hq
    exact (succProbability_repeatCiphertextGame_le_two_mul_advantage E ctBound A hn
      (hct n)).trans (mul_le_mul_of_nonneg_left (hcpa n q _ hq') (by positivity))
  · exact Game.succProbability_le_one _

end QueryBoundedReduction

section ShannonKeyLengthBarrier

private noncomputable def queryLeftMessages (n : ℕ) :
    List (BitString n) → FunctionOracleComp Unit (List (List Bool))
  | [] => pure []
  | m :: ms => do
      let ct ← ProbOracleComp.query
        ((), encProd encBits encBits (List.ofFn m, List.replicate n false))
      let cts ← queryLeftMessages n ms
      return ct :: cts

private theorem isQueryBounded_queryLeftMessages (n : ℕ) (ms : List (BitString n)) :
    (queryLeftMessages n ms).IsQueryBounded ms.length := by
  induction ms with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons m ms ih =>
    unfold queryLeftMessages
    exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      ih.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (by simp only [List.length_cons]; omega)

/-- Time-unbounded `t n`-query Shannon key-enumeration CPA distinguisher over a finite candidate
key set `keys n`: draws `t n` uniform `n`-bit plaintexts `ms`, queries `(ms i, 0^n)` for each `i`,
and checks whether some key in `keys n` decrypts every returned ciphertext back to `ms i`. -/
noncomputable def cpaKeyEnumDist (E : SymmetricCipher)
    (keys : ℕ → Finset (List Bool)) (t : ℕ → ℕ) : OracleDistinguisher :=
  fun n _ => do
    let ms ← ProbOracleComp.sample (ProbComp.uniform (Fin (t n) → BitString n))
    let cts ← queryLeftMessages n (List.ofFn ms)
    return decide (cts.length = t n ∧
      ∃ k ∈ keys n, ∀ i : Fin (t n),
        E.decrypt n k (cts.getD i.val []) = some (List.ofFn (ms i)))

/-- `cpaKeyEnumDist E keys t` satisfies `Game.WithinQueries n q` whenever `t n ≤ q`. -/
theorem withinQueries_cpaKeyEnumDist (E : SymmetricCipher)
    (keys : ℕ → Finset (List Bool)) (t : ℕ → ℕ) {n q : ℕ} (hq : t n ≤ q) :
    Game.WithinQueries n q (cpaKeyEnumDist E keys t) := by
  change (cpaKeyEnumDist E keys t n []).IsQueryBounded q
  unfold cpaKeyEnumDist
  refine ProbOracleComp.isCostBounded_sample_bind fun ms => ?_
  exact ((isQueryBounded_queryLeftMessages n (List.ofFn ms)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp [hq])

private theorem support_evalWith_queryLeftMessages_false (E : SymmetricCipher) {n : ℕ}
    {k : List Bool} (hk : k ∈ (ProbComp.eval (E.keyGen n)).support) (ms : List (BitString n))
    {cts : List (List Bool)}
    (hcts : cts ∈ (OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun q =>
        ProbComp.eval (symmetricCPAReplyOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n))
          E.encrypt n k false q))
      (queryLeftMessages n ms)).support) :
    cts.length = ms.length ∧
      ∀ i : ℕ, (hi : i < ms.length) →
        E.decrypt n k (cts.getD i []) = some (List.ofFn ms[i]) := by
  induction ms generalizing cts with
  | nil =>
    simp only [queryLeftMessages, runWith_norm, pmf_norm, PMF.mem_support_pure_iff] at hcts
    subst hcts
    exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons m ms ih =>
    simp only [queryLeftMessages, runWith_norm, pmf_norm, symmetricCPAReplyOn_encProd,
      List.length_ofFn, List.length_replicate, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Bool.false_eq_true, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcts
    obtain ⟨ct, hct, cts', hcts', rfl⟩ := hcts
    obtain ⟨hlen, hdec⟩ := ih hcts'
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => simpa using E.decrypt_encrypt n k hk (List.ofFn m) List.length_ofFn ct hct
    | succ j => simpa using hdec j (Nat.lt_of_succ_lt_succ hi)

private noncomputable def replicateZeroEncrypt (E : SymmetricCipher) (n : ℕ) (k : List Bool) :
    ℕ → PMF (List (List Bool))
  | 0 => PMF.pure []
  | m + 1 =>
    (ProbComp.eval (E.encrypt n k (List.replicate n false))).bind fun ct =>
      (replicateZeroEncrypt E n k m).map fun cts => ct :: cts

private theorem evalWith_queryLeftMessages_true (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (ms : List (BitString n)) :
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle fun q =>
        ProbComp.eval (symmetricCPAReplyOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n))
          E.encrypt n k true q))
      (queryLeftMessages n ms) =
      replicateZeroEncrypt E n k ms.length := by
  induction ms with
  | nil => simp [queryLeftMessages, replicateZeroEncrypt, runWith_norm]
  | cons m ms ih =>
    simp only [queryLeftMessages, replicateZeroEncrypt, List.length_cons, runWith_norm, pmf_norm,
      symmetricCPAReplyOn_encProd, List.length_ofFn, List.length_replicate, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, ih]
    rfl

private theorem eval_cpaGame_false_cpaKeyEnumDist (E : SymmetricCipher)
    (keys : ℕ → Finset (List Bool)) (t : ℕ → ℕ) {n : ℕ}
    (hkeys : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k ∈ keys n) :
    ProbComp.eval (E.cpaGame (cpaKeyEnumDist E keys t) false n) = PMF.pure true := by
  simp only [cpaGame, symmetricCPAGameOn, cpaKeyEnumDist, runWith_norm, pmf_norm,
    ProbComp.eval_uniform]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun ms _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun cts hcts => ?_
  obtain ⟨hlen, hdec⟩ := support_evalWith_queryLeftMessages_false E hk (List.ofFn ms) hcts
  have hex : cts.length = t n ∧ ∃ k' ∈ keys n, ∀ i : Fin (t n),
      E.decrypt n k' (cts.getD i.val []) = some (List.ofFn (ms i)) := by
    refine ⟨by simpa using hlen, k, hkeys k hk, fun i => ?_⟩
    have hi : i.val < (List.ofFn ms).length := by simp
    simpa [List.getElem_ofFn] using hdec i.val hi
  rw [decide_eq_true hex]

private theorem eval_cpaGame_true_cpaKeyEnumDist_true_le (E : SymmetricCipher)
    (keys : ℕ → Finset (List Bool)) (t : ℕ → ℕ) (n : ℕ) :
    ProbComp.eval (E.cpaGame (cpaKeyEnumDist E keys t) true n) true ≤
      ((keys n).card : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (n * t n)) := by
  classical
  simp only [cpaGame, symmetricCPAGameOn, cpaKeyEnumDist, runWith_norm, pmf_norm,
    ProbComp.eval_uniform, evalWith_queryLeftMessages_true, List.length_ofFn]
  refine PMF.bind_apply_le_on_support _ fun k _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun cts _ => ?_
  rw [Probability.PMF.bind_pure_decide_apply_true, Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard : Fintype.card (Fin (t n) → BitString n) = 2 ^ (n * t n) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, ← pow_mul]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv]
  let S : Finset (Fin (t n) → BitString n) :=
    (keys n).image fun kb =>
      fun i : Fin (t n) => BitString.ofList n ((E.decrypt n kb (cts.getD i.val [])).getD [])
  gcongr
  refine Nat.cast_le.mpr
    ((Finset.card_le_card (t := S) fun ms hms => ?_).trans Finset.card_image_le)
  obtain ⟨-, kb, hkb, hmatch⟩ := (Finset.mem_filter.mp hms).2
  refine Finset.mem_image.mpr ⟨kb, hkb, funext fun i => ?_⟩
  rw [hmatch i]
  simp [BitString.ofList_ofFn]

/-- Whenever every supported key of `E.keyGen n` lies in the finite set `keys n`, the `t n`-query
Shannon key-enumeration distinguisher `cpaKeyEnumDist E keys t` achieves CPA advantage at least
`1 - (keys n).card / 2 ^ (n * t n)`. -/
theorem cpaKeyEnum_advantage_ge (E : SymmetricCipher) (keys : ℕ → Finset (List Bool)) (t : ℕ → ℕ)
    {n : ℕ} (hkeys : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k ∈ keys n) :
    1 - ((keys n).card : ℝ≥0) / (2 : ℝ≥0) ^ (n * t n) ≤
      Game.advantage
        (ProbComp.eval (E.cpaGame (cpaKeyEnumDist E keys t) false n))
        (ProbComp.eval (E.cpaGame (cpaKeyEnumDist E keys t) true n)) := by
  refine Game.tsub_le_advantage_of_le
    (by simp [eval_cpaGame_false_cpaKeyEnumDist E keys t hkeys, Game.succProbability]) ?_
  rw [Game.succProbability_le_iff_apply_true_le]
  simpa only [ENNReal.coe_div (pow_ne_zero _ (by norm_num : (2 : ℝ≥0) ≠ 0)),
    ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    eval_cpaGame_true_cpaKeyEnumDist_true_le E keys t n

/-- **Short-key `2`-query collapse:** under `Game.WithinQueries`, for every `SymmetricCipher` `E`
whose supported keys at parameter `n` have length `keyLen ≤ n` and every non-trivial query budget
`2 ≤ q`, `2`-query key enumeration forces `1 - 1 / 2 ^ n ≤ ε n q`, hence `1 ≤ 2 * ε n q` for every
`1 ≤ n` and `(3 : ℝ≥0) / 2 ≤ 2 * ε n q` for every `2 ≤ n`. -/
theorem cpa_withinQueries_shortKey_collapse (E : SymmetricCipher) (keyLen : ℕ)
    {ε : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      Game.WithinQueries ε)
    {n q : ℕ}
    (hkey : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k.length = keyLen)
    (hlen : keyLen ≤ n) (hq : 2 ≤ q) :
    1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ ε n q ∧
      (1 ≤ n → (1 : ℝ≥0) ≤ 2 * ε n q) ∧
      (2 ≤ n → (3 : ℝ≥0) / 2 ≤ 2 * ε n q) := by
  let keys : ℕ → Finset (List Bool) := fun _ => BitString.wordsOfLength keyLen
  have hmem : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k ∈ keys n := fun k hk =>
    BitString.mem_wordsOfLength.mpr (hkey k hk)
  have hcard : ((keys n).card : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
    exact_mod_cast (BitString.card_wordsOfLength keyLen).le.trans
      (Nat.pow_le_pow_right (by norm_num) hlen)
  have hdiv : ((keys n).card : ℝ≥0) / (2 : ℝ≥0) ^ (n * 2) ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    rw [mul_two, pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right hcard zero_le
  have hadv : 1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ ε n q :=
    (tsub_le_tsub_left hdiv 1).trans <|
      (cpaKeyEnum_advantage_ge E keys (fun _ => 2) hmem).trans <|
        hcpa n q _ (withinQueries_cpaKeyEnumDist E keys (fun _ => 2) hq)
  have hscale (k : ℕ) (hk : k ≤ n) : 2 * (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ k) ≤ 2 * ε n q := by
    have hpow : (2 : ℝ≥0) ^ k ≤ (2 : ℝ≥0) ^ n := pow_le_pow_right₀ (by norm_num) hk
    have hdivk : (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ k :=
      one_div_le_one_div_of_le (by positivity) hpow
    exact mul_le_mul_of_nonneg_left ((tsub_le_tsub_left hdivk 1).trans hadv) zero_le
  refine ⟨hadv, fun hn1 => ?_, fun hn2 => ?_⟩
  · have h1 : (1 : ℝ≥0) = 2 * (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ 1) := by
      rw [pow_one, ← (eq_tsub_of_add_eq (by norm_num) : (1 : ℝ≥0) / 2 = 1 - 1 / 2)]
      norm_num
    exact h1.trans_le (hscale 1 hn1)
  · have h2 : (3 : ℝ≥0) / 2 = 2 * (1 - (1 : ℝ≥0) / (2 : ℝ≥0) ^ 2) := by
      rw [show (2 : ℝ≥0) ^ 2 = 4 by norm_num,
        ← (eq_tsub_of_add_eq (by norm_num) : (3 : ℝ≥0) / 4 = 1 - 1 / 4)]
      norm_num
    exact h2.trans_le (hscale 2 hn2)

/-- **Unconditional Shannon key-length barrier for every `SymmetricCipher`:** with no assumption on
key length, `E.keyGen_ppt` yields a polynomially bounded key-length cap `K : ℕ → ℕ` such that for
every `n` and every query budget `q` with `K n + 3 ≤ n * q` (which implies `1 ≤ n`), key
enumeration forces `(3 : ℝ≥0) / 4 ≤ ε n q` and `(3 : ℝ≥0) / 2 ≤ 2 * ε n q` (strictly exceeding
`1`). -/
theorem exists_keyLen_cpa_withinQueries_collapse (E : SymmetricCipher) {ε : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (E.cpaGame B false n))
      (fun B n => ProbComp.eval (E.cpaGame B true n))
      Game.WithinQueries ε) :
    ∃ K : ℕ → ℕ, PolynomiallyBounded K ∧
      ∀ {n q : ℕ}, K n + 3 ≤ n * q →
        (3 : ℝ≥0) / 4 ≤ ε n q ∧ (3 : ℝ≥0) / 2 ≤ 2 * ε n q := by
  obtain ⟨c, d, hlen⟩ := E.keyGen_ppt.length_le
  let K : ℕ → ℕ := fun m => c * (m + 1) ^ d
  refine ⟨K, PolynomiallyBounded.of_forall_le c d fun _ => le_rfl, fun {n q} hqmul => ?_⟩
  let keys : ℕ → Finset (List Bool) := fun m => BitString.shortWords (K m)
  have hmem : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, k ∈ keys n := fun k hk =>
    BitString.mem_shortWords.mpr (by simpa [encUnary_apply, encBits_apply] using hlen n k hk)
  have hcard : ((keys n).card : ℝ≥0) ≤ (2 : ℝ≥0) ^ (K n + 1) := by
    exact_mod_cast (BitString.card_shortWords_lt (K n)).le
  have hdiv : ((keys n).card : ℝ≥0) / (2 : ℝ≥0) ^ (n * q) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc ((keys n).card : ℝ≥0) * 4
        ≤ (2 : ℝ≥0) ^ (K n + 1) * (2 : ℝ≥0) ^ 2 := by
          simpa only [show (4 : ℝ≥0) = 2 ^ 2 by norm_num] using
            mul_le_mul_of_nonneg_right hcard zero_le
      _ = (2 : ℝ≥0) ^ (K n + 3) := by rw [← pow_add]
      _ ≤ (2 : ℝ≥0) ^ (n * q) := pow_le_pow_right₀ (by norm_num) hqmul
  have hε : (3 : ℝ≥0) / 4 ≤ ε n q := by
    have h34 : (3 : ℝ≥0) / 4 ≤ 1 - ((keys n).card : ℝ≥0) / (2 : ℝ≥0) ^ (n * q) :=
      (eq_tsub_of_add_eq (by norm_num) : (3 : ℝ≥0) / 4 = 1 - 1 / 4) ▸ tsub_le_tsub_left hdiv 1
    exact h34.trans <|
      (cpaKeyEnum_advantage_ge E keys (fun _ => q) hmem).trans <|
        hcpa n q _ (withinQueries_cpaKeyEnumDist E keys (fun _ => q) le_rfl)
  refine ⟨hε, ?_⟩
  calc (3 : ℝ≥0) / 2 = 2 * ((3 : ℝ≥0) / 4) := by norm_num
    _ ≤ 2 * ε n q := mul_le_mul_of_nonneg_left hε zero_le

end ShannonKeyLengthBarrier

section DeterministicAttackAndCPAbound

/-- Two-query adaptive adversary for `repeatCiphertextGame` that queries the encryption oracle twice
on the all-zero `n`-bit string `0^n` and outputs `()`. -/
@[expose] def twoZeroRepeatAdversary : ℕ → List Bool → FunctionOracleComp Unit Unit :=
  fun n _ => do
    let _ ← List.take 0 <$> ProbOracleComp.query ((), List.replicate n false)
    let _ ← List.take 0 <$> ProbOracleComp.query ((), List.replicate n false)
    pure ()

/-- `twoZeroRepeatAdversary n aux` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_twoZeroRepeatAdversary (n : ℕ) (aux : List Bool) :
    (twoZeroRepeatAdversary n aux).IsQueryBounded 2 := by
  unfold twoZeroRepeatAdversary
  refine ProbOracleComp.isCostBounded_query_map_bind fun _ => ?_
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure () 0

/-- `twoZeroRepeatAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_twoZeroRepeatAdversary :
    IsOraclePPT (encFinEnum Unit) twoZeroRepeatAdversary := by
  unfold twoZeroRepeatAdversary
  ppt

private theorem eval_repeatCiphertextGame_twoZeroRepeatAdversary (E : SymmetricCipher) (n : ℕ)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    E.repeatCiphertextGame twoZeroRepeatAdversary n = PMF.pure true := by
  simp only [repeatCiphertextGame, twoZeroRepeatAdversary, ProbOracleComp.eval_runState,
    runWith_norm, pmf_norm]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  obtain ⟨c, hc⟩ := hdet k hk
  simp [ciEncryptionOracle, hc, pmf_norm]

/-- Exact winning probability `1` for `twoZeroRepeatAdversary` on any cipher whose encryption of
`0^n` is deterministic at security parameter `n`. -/
theorem succProbability_repeatCiphertextGame_twoZeroRepeatAdversary (E : SymmetricCipher) (n : ℕ)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    Game.succProbability (E.repeatCiphertextGame twoZeroRepeatAdversary n) = 1 := by
  rw [eval_repeatCiphertextGame_twoZeroRepeatAdversary E n hdet]
  simp [Game.succProbability]

/-- Quantitative CPA advantage lower bound
`1 / 2 ≤ CPAadv[repeatToCPAAdversary ctBound twoZeroRepeatAdversary, E](n)` whenever `1 ≤ n`,
`ctBound n` bounds ciphertext lengths, and `E.encrypt n k (0^n)` is deterministic for every
supported key. Together with `isQueryBounded_repeatToCPAAdversary` and
`isQueryBounded_twoZeroRepeatAdversary`, this gives concrete 2-query `Game.IndistinguishableWithin`
CPA refutations via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat
    (E : SymmetricCipher) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hct : E.CiphertextLengthLE n (ctBound n))
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (repeatToCPAAdversary ctBound twoZeroRepeatAdversary) false n))
        (ProbComp.eval
          (E.cpaGame (repeatToCPAAdversary ctBound twoZeroRepeatAdversary) true n)) := by
  have hle := succProbability_repeatCiphertextGame_le_two_mul_advantage
    E ctBound twoZeroRepeatAdversary hn hct
  rw [succProbability_repeatCiphertextGame_twoZeroRepeatAdversary E n hdet] at hle
  exact (div_le_iff₀' (by norm_num : (0 : ℝ≥0) < 2)).mpr hle

end DeterministicAttackAndCPAbound

end Cslib.Crypto.SymmetricCipher
