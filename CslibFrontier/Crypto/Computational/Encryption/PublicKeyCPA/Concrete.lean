/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Foundations.Data.BitString.ListParity
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PrefixLocality
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Computational.Encryption.Deterministic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Deterministic CPA-Oracle Attacks and Input-Reading Step Separation

Complements `CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean` with:

1. **`1`-query deterministic CPA-oracle breaks ([BonehShoup2023], Section 11.3.1, pp. 438–439):**
   `detCPAOracleAdversary m₀ m₁` makes `0` queries in `choose` and `1` encryption-oracle query in
   `guess` (truncating the reply via `List.take (ct.length + 1)` so `guess` remains uniform
   strict oracle-PPT even without an efficiency assumption on `encrypt`). By bridging
   `cpaOracleGameOn` to `PKE.detAdversary`
   (`CslibFrontier/Crypto/Computational/Encryption/Deterministic.lean`),
   it achieves exact advantage `1` whenever `m₀ n` encrypts deterministically and its ciphertext
   support is disjoint from `m₁ n`'s under supported keys, refuting `WordINDCPAOracleOn` without
   requiring `encrypt` to be `IsPPTOn` or `PKE.Correct`.
2. **`(3 * n + 1)`-step input-reading eavesdropper vs. `1`-query oracle separation (`parityMask`,
   `#4088`, `#5285`, original library construction):** defines the `1`-bit-correct scheme
   `(parityMaskKeyGen, parityMaskEncrypt, parityMaskDecrypt)` masking `msg.headD false` with the
   parity of a uniform `(n + 1)`-bit public key `pk` (correct on `1`-bit messages `[b]`, not on
   arbitrary `List Bool` plaintexts).
   - Because `encProd encUnary encBits (n, pk)` has encoded length `3 * n + 2`, any eavesdropping
     `WordAdversary` whose `choose` stage halts in at most `3 * n + 1` steps on every
     `(n + 1)`-bit `pk` cannot inspect the last bit of `pk` and obtains exact `gameOn` advantage
     `0` against every `pk`-independent admissibility predicate `valid`
     (`advantage_gameOn_parityMask_eq_zero_of_steps_le`), regardless of how `guess` behaves.
     Because `|(encChoiceOut encBits c)| ≥ 3`, `ComputesInTimeOn.length_le` makes this bound
     vacuous at `n = 0` (`3 > 1`); at `n = 1, 2`, `3 * n + 1 ∈ {4, 7}` is already non-vacuous for
     equal/empty choices such as `⟨⟨[], []⟩, []⟩` (encoded length `3`, halting in `4` steps),
     whereas distinct equal-length challenge pairs (`m₀.length = m₁.length ≥ 1`, hence
     `|(encChoiceOut encBits c)| ≥ 9`) require `n ≥ 3` (`10 ≤ 3 * n + 1`).
   - Conversely, `detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])` runs `choose` in
     constant `10` steps (`0` queries, satisfying `10 ≤ 3 * n + 1` for `n ≥ 3`) and makes `1`
     oracle query in `guess`, achieving equal-length `cpaOracleGameOn` advantage `1` at every `n`
     and refuting `WordINDCPAOracle`. This is an input-reading step separation: no
     `(3 * n + 2)`-step eavesdropper upper bound is proved, and `detCPAOracleAdversary.guess` is
     certified `IsOraclePPTOn` rather than bounded by `3 * n + 1` steps.

## Main definitions

* `Cslib.Crypto.Encryption.detCPAOracleAdversary`: `1`-query universal word CPA-oracle attacker
  against deterministic encryption.
* `Cslib.Crypto.Encryption.parityMaskKeyGen`, `Cslib.Crypto.Encryption.parityMaskEncrypt`,
  `Cslib.Crypto.Encryption.parityMaskDecrypt`: original `1`-bit-correct PKE scheme separating
  `≤ (3 * n + 1)`-step `choose` eavesdroppers (`= 0`) from `10`-step `choose`, `1`-query
  CPA-oracle attackers (`= 1`).

## Main results

* `Cslib.Crypto.Encryption.isQueryBounded_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.isPPT_detCPAOracleAdversary`: query-count (`0` / `1`) and uniform strict
  oracle-PPT certificates for `detCPAOracleAdversary`.
* `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.not_wordINDCPAOracleOn_of_deterministic`: exact advantage-`1` attack and
  asymptotic `WordINDCPAOracleOn` refutation without an `encrypt` efficiency premise.
* `Cslib.Crypto.Encryption.parityMask_correct`,
  `Cslib.Crypto.Encryption.isPPTOn_parityMaskKeyGen`,
  `Cslib.Crypto.Encryption.isPPTOn_parityMaskEncrypt`: `1`-bit correctness and uniform strict-PPT
  certificates for `parityMask`.
* `Cslib.Crypto.Encryption.advantage_gameOn_parityMask_eq_zero_of_steps_le`,
  `Cslib.Crypto.Encryption.computesOracleInTimeOn_detCPAOracle_choose`,
  `Cslib.Crypto.Encryption.advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary`,
  `Cslib.Crypto.Encryption.not_wordINDCPAOracle_parityMask`: `(3 * n + 1)`-step input-reading
  eavesdropper `= 0` bound, constant-step `choose` realization, equal-length `cpaOracleGameOn`
  advantage `1`, and asymptotic `WordINDCPAOracle` refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.3.1 (pp. 438–439) for the deterministic-PKE impossibility attack (`parityMask` and the
  `≤ (3 * n + 1)`-step separation are original library infrastructure).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM Turing.MultiTapePTM
open scoped NNReal

/-! ### 1. `1`-Query Deterministic Word CPA-Oracle Break -/

/-- Universal `1`-query word-level deterministic-PKE oracle attacker: `choose` outputs
`(m₀ n, m₁ n, [])` with `0` queries, and `guess` queries `m₀ n` (`1` query), truncating the
oracle reply to `ct.length + 1` bits, and returns `ct != c₀`
([BonehShoup2023], Section 11.3.1, pp. 438–439). -/
def detCPAOracleAdversary (m₀ m₁ : ℕ → List Bool) : WordCPAAdversary where
  choose n _ := pure { msg₀ := m₀ n, msg₁ := m₁ n, state := [] }
  guess n _ ct := do
    let c₀ ← List.take (ct.length + 1) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), m₀ n)
    return ct != c₀

/-- `detCPAOracleAdversary` uses `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_detCPAOracleAdversary (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (pk st ct : List Bool) :
    ((detCPAOracleAdversary m₀ m₁).choose n pk).IsQueryBounded 0 ∧
      ((detCPAOracleAdversary m₀ m₁).guess n st ct).IsQueryBounded 1 :=
  ⟨.pure _ 0, ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => .pure _ 0⟩

/-- `detCPAOracleAdversary m₀ m₁` is uniform strict oracle PPT whenever `m₀` and `m₁` are
computable in polynomial time from the unary security parameter. -/
theorem isPPT_detCPAOracleAdversary {m₀ m₁ : ℕ → List Bool}
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits) :
    (detCPAOracleAdversary m₀ m₁).IsPPT where
  choose := by realize_ppt [detCPAOracleAdversary]
  guess := by realize_ppt [detCPAOracleAdversary, encGuessInput]

private theorem eval_cpaOracleGameOn_detCPAOracleAdversary_eq_cpaExperiment
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (bit : Bool) (n : ℕ) :
    ProbComp.eval
        (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) bit n) =
      ProbComp.eval ((PKE.mk (keyGen n) (encrypt n) (fun _ _ => none)).cpaExperiment
        (valid n)
        ((PKE.mk (keyGen n) (encrypt n) (fun _ _ => none)).detAdversary (m₀ n) (m₁ n)) bit) := by
  have hbeq (ct c₀ : List Bool) : (ct != List.take (ct.length + 1) c₀) = (ct != c₀) := by
    have := List.take_length_succ_beq ct c₀
    grind [bne]
  simp only [cpaOracleGameOn, detCPAOracleAdversary, PKE.cpaExperiment, lrExperiment,
    PKE.detAdversary, runWithEncryption_eq_run, ProbOracleComp.simulate_pure,
    ProbOracleComp.run_pure, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind, MessagePair.select,
    Bool.cond_eq_ite, hbeq, map_eq_pure_bind, bind_assoc, pure_bind]

/-- `detCPAOracleAdversary m₀ m₁` achieves `cpaOracleGameOn` advantage `1` at `n` with `1`
oracle query when `(m₀ n, m₁ n)` is admissible, `encrypt n keys.1 (m₀ n)` is deterministic on
supported key pairs, and the ciphertext supports of `m₀ n` and `m₁ n` are disjoint. -/
theorem advantage_cpaOracleGameOn_detCPAOracleAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (m₀ m₁ : ℕ → List Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c)
    (hne : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    Game.advantage
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) false n))
        (ProbComp.eval
          (cpaOracleGameOn valid keyGen encrypt (detCPAOracleAdversary m₀ m₁) true n)) = 1 := by
  rw [Game.advantage,
    eval_cpaOracleGameOn_detCPAOracleAdversary_eq_cpaExperiment valid keyGen encrypt m₀ m₁ false n,
    eval_cpaOracleGameOn_detCPAOracleAdversary_eq_cpaExperiment valid keyGen encrypt m₀ m₁ true n]
  exact PKE.advantage_cpaExperiment_detAdversary _ (valid n) hvalid hdet hne

/-- No scheme whose `m₀ n` encryption is eventually deterministic with admissible `(m₀ n, m₁ n)` and
disjoint `(m₀ n, m₁ n)` ciphertext supports can satisfy `WordINDCPAOracleOn` (even without an
`IsPPTOn` efficiency certificate for `encrypt`). -/
theorem not_wordINDCPAOracleOn_of_deterministic
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    {m₀ m₁ : ℕ → List Bool} (n₀ : ℕ)
    (hm₀ : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁ : ComputableInPolyTime m₁ encUnary encBits)
    (hvalid : ∀ n, n₀ ≤ n →
      ∀ keys ∈ (ProbComp.eval (keyGen n)).support, valid n keys.1 (m₀ n) (m₁ n) = true)
    (hdet : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∃ c, ProbComp.eval (encrypt n keys.1 (m₀ n)) = PMF.pure c)
    (hne : ∀ n, n₀ ≤ n → ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ c₁ ∈ (ProbComp.eval (encrypt n keys.1 (m₁ n))).support,
        c₁ ∉ (ProbComp.eval (encrypt n keys.1 (m₀ n))).support) :
    ¬ WordINDCPAOracleOn valid keyGen encrypt := fun hsec =>
  not_negligible_const one_ne_zero <|
    negligible_of_eventually_le (hsec _ (isPPT_detCPAOracleAdversary hm₀ hm₁)) <|
      Filter.eventually_atTop.mpr ⟨n₀, fun n hn =>
        (advantage_cpaOracleGameOn_detCPAOracleAdversary valid keyGen encrypt m₀ m₁ n
          (hvalid n hn) (hdet n hn) (hne n hn)).ge⟩

/-!
### 2. `(3 * n + 1)`-Step Input-Reading Eavesdropper vs. `1`-Query Oracle Separation (`parityMask`)
-/

/-- Original key generator sampling a uniform `(n + 1)`-bit public key (copied to the secret
key). -/
@[expose] noncomputable def parityMaskKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let pk ← BitString.sampleList (n + 1)
  return (pk, pk)

/-- Original `1`-bit-message word encryption emitting the single-bit masked ciphertext
`[msg.headD false ^^ BitString.wordParity pk]`. -/
@[expose] def parityMaskEncrypt (_ : ℕ) (pk msg : List Bool) : ProbComp (List Bool) :=
  pure [msg.headD false ^^ BitString.wordParity pk]

/-- Decryption matching `parityMaskEncrypt` on `1`-bit messages `[b]`. -/
@[expose] def parityMaskDecrypt (_ : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if ct.length == 1 then some [ct.headD false ^^ BitString.wordParity sk] else none

/-- `parityMask` decrypts every ciphertext produced on any `1`-bit plaintext `[b]` under every
supported key pair. -/
theorem parityMask_correct (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (parityMaskKeyGen n)).support) (b : Bool)
    (ct : List Bool) (hct : ct ∈ (ProbComp.eval (parityMaskEncrypt n keys.1 [b])).support) :
    parityMaskDecrypt n keys.2 ct = some [b] := by
  supp_cases hkeys [parityMaskKeyGen]
  supp_cases hct [parityMaskEncrypt]
  simp [parityMaskDecrypt]

/-- `parityMaskKeyGen` is uniform strict PPT. -/
theorem isPPTOn_parityMaskKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) parityMaskKeyGen := by
  unfold parityMaskKeyGen
  realize_ppt

/-- `parityMaskEncrypt` is uniform strict PPT on `encEncryptInput`. -/
theorem isPPTOn_parityMaskEncrypt :
    IsPPTOn encEncryptInput encBits (fun p => parityMaskEncrypt p.1 p.2.1 p.2.2) := by
  have hpar : ComputableInPolyTime (fun pk => BitString.wordParity pk) encBits encBool := by
    simpa only [BitString.wordParity, List.foldr_eq_foldl] using
      (by polytime : ComputableInPolyTime (fun pk : List Bool => pk.foldl Bool.xor false)
        encBits encBool)
  realize_ppt [parityMaskEncrypt]

private theorem parityMask_encrypt_det (n : ℕ) (keys : List Bool × List Bool) :
    ∃ c, ProbComp.eval (parityMaskEncrypt n keys.1 [false]) = PMF.pure c :=
  ⟨[false ^^ BitString.wordParity keys.1], by simp [parityMaskEncrypt]⟩

private theorem parityMask_encrypt_disjoint (n : ℕ) (keys : List Bool × List Bool) :
    ∀ c₁ ∈ (ProbComp.eval (parityMaskEncrypt n keys.1 [true])).support,
      c₁ ∉ (ProbComp.eval (parityMaskEncrypt n keys.1 [false])).support := by
  simp [parityMaskEncrypt]

private theorem choose_parityMask_snoc_eq
    (A : WordAdversary) {t : ℕ × List Bool → ℕ} {n : ℕ}
    (hcomp : ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1)
    {pre : List Bool} (hpre : pre.length = n) (b : Bool) :
    ProbComp.eval (A.choose n (pre ++ [b])) =
      ProbComp.eval (A.choose n (pre ++ [false])) := by
  obtain ⟨_, _, _, machine, hm⟩ := hcomp
  refine Probability.PMF.map_injective (EmbeddingLike.injective (encChoiceOut encBits)) ?_
  rw [(hm (n, pre ++ [b])).1, (hm (n, pre ++ [false])).1,
    ← machine.eval_runClosed_eq_of_halted _ (hle _ (by simp [hpre])) (hm (n, pre ++ [b])).2,
    ← machine.eval_runClosed_eq_of_halted _ (hle _ (by simp [hpre])) (hm (n, pre ++ [false])).2,
    ← machine.runClosed_take _ (encProd encUnary encBits (n, pre ++ [b])),
    ← machine.runClosed_take _ (encProd encUnary encBits (n, pre ++ [false]))]
  simp only [encProd_apply, encBits_apply, List.take_append, length_delimit, encUnary_apply,
    List.length_replicate, show 3 * n + 1 - (2 * n + 1) = n by omega, List.take_left' hpre]

/-- Any eavesdropping `WordAdversary` whose `choose` runs in at most `3 * n + 1` steps on
`(n + 1)`-bit public keys (encoded length of `(1ⁿ, pk)` is `3 * n + 2`) achieves exact `gameOn`
advantage `0` against `parityMaskEncrypt` under any `pk`-independent `valid`, regardless of how
`A.guess` behaves. Vacuous at `n = 0` (`3 > 1` by `ComputesInTimeOn.length_le`); at `n = 1, 2`,
non-vacuous for equal/empty choices (`|(encChoiceOut encBits ⟨⟨[], []⟩, []⟩)| = 3`, halting in `4`
steps), while distinct equal-length pairs (`|encChoiceOut| ≥ 9`) require `n ≥ 3`. -/
theorem advantage_gameOn_parityMask_eq_zero_of_steps_le
    (valid : ℕ → List Bool → List Bool → Bool) (A : WordAdversary) {t : ℕ × List Bool → ℕ}
    (n : ℕ)
    (hcomp : ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1) :
    Game.advantage
        (ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A false n))
        (ProbComp.eval (gameOn (fun n _ m₀ m₁ => valid n m₀ m₁)
          parityMaskKeyGen parityMaskEncrypt A true n)) = 0 := by
  refine Eq.trans (congrArg (Game.advantage _) ?_) (Game.advantage_self _)
  have hpar (pre : List Bool) (b : Bool) :
      BitString.wordParity (pre ++ [b]) = (BitString.wordParity pre ^^ b) := by
    simp [BitString.wordParity_eq_sum, Bool.add_eq_xor]
  simp only [gameOn, parityMaskKeyGen, parityMaskEncrypt, BitString.eval_sampleList,
    BitString.uniformList_snoc, apply_ite ProbComp.eval, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun pre hpre => ?_
  simp_rw [choose_parityMask_snoc_eq A hcomp hle
    (BitString.length_of_mem_support_uniformList hpre), hpar]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool), PMF.bind_comm (PMF.uniformOfFintype Bool)]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : valid n choice.msg₀ choice.msg₁ = true
  · simp only [hv, ↓reduceIte]
    relabel_uniform (fun b : Bool => b ^^ (choice.msg₀.headD false ^^ choice.msg₁.headD false))
      with b
    cases choice.msg₀.headD false <;> cases choice.msg₁.headD false <;>
      cases BitString.wordParity pre <;> cases b <;> rfl
  · simp [hv]

/-- `detCPAOracleAdversary (fun _ => w₀) (fun _ => w₁).choose` halts in constant
`(encChoiceOut encBits ⟨⟨w₀, w₁⟩, []⟩).length + 1` steps (`10` for `[false], [true]`, satisfying
`10 ≤ 3 * n + 1` for `n ≥ 3`) with `0` queries. -/
theorem computesOracleInTimeOn_detCPAOracle_choose (w₀ w₁ : List Bool) :
    ComputesOracleInTimeOn (encProd encUnary encBits) (encChoiceOut encBits)
      (fun _ => (encChoiceOut encBits ⟨⟨w₀, w₁⟩, []⟩).length + 1)
      (fun p => (detCPAOracleAdversary (fun _ => w₀) (fun _ => w₁)).choose p.1 p.2) :=
  (Internal.NativeCompiler.const (encProd encUnary encBits) (encChoiceOut encBits)
    ⟨⟨w₀, w₁⟩, []⟩).computableInTimeAndSpace.computesOracleInTimeOn

/-- `detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])` breaks `parityMaskEncrypt` in
equal-length `cpaOracleGameOn` with exact advantage `1` at every `n` (`10`-step `choose` and `1`
oracle query in `guess`). -/
theorem advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary (n : ℕ) :
    Game.advantage
        (ProbComp.eval (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt
          (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) false n))
        (ProbComp.eval (cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          parityMaskKeyGen parityMaskEncrypt
          (detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) true n)) = 1 :=
  advantage_cpaOracleGameOn_detCPAOracleAdversary (fun _ _ m₀ m₁ => m₀.length == m₁.length)
    parityMaskKeyGen parityMaskEncrypt (fun _ => [false]) (fun _ => [true]) n
    (fun _ _ => rfl) (fun keys _ => parityMask_encrypt_det n keys)
    fun keys _ => parityMask_encrypt_disjoint n keys

/-- Asymptotic refutation: `(parityMaskKeyGen, parityMaskEncrypt)` is not `WordINDCPAOracle`. -/
theorem not_wordINDCPAOracle_parityMask :
    ¬ WordINDCPAOracle parityMaskKeyGen parityMaskEncrypt :=
  not_wordINDCPAOracleOn_of_deterministic _ _ _ 0
    (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
    (fun _ _ _ _ => rfl) (fun n _ keys _ => parityMask_encrypt_det n keys)
    fun n _ keys _ => parityMask_encrypt_disjoint n keys

end Cslib.Crypto.Encryption
