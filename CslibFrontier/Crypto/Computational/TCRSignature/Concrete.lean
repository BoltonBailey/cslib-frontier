/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.TCRSignature.ManyTime
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security of target collision-resistant hash-and-sign signatures

Provides conditional resource-indexed (`Game.SuccWithin`) concrete transfer steps and explicit
1-query forgery attacks over `CslibFrontier.Crypto.Computational.TCRSignature` and
`CslibFrontier.Crypto.Computational.TCRSignature.ManyTime`.

## Cost models and scope

* **Conditional transfer steps (`..._of_reduction`, `#4088`, `#5285`):** Both `..._of_reduction`
  theorems below are **conditional concrete transfer steps**, not self-contained concrete security
  statements of [BonehShoup2023], Theorem 13.2: each takes explicit machine realizations and
  caller-supplied admissibility assumptions (`hTarget`) mapping the constructed reductions into
  `(SigWithin, TcrWithin)` rather than deriving concrete machine runtimes and encoded program
  sizes. Asymptotic uniform strict-PPT certificates reside in the base modules. Subject to `#5285`,
  do not instantiate `Within` predicates with asymptotic `IsPPT` / `IsOraclePPT` or with
  unbounded-control predicates (such as `Game.WithinUnboundedControlTime` / `ComputesInTime`,
  which omit control-state count, work-tape count, and transition-table size); computational
  instantiations must restrict encoded machine/circuit descriptions.
* **Collision-reuse forgery attacks:** `pairReuseIndexedForger` and
  `WordSignatureScheme.fixedPairForger` are explicit 1-query strict oracle-PPT forgers querying
  `m₀` and replaying the signature on `m₁`. For every `S : SignatureScheme` and
  `H : KeyedHashFamily`, both succeed with probability at least the fresh-key collision probability
  `keyedHashCollisionProb H n m₀ m₁`.
* **Fixed-hash-key attack (`fixedKeyHashSign`, scope note):** `fixedKeyHashSign` places a single
  hash key `k` in `pk` rather than sampling a fresh key per signature. `fixedKeyTargetedForger`
  breaks `fixedKeyHashSign S targetedPairHashFamily` with probability `1` at every `n : ℕ` by
  reading `k` from `pk`, querying `k`, and forging on `flipHeadBit k` (both `n`-bit messages for
  `1 ≤ n`, and `[]` vs. `[true]` at `n = 0`). This is **not** claimed as a fixed-key vs. fresh-key
  separation on unrestricted `WordSignatureScheme` inputs `List Bool`: `targetedPairHashFamily` is
  only TCR on fixed-length `n`-bit inputs (for unrestricted `List Bool`, `[]` and `[false]` collide
  under every key `k` of every length `n`, so fresh-key `TCRSignature.wordScheme S
  targetedPairHashFamily` is also broken with probability `1` by
  `WordSignatureScheme.fixedPairForger replyBound [] [false]`).
* **Negated refutations:** Combine the success-probability lower bounds/equalities below with the
  generic `Game.SuccWithin.not_of_lt` lemma in `CslibFrontier/Crypto/Game/Concrete.lean`.

## Main definitions

* `Cslib.Crypto.TCRSignature.pairReuseIndexedForger`: 1-query strict oracle-PPT indexed forger
  replaying a signature from `m₀` onto `m₁`.
* `Cslib.Crypto.TCRSignature.keyedHashCollisionProb`: fresh-key collision probability of `H.eval n`
  on `(m₀, m₁)` under uniform `H.keyLen n`-bit keys.
* `Cslib.Crypto.TCRSignature.targetedPairHashFamily`: `KeyedHashFamily` packaging
  `targetedPairHash` (`keyLen = digestLen = id`; TCR only on `n`-bit inputs, not unrestricted
  `List Bool`).
* `Cslib.Crypto.TCRSignature.fixedKeyDecoder`: total decoder for `(n, otKey, hashKey)` words shared
  by `fixedKeyHashSign` and `fixedKeyTargetedForger`.
* `Cslib.Crypto.TCRSignature.fixedKeyHashSign`: naive hash-and-sign `WordSignatureScheme` placing
  the hash key `k` inside `pk`.
* `Cslib.Crypto.TCRSignature.fixedKeyTargetedForger`: 1-query strict oracle-PPT forger breaking
  `fixedKeyHashSign S targetedPairHashFamily` by querying `k` and forging on `flipHeadBit k`.

## Main results

* `Cslib.Crypto.TCRSignature.succWithin_indexedEufCmaGame_tcrSignature_of_reduction`: conditional
  additive concrete EUF-CMA transfer step for `TCRSignature.scheme` (`#4088`, `#5285`).
* `Cslib.Crypto.TCRSignature.succWithin_wordScheme_eufCmaGame_of_reduction`: conditional concrete
  EUF-CMA transfer step for `TCRSignature.wordScheme` adapted from the proof structure of
  [BonehShoup2023], Theorem 13.2 (`#4088`, `#5285`).
* `Cslib.Crypto.TCRSignature.isQueryBounded_pairReuseIndexedForger`,
  `Cslib.Crypto.TCRSignature.isOraclePPT_pairReuseIndexedForger`,
  `Cslib.Crypto.TCRSignature.succProbability_indexedEufCmaGame_pairReuse_ge`: query bound, PPT
  certificate, and collision-probability forgery lower bound for `pairReuseIndexedForger`.
* `Cslib.Crypto.TCRSignature.succProbability_wordScheme_eufCmaGame_pairReuse_ge`:
  collision-probability forgery lower bound for `WordSignatureScheme.fixedPairForger` against
  `TCRSignature.wordScheme`.
* `Cslib.Crypto.TCRSignature.isQueryBounded_fixedKeyTargetedForger`,
  `Cslib.Crypto.TCRSignature.isOraclePPT_fixedKeyTargetedForger`,
  `Cslib.Crypto.TCRSignature.succProbability_fixedKeyHashSign_targetedPairHash_eq_one`: query
  bound, PPT certificate, and exact probability-`1` forgery attack on
  `fixedKeyHashSign S targetedPairHashFamily` for every `n : ℕ`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.2.1 (construction `(13.2)` on p. 533 and Theorem 13.2 on p. 534).
-/

public section

namespace Cslib.Crypto

open Probability ProbComp _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapePTM
  _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace TCRSignature

/-! ### Conditional concrete `Game.SuccWithin` transfers (`..._of_reduction`) -/

/-- **Conditional concrete transfer step (not a self-contained concrete reduction; `#4088`,
`#5285`)**: transfers `Game.SuccWithin` bounds `(SigWithin, εS)` on `S.eufOneTimeGame` and
`(TcrWithin, εH)` on `H`'s `targetCollisionGame` to `(TCRSignature.scheme S H).indexedEufCmaGame`,
yielding the additive bound `εS (otsParam H n) (mapSig n r) + εH n (mapTcr n r)`. Assumes explicit
machine realizations and caller-supplied `hTarget` admission premises for `oneTimeForger` and
`tcrAdversary`; computational callers must use `Within` predicates that bound encoded machine
descriptions rather than unbounded-control step predicates or asymptotic `IsPPT`/`IsOraclePPT`. -/
theorem succWithin_indexedEufCmaGame_tcrSignature_of_reduction
    {SigResource TcrResource TargetResource : Type*}
    (S : SignatureScheme) (H : KeyedHashFamily) (sigBound : ℕ → ℕ)
    (hsigBound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {TcrWithin : ℕ → TcrResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → IndexedForger → Prop}
    {εS : ℕ → SigResource → ℝ≥0} {εH : ℕ → TcrResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS)
    (hH : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      TcrWithin εH)
    (mapSig : ℕ → TargetResource → SigResource) (mapTcr : ℕ → TargetResource → TcrResource)
    (hTarget : ∀ n r A, TargetWithin n r A →
      ∃ (k : ℕ) (Control : Type)
        (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ),
        (∀ (input : ℕ × List Bool) (State : Type)
          (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              (encIndexedSignedMessage <$> A input.1 input.2)).run s =
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              (machine.runOracle
                (c * ((encProd encUnary encBits input).length + 1) ^ d)
                (encProd encUnary encBits input))).run s) ∧
        SigWithin (otsParam H n) (mapSig n r) (oneTimeForger H sigBound machine c d) ∧
        TcrWithin n (mapTcr n r) (tcrAdversary S H machine c d)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((TCRSignature.scheme S H).indexedEufCmaGame A n))
      TargetWithin
      (fun n r => εS (otsParam H n) (mapSig n r) + εH n (mapTcr n r)) := by
  intro n r A hw
  obtain ⟨k, Control, machine, c, d, hmachine, hsigW, htcrW⟩ := hTarget n r A hw
  have hle := succProbability_indexedEufCmaGame_le_of_machine S H sigBound hsigBound A
    machine c d hmachine n
  exact hle.trans (add_le_add
    (hS (otsParam H n) (mapSig n r) (oneTimeForger H sigBound machine c d) hsigW)
    (hH n (mapTcr n r) (tcrAdversary S H machine c d) htcrW))

/-- **Conditional concrete transfer step (not the cited self-contained concrete security theorem of
[BonehShoup2023], Theorem 13.2; `#4088`, `#5285`)**: transfers `Game.SuccWithin` bounds
`(SigWithin, εS)` on `S.eufCmaGame` and `(TcrWithin, εH)` on `H`'s `targetCollisionGame` to
`(TCRSignature.wordScheme S H).eufCmaGame`, yielding
`εS (otsParam H n) (mapSig n r) + dyadicSize (fuelUpper H ckg dkg (mapClock n r).1 (mapClock n r).2
n) * εH n (mapTcr n r)`. Assumes explicit machine realizations at clock parameters
`((mapClock n r).1, (mapClock n r).2)` and caller-supplied `hTarget` admission premises for
`manyTimeForger` and `tcrMultiAdversary`; computational callers must use `Within` predicates that
bound encoded machine descriptions rather than unbounded-control step predicates or asymptotic
`IsPPT`/`IsOraclePPT`. -/
theorem succWithin_wordScheme_eufCmaGame_of_reduction
    {SigResource TcrResource TargetResource : Type*}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (ckg dkg : ℕ)
    (hpkBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      pk.length ≤ ckg * (otsParam H n + 1) ^ dkg)
    (sigBound : ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign sk msg)).support, ots.length ≤ sigBound n)
    {SigWithin : ℕ → SigResource → Forger → Prop}
    {TcrWithin : ℕ → TcrResource → TargetCollisionFinder → Prop}
    {TargetWithin : ℕ → TargetResource → Forger → Prop}
    {εS : ℕ → SigResource → ℝ≥0} {εH : ℕ → TcrResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufCmaGame F m)) SigWithin εS)
    (hH : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      TcrWithin εH)
    (mapSig : ℕ → TargetResource → SigResource) (mapTcr : ℕ → TargetResource → TcrResource)
    (mapClock : ℕ → TargetResource → ℕ × ℕ)
    (hTarget : ∀ n r A, TargetWithin n r A →
      ∃ (k : ℕ) (Control : Type)
        (machine : MultiTapePTM k Bool Control Unit),
        (∀ (input : ℕ × List Bool) (State : Type)
          (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              ((encProd encBits encBits) <$> A input.1 input.2)).run s =
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
              (machine.runOracle
                ((mapClock n r).1 * ((encProd encUnary encBits input).length + 1) ^
                  (mapClock n r).2)
                (encProd encUnary encBits input))).run s) ∧
        SigWithin (otsParam H n) (mapSig n r) (manyTimeForger H sigBound A) ∧
        TcrWithin n (mapTcr n r)
          (tcrMultiAdversary S H machine ckg dkg (mapClock n r).1 (mapClock n r).2)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((TCRSignature.wordScheme S H).eufCmaGame A n))
      TargetWithin
      (fun n r => εS (otsParam H n) (mapSig n r) +
        (dyadicSize (fuelUpper H ckg dkg (mapClock n r).1 (mapClock n r).2 n) : ℝ≥0) *
          εH n (mapTcr n r)) := by
  intro n r A hw
  obtain ⟨k, Control, machine, hmachine, hsigW, htcrW⟩ := hTarget n r A hw
  let c := (mapClock n r).1
  let d := (mapClock n r).2
  have hle := succProbability_wordScheme_eufCmaGame_le_of_machine S H ckg dkg hpkBound sigBound
    hsigBound A machine c d hmachine n
  exact hle.trans (add_le_add
    (hS (otsParam H n) (mapSig n r) (manyTimeForger H sigBound A) hsigW)
    (mul_le_mul_of_nonneg_left
      (hH n (mapTcr n r) (tcrMultiAdversary S H machine ckg dkg c d) htcrW) zero_le))

/-! ### Quantitative collision-reuse sharpness attacks (`pairReuse*Forger`) -/

/-- Explicit 1-query indexed forger against `TCRSignature.scheme`: queries `(0, m₀)` and outputs
the signature replayed on `m₁`. -/
@[expose] def pairReuseIndexedForger (m₀ m₁ : List Bool) (replyBound : ℕ → ℕ) : IndexedForger :=
  fun n _ => do
    let sig ← List.take (replyBound n) <$>
      ProbOracleComp.query ((), encProd encUnary encBits (0, m₀))
    return (0, m₁, sig)

/-- `pairReuseIndexedForger` makes at most `1` signing-oracle query on every input `(n, pk)`. -/
theorem isQueryBounded_pairReuseIndexedForger (m₀ m₁ : List Bool) (replyBound : ℕ → ℕ)
    (n : ℕ) (pk : List Bool) :
    (pairReuseIndexedForger m₀ m₁ replyBound n pk).IsQueryBounded 1 :=
  ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- `pairReuseIndexedForger` is uniformly strict oracle PPT whenever `replyBound` is computable in
plain polynomial time on unary `n`. -/
theorem isOraclePPT_pairReuseIndexedForger (m₀ m₁ : List Bool) {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT encIndexedSignedMessage (pairReuseIndexedForger m₀ m₁ replyBound) := by
  ppt [pairReuseIndexedForger]

/-- Quantitative collision probability of `H.eval n` on pair `(m₀, m₁)` under uniform
`H.keyLen n`-bit keys. -/
@[expose]
noncomputable def keyedHashCollisionProb (H : KeyedHashFamily) (n : ℕ) (m₀ m₁ : List Bool) :
    ℝ≥0 :=
  (((BitString.uniformList (H.keyLen n)).bind fun k =>
    PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) true).toNNReal

private theorem pairReuse_hash_bind_le (S : SignatureScheme) (H : KeyedHashFamily)
    (m₀ m₁ : List Bool) (replyBound sigBound : ℕ → ℕ) {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support)
    (hsigBound : ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n) :
    Game.succProbability ((BitString.uniformList (H.keyLen n)).bind fun k =>
        PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) ≤
      Game.succProbability ((BitString.uniformList (H.keyLen n)).bind fun k =>
        (ProbComp.eval (S.sign keys.2 (otsMsg H n k (H.eval n k m₀)))).bind fun ots =>
          PMF.pure
            (verify S H (encProd encUnary encBits (n, keys.1)) 0 m₁
              (List.take (replyBound n) (encProd encBits encBits (k, ots))))) := by
  refine Game.succProbability_bind_mono_on_support _ fun k hk => ?_
  have hkLen : k.length = H.keyLen n := BitString.length_of_mem_support_uniformList hk
  have hmsgLen : (otsMsg H n k (H.eval n k m₀)).length = otsParam H n := length_otsMsg H n k _
  by_cases hcol : H.eval n k m₀ = H.eval n k m₁
  · rw [show PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁)) =
        (ProbComp.eval (S.sign keys.2 (otsMsg H n k (H.eval n k m₀)))).bind
          fun _ => PMF.pure true by simp only [PMF.bind_const, hcol, decide_true]]
    refine Game.succProbability_bind_mono_on_support _ fun ots hots => ?_
    have hotsLen := hsigBound _ hmsgLen ots hots
    have hsigLen : (encProd encBits encBits (k, ots)).length ≤ replyBound n := by enc_len [hkLen]
    have htake : (encProd encBits encBits (k, ots)).take (replyBound n) =
        encProd encBits encBits (k, ots) := List.take_of_length_le hsigLen
    have hv := S.verify_sign (otsParam H n) keys hkeys _ hmsgLen ots hots
    simp only [htake, verify, keyDecoder.decode_enc, sigDecoder.decode_enc,
      beq_self_eq_true, hkLen, ← hcol, hv, Bool.and_self, le_rfl]
  · simp [Game.succProbability, hcol]

private theorem keyedHashCollisionProb_le_bind_keyGen
    (S : SignatureScheme) (H : KeyedHashFamily) (m₀ m₁ : List Bool) (n : ℕ)
    (f : List Bool × List Bool → PMF Bool)
    (hf : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      Game.succProbability ((BitString.uniformList (H.keyLen n)).bind fun k =>
        PMF.pure (decide (H.eval n k m₀ = H.eval n k m₁))) ≤ Game.succProbability (f keys)) :
    keyedHashCollisionProb H n m₀ m₁ ≤
      Game.succProbability ((ProbComp.eval (S.keyGen (otsParam H n))).bind f) := by
  refine (congrArg Game.succProbability
    (PMF.bind_const (ProbComp.eval (S.keyGen (otsParam H n))) _).symm).trans_le
    (Game.succProbability_bind_mono_on_support _ hf)

/-- **Sharpness of TCR in `TCRSignature.scheme`**: for every signature scheme `S` and keyed hash
`H`, whenever `m₀ ≠ m₁` and `replyBound n` covers `(k, ots)` lengths at `n`,
`pairReuseIndexedForger m₀ m₁ replyBound` wins `(TCRSignature.scheme S H).indexedEufCmaGame` with
probability at least `keyedHashCollisionProb H n m₀ m₁`. Combine with `Game.SuccWithin.not_of_lt`
to refute any admitting `(Within, ε)` with `ε n r < keyedHashCollisionProb H n m₀ m₁`. -/
theorem succProbability_indexedEufCmaGame_pairReuse_ge
    (S : SignatureScheme) (H : KeyedHashFamily) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (replyBound sigBound : ℕ → ℕ) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n) :
    keyedHashCollisionProb H n m₀ m₁ ≤
      Game.succProbability
        (ProbComp.eval
          ((TCRSignature.scheme S H).indexedEufCmaGame
            (pairReuseIndexedForger m₀ m₁ replyBound) n)) := by
  have hmem_not : ([(0, m₀)] : List (ℕ × List Bool)).contains (0, m₁) = false := by
    simp [hne.symm]
  simp only [IndexedSignatureScheme.indexedEufCmaGame, scheme_keyGen, scheme_verify, keyGen,
    pairReuseIndexedForger, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure,
    OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.interpret_query, PMF.bind_bind, PMF.pure_bind]
  refine keyedHashCollisionProb_le_bind_keyGen S H m₀ m₁ n _ fun keys hkeys => ?_
  simp only [StateT.run, IndexedSignatureScheme.indexedSigningOracle,
    IndexedSignatureScheme.requestDecoder.decode_enc, scheme_capacity, scheme_sign,
    Nat.zero_lt_one, decide_true, Bool.true_and, List.map_nil, List.not_mem_nil,
    not_false_eq_true, and_self, ↓reduceIte, sign, keyDecoder.decode_enc, hmem_not,
    Bool.not_false, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.bind_bind, PMF.pure_bind]
  exact pairReuse_hash_bind_le S H m₀ m₁ replyBound sigBound hkeys (hsigBound keys hkeys) hreply

/-- **Sharpness of TCR in `TCRSignature.wordScheme`**: for every signature scheme `S` and keyed hash
`H`, whenever `m₀ ≠ m₁` and `replyBound n` covers `(k, ots)` lengths at `n`,
`WordSignatureScheme.fixedPairForger replyBound m₀ m₁` wins
`(TCRSignature.wordScheme S H).eufCmaGame` with probability at least
`keyedHashCollisionProb H n m₀ m₁`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n r < keyedHashCollisionProb H n m₀ m₁`. -/
theorem succProbability_wordScheme_eufCmaGame_pairReuse_ge
    (S : SignatureScheme) (H : KeyedHashFamily) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁)
    (replyBound sigBound : ℕ → ℕ) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support,
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ sigBound n)
    (hreply : 2 * H.keyLen n + 1 + sigBound n ≤ replyBound n) :
    keyedHashCollisionProb H n m₀ m₁ ≤
      Game.succProbability
        (ProbComp.eval
          ((TCRSignature.wordScheme S H).eufCmaGame
            (WordSignatureScheme.fixedPairForger replyBound m₀ m₁) n)) := by
  have hmem_not : ([m₀] : List (List Bool)).contains m₁ = false := by
    simp [hne.symm]
  simp only [WordSignatureScheme.eufCmaGame, wordScheme_keyGen, wordScheme_verify, keyGen,
    WordSignatureScheme.fixedPairForger, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure,
    OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    ProbOracleComp.interpret_query, PMF.bind_bind, PMF.pure_bind]
  refine keyedHashCollisionProb_le_bind_keyGen S H m₀ m₁ n _ fun keys hkeys => ?_
  simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, wordScheme_sign, sign, keyDecoder.decode_enc, ↓reduceIte,
    hmem_not, Bool.not_false, Bool.true_and, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  exact pairReuse_hash_bind_le S H m₀ m₁ replyBound sigBound hkeys (hsigBound keys hkeys) hreply

/-! ### Fixed-key hash-and-sign forgery witness (`fixedKeyHashSign`) -/

/-- Bundle `targetedPairHash` from `TargetCollisionResistant.Concrete` as a `KeyedHashFamily` with
`keyLen := id` and `digestLen := id`. On fixed-length `n`-bit inputs `m.length = n`, it is
unconditionally TCR (`≤ 2 / 2 ^ n`) yet CR-broken (`= 1`) via `(k, flipHeadBit k)`. Note that on
unrestricted `List Bool`, it is **not** TCR because `[]` and `[false]` both truncate to `0^n` and
collide under every key `k` of every length `n`. -/
def targetedPairHashFamily : KeyedHashFamily where
  keyLen := id
  digestLen := id
  eval _ k m := targetedPairHash k m
  keyLen_polyTime := ComputableInPolyTime.id'
  digestLen_polyTime := ComputableInPolyTime.id'
  polyTime := by polytime [targetedPairHash]
  le_digestLen _ := le_rfl
  length_eq _ k m hk := (length_targetedPairHash k m).trans hk

@[simp]
theorem targetedPairHashFamily_keyLen (n : ℕ) : targetedPairHashFamily.keyLen n = n := by rfl

@[simp]
theorem targetedPairHashFamily_digestLen (n : ℕ) : targetedPairHashFamily.digestLen n = n := by rfl

@[simp]
theorem targetedPairHashFamily_eval (n : ℕ) (k m : List Bool) :
    targetedPairHashFamily.eval n k m = targetedPairHash k m := by rfl

/-- Total decoder for `(n, otKey, hashKey)` words used by `fixedKeyHashSign` and
`fixedKeyTargetedForger`. -/
@[expose] def fixedKeyDecoder : Decoder (encProd encUnary (encProd encBits encBits)) :=
  Decoder.unary.pair (Decoder.bits.pair Decoder.bits)

attribute [local fun_prop] computableInPolyTime_otsBudget computableInPolyTime_otsParam
  computableInPolyTime_otsParamInv computableInPolyTime_otsMsg_eval_comp

/-- Naive fixed-hash-key hash-and-sign `WordSignatureScheme` placing a single hash key `k` inside
`pk` (rather than sampling a fresh `k` inside `sign`). Paired with `targetedPairHashFamily`,
`fixedKeyTargetedForger` breaks `eufCmaGame` with probability `1` using the key-dependent messages
`(k, flipHeadBit k)` (both `n`-bit words for `1 ≤ n`). Because `targetedPairHashFamily` is only TCR
on fixed-length `n`-bit inputs (not unrestricted `List Bool`), this does not by itself separate
fixed-key from fresh-key `WordSignatureScheme`s over all bit strings. -/
@[expose] noncomputable def fixedKeyHashSign (S : SignatureScheme) (H : KeyedHashFamily) :
    WordSignatureScheme where
  keyGen n := do
    let keys ← S.keyGen (otsParam H n)
    let k ← BitString.sampleList (H.keyLen n)
    return (encProd encUnary (encProd encBits encBits) (n, keys.1, k),
      encProd encUnary (encProd encBits encBits) (n, keys.2, k))
  sign sk msg :=
    let (n, otSk, hashKey) := fixedKeyDecoder.decode sk
    S.sign otSk (otsMsg H n hashKey (H.eval n hashKey msg))
  verify pk msg sig :=
    let (n, otPk, hashKey) := fixedKeyDecoder.decode pk
    S.verify otPk (otsMsg H n hashKey (H.eval n hashKey msg)) sig
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign n pk sk hkeys msg sig hsig := by
    supp_cases hkeys [BitString.eval_sampleList] with
      ⟨otKeys, hotKeys, k, -, rfl, rfl⟩
    simp only [fixedKeyDecoder.decode_enc] at hsig ⊢
    exact S.verify_sign (otsParam H n) otKeys hotKeys _ (length_otsMsg H n k _) sig hsig

/-- Explicit 1-query strict oracle-PPT forger breaking `fixedKeyHashSign S targetedPairHashFamily`:
reads `k` from `pk`, queries `k` (`n` bits), and replays the signature on `flipHeadBit k` (`n` bits
for `1 ≤ n`, `[true]` for `n = 0`). -/
@[expose] def fixedKeyTargetedForger (replyBound : ℕ → ℕ) : Forger :=
  fun n pk => do
    let (_, _, hashKey) := fixedKeyDecoder.decode pk
    let kFixed := BitString.listRow n 0 hashKey
    let sig ← List.take (replyBound n) <$> ProbOracleComp.query ((), kFixed)
    return (flipHeadBit kFixed, sig)

/-- `fixedKeyTargetedForger` makes at most `1` signing-oracle query on every `(n, pk)`. -/
theorem isQueryBounded_fixedKeyTargetedForger (replyBound : ℕ → ℕ) (n : ℕ) (pk : List Bool) :
    (fixedKeyTargetedForger replyBound n pk).IsQueryBounded 1 := by
  unfold fixedKeyTargetedForger
  rcases fixedKeyDecoder.decode pk with ⟨_, _, hashKey⟩
  exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0

/-- `fixedKeyTargetedForger` is uniformly strict oracle PPT whenever `replyBound` is computable in
plain polynomial time on unary `n`. -/
theorem isOraclePPT_fixedKeyTargetedForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (fixedKeyTargetedForger replyBound) := by
  ppt [fixedKeyTargetedForger]

/-- `fixedKeyTargetedForger` wins `(fixedKeyHashSign S targetedPairHashFamily).eufCmaGame` with
exact probability `1` at every `n : ℕ` whenever `replyBound n` covers `S`'s signature lengths,
querying `k` and forging on `flipHeadBit k` (both `n`-bit messages whenever `1 ≤ n`; `[]` and
`[true]` at `n = 0`). Note that `targetedPairHashFamily` is only TCR on `n`-bit inputs, not
unrestricted `List Bool`. Combine with `Game.SuccWithin.not_of_lt` to refute any admitting
`(Within, ε)` with `ε n r < 1`. -/
theorem succProbability_fixedKeyHashSign_targetedPairHash_eq_one
    (S : SignatureScheme) (replyBound : ℕ → ℕ) (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval (S.keyGen (otsParam targetedPairHashFamily n))).support,
      ∀ msg, msg.length = otsParam targetedPairHashFamily n →
      ∀ ots ∈ (ProbComp.eval (S.sign keys.2 msg)).support, ots.length ≤ replyBound n) :
    Game.succProbability
      (ProbComp.eval
        ((fixedKeyHashSign S targetedPairHashFamily).eufCmaGame
          (fixedKeyTargetedForger replyBound) n)) = 1 := by
  have heval :
      ProbComp.eval
        ((fixedKeyHashSign S targetedPairHashFamily).eufCmaGame
          (fixedKeyTargetedForger replyBound) n) = PMF.pure true := by
    simp only [WordSignatureScheme.eufCmaGame, fixedKeyHashSign, fixedKeyTargetedForger,
      bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      ProbOracleComp.interpret_query, PMF.bind_bind, PMF.pure_bind,
      targetedPairHashFamily_keyLen]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
    have hrow_k : BitString.listRow n 0 k = k := by
      rw [BitString.listRow_zero, BitString.ofFn_ofList hkLen]
    have hne_flip : k ≠ flipHeadBit k := (flipHeadBit_ne_self k).symm
    have hhash : targetedPairHash k k = targetedPairHash k (flipHeadBit k) :=
      targetedPairHash_self_eq_flipHeadBit k
    have hmsgLen :
        (otsMsg targetedPairHashFamily n k (targetedPairHash k k)).length =
          otsParam targetedPairHashFamily n :=
      length_otsMsg targetedPairHashFamily n k _
    simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, ↓reduceIte, fixedKeyDecoder.decode_enc,
      hrow_k, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ots hots => ?_
    have htake : ots.take (replyBound n) = ots :=
      List.take_of_length_le (hreply keys hkeys _ hmsgLen ots hots)
    have hnot : ([k] : List (List Bool)).contains (flipHeadBit k) = false := by
      simp [hne_flip.symm]
    have hv := S.verify_sign (otsParam targetedPairHashFamily n) keys hkeys _ hmsgLen
      ots hots
    simp only [htake, hnot, Bool.not_false, Bool.true_and, targetedPairHashFamily_eval]
    rw [← hhash, hv]
  simp [Game.succProbability, heval]

end TCRSignature

end Cslib.Crypto
