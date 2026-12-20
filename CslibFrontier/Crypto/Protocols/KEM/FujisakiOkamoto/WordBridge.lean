/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordGame
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Represents
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Marginal

/-!
# The word-level FO games at one parameter, as the typed FO games

The ROM IND-CCA bounds for `FO-notbot` and `FO^⊥`, `Scheme.indCcaRomAdvantage_le` in
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot` and `Scheme.indCcaBotAdvantage_le` in
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Bot`, hold for one scheme over finite message,
coin, ciphertext and key types, against randomized adversaries that draw their coins first. The
word-level family `WordPKE` has native games `WordPKE.romIndCcaGameWord` and
`WordPKE.romIndCcaBotGameWord` against programs with private coins, and native IND-CPA reductions
`WordPKE.romCpaReductionWord` and `WordPKE.romBotCpaReductionWord`. This module identifies the
two at each parameter.

**The scheme at one parameter.** `WordPKE.finiteScheme P keyLen n` is the FO bundle of `P` at
`n` over finite types: uniform bit strings of lengths `msgLen n`, `coinLen n` and `keyLen n`, and
the ciphertext space `WordPKE.Ciphertext P n` of words of length at most `ctLen n`. Its
explicit-coin scheme `WordPKE.finitePKE P n` reads `encDet` as a ciphertext with
`WordPKE.toCiphertext`, which keeps a word that fits and replaces a longer one by the empty word.

**Properties of the PKE family.** `WordPKE.DeltaCorrect` and `WordPKE.GammaSpread` are the
`δ`-correctness and `γ`-spreadness of [HofheinzHoevelmannsKiltz2017] at every parameter, stated
for `finitePKE`. For a family whose
ciphertexts fit (`WordPKE.CiphertextFits`, in
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word`), `finitePKE` encrypts exactly as `P` on
generated keys.

**The typed view of a native adversary.** A uniform strict oracle PPT adversary has a coin-tape
machine whose replay on a uniform tape of polynomial length has the joint law of the adversary
against every stateful oracle (`IsOraclePPT.exists_savedCoins_of_keyGen`), with the tape length
bounded on the challenge words of the games. `WordPKE.savedCoinAdversary` is that replay as a
`RandomizedROAdversary` of `finiteScheme n`: it sends each request through `WordPKE.typedQuery`,
which answers out-of-domain requests with the empty word, as the word game and the native simulator
do.

**The bridge.** `WordPKE.IsEfficient.exists_typedAdversary` gives, for an efficient family and a
polynomial-time key length, a typed adversary at each parameter with polynomially many `G`, `H`
and decapsulation queries. When the ciphertexts of `P` fit, each word game has the law of the
corresponding typed game (`Scheme.roIndCcaGame`, `Scheme.roIndCcaBotGame`) played by it, and the
advantage of each native reduction in the IND-CPA game of `P` is the two-stage IND-CPA advantage
(`Experiment.advantage` over `PKE.cpaExperiment`) of the typed reduction (`Scheme.romCpaReduction`,
`Scheme.romBotCpaReduction`). The proofs represent typed caches as word caches: one lazy call of
the typed game or simulator gives the word call on the represented cache (`memoize_map`), and
replaying the machine against the typed oracles gives its replay against the function oracles. The
game is identified once for the experiment `WordPKE.romIndCcaExperimentWord`, given a typed
decapsulation program that represents the native one, and the reduction once for a pair of
filters that agree on represented caches.

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.Ciphertext`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.toCiphertext`: the ciphertext space at one
  parameter.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.finitePKE`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.finiteScheme`: the scheme and the FO bundle at
  one parameter over finite types.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.DeltaCorrect`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.GammaSpread`: correctness and spreadness of the
  PKE family.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.typedHQuery`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.typedQuery`: native requests as typed queries.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.savedCoinAdversary`: the typed view of a
  coin-tape replay.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.hKeyEmb`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.cacheRep`: typed `H` requests and typed
  random-oracle caches as words, shared with word-level bridges of other FO-style transforms.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.challengeWords`: the challenge words of the
  saved-coin budget.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.encFiniteChooseOut`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.encFiniteGuessIn`: canonical parameter-indexed
  word encodings for the first-stage outputs and second-stage inputs of the typed FO IND-CPA
  reductions on `finiteScheme`.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.savedCoinAdversary_fullQueryBounds`: the typed
  view makes polynomially many `G`, `H` and decapsulation queries.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.isPPTOn_challengeWords`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.mem_support_challengeWords`: the challenge words
  are sampled in polynomial time and contain every honest challenge.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.represents_ccaFunctionOracle_notBot`: the oracles
  of the `FO-notbot` word game are the typed lazy oracles, query by query.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.eval_run_withRO_encaps`: native encapsulation
  against fresh random oracles draws uniform `(m, r, k)` and leaves the typed challenge caches.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.IsEfficient.exists_typedAdversary`: the word games
  are the typed games, and the native reductions' IND-CPA advantages are the typed reductions'.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.IsEfficient.isPPTOn_romFilterCpaReduction`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.IsEfficient.isPPTOn_romCpaReduction`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE.IsEfficient.isPPTOn_romBotCpaReduction`: direct
  uniform strict-PPT certificates for both stages of the typed FO IND-CPA reductions on
  `finiteScheme` and `savedCoinAdversary`.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version dated
  2 November 2021), §2.1 (pp. 7–8).
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto

open Probability Turing.MultiTapeTM
open Cslib.RandomOracle (Represents Represents.pure Represents.bind Represents.map_left
  Represents.map_right Represents.congr_fun represents_zoomMemoize)
open scoped NNReal

namespace WordPKE

variable (P : WordPKE) (keyLen : ℕ → ℕ)

/-! ### The scheme at one parameter over finite spaces -/

/-- The ciphertext space of `P` at parameter `n`: the words of length at most `ctLen n`. -/
abbrev Ciphertext (n : ℕ) : Type := {c : List Bool // c.length ≤ P.ctLen n}

instance (n : ℕ) : Finite (P.Ciphertext n) :=
  (List.finite_length_le Bool (P.ctLen n)).to_subtype

/-- A word as a ciphertext at parameter `n`: the word itself when it has length at most `ctLen n`,
and the empty word otherwise. -/
@[expose] def toCiphertext (n : ℕ) (c : List Bool) : P.Ciphertext n :=
  if h : c.length ≤ P.ctLen n then ⟨c, h⟩ else ⟨[], Nat.zero_le _⟩

/-- The explicit-coin scheme of `P` at parameter `n` over finite spaces: messages and coins are
bit strings of lengths `msgLen n` and `coinLen n`, coins are uniform, and ciphertexts lie in
`Ciphertext n`. Encryption is `encDet` read with `toCiphertext`; decryption reports only results
of length `msgLen n`. When the ciphertexts of `P` fit its ciphertext space (`CiphertextFits`),
encryption under a generated key is `encDet` itself. -/
@[expose] noncomputable def finitePKE (n : ℕ) :
    ExplicitCoinPKE (List Bool) (List Bool) (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (P.Ciphertext n) where
  keyGen := P.keyGen n
  sampleCoins := ProbComp.uniform _
  encDet pk m r := P.toCiphertext n (P.encDet n pk (List.ofFn m) (List.ofFn r))
  dec sk c := (P.dec n sk c.val).bind fun m =>
    if m.length = P.msgLen n then some (BitString.ofList _ m) else none

/-- The FO parameter bundle of `P` at parameter `n` over finite spaces: the explicit-coin scheme
`finitePKE n`, uniform messages and uniform keys of length `keyLen n`. -/
@[expose] noncomputable def finiteScheme (n : ℕ) :
    Scheme (List Bool) (List Bool) (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (P.Ciphertext n) (BitString (keyLen n)) where
  pke := P.finitePKE n
  sampleMsg := ProbComp.uniform _
  sampleKey := ProbComp.uniform _

/-- The explicit-coin scheme of `finiteScheme n` is `finitePKE n`. -/
@[simp] theorem finiteScheme_pke (n : ℕ) : (P.finiteScheme keyLen n).pke = P.finitePKE n :=
  rfl

/-- Messages of `finiteScheme n` are uniform. -/
@[simp] theorem finiteScheme_sampleMsg (n : ℕ) :
    (P.finiteScheme keyLen n).sampleMsg = ProbComp.uniform _ :=
  rfl

/-- Keys of `finiteScheme n` are uniform. -/
@[simp] theorem finiteScheme_sampleKey (n : ℕ) :
    (P.finiteScheme keyLen n).sampleKey = ProbComp.uniform _ :=
  rfl

/-- Key generation of `finitePKE n` is that of `P` at `n`. -/
@[simp] theorem finitePKE_keyGen (n : ℕ) : (P.finitePKE n).keyGen = P.keyGen n :=
  rfl

/-- Coins of `finitePKE n` are uniform. -/
@[simp] theorem finitePKE_sampleCoins (n : ℕ) :
    (P.finitePKE n).sampleCoins = ProbComp.uniform _ :=
  rfl

/-! ### Properties of the PKE family -/

/-- **`δ`-correctness of `P`** ([HofheinzHoevelmannsKiltz2017], ePrint 2017/604 (2 Nov 2021),
§2.1): at every parameter `n`, the expectation over generated key pairs of the worst-message
probability that decryption of an encryption under uniform coins fails is at most `δ n`. It is
`ExplicitCoinPKE.DeltaCorrect` of the scheme at parameter `n`. -/
@[expose] def DeltaCorrect (δ : ℕ → ℝ≥0) : Prop :=
  ∀ n, (P.finitePKE n).DeltaCorrect (δ n)

/-- **`γ`-spreadness of `P`** ([HofheinzHoevelmannsKiltz2017], ePrint 2017/604 (2 Nov 2021), §2.1,
p. 8): at every parameter `n`, for every generated key pair, message and ciphertext of the
ciphertext space, encrypting the message under uniform coins gives that ciphertext with
probability at most `2 ^ (-γ n)`. It is `ExplicitCoinPKE.GammaSpread` of the scheme at
parameter `n`. -/
@[expose] def GammaSpread (γ : ℕ → ℝ) : Prop :=
  ∀ n, (P.finitePKE n).GammaSpread (γ n)

/-! ### The typed view of a native adversary -/

/-- The `H` request of the typed interface at parameter `n` named by a word: the triple
`(false, m, c)` that the word encodes, when it is in the `H` domain (`isHQuery`). -/
@[expose] def typedHQuery (n : ℕ) (w : List Bool) :
    Option (Bool × BitString (P.msgLen n) × P.Ciphertext n) :=
  match hQueryDecoder.decode w with
  | (b, m, c) =>
    if P.isHQuery n w then some (b, BitString.ofList _ m, P.toCiphertext n c) else none

/-- A request of a native adversary at parameter `n` as a query of the typed ROM IND-CCA
interface of `finiteScheme n`, with the typed answer returned as a word: `G` on messages of length
`msgLen n`, `H` on requests in the `H` domain, and decapsulation on words of length at most
`ctLen n`, whose answer is encoded with `encSilentOption encBits`. Every other request is answered
with the empty word and makes no query. These are the answers of the word game `romIndCcaGameWord`
and of the native simulator `simFilterWordHandler`. -/
@[expose] noncomputable def typedQuery (n : ℕ) : CCAOp → List Bool →
    OracleComp (ROResp (M := BitString (P.msgLen n)) (CT := P.Ciphertext n)
      (BitString (P.coinLen n)) (BitString (keyLen n))) (List Bool)
  | .G, w =>
    if w.length = P.msgLen n then
      List.ofFn <$> OracleComp.query (spec := ROResp (M := BitString (P.msgLen n))
        (CT := P.Ciphertext n) (BitString (P.coinLen n)) (BitString (keyLen n)))
        (ROQuery.G (BitString.ofList _ w))
    else pure []
  | .H, w =>
    match P.typedHQuery n w with
    | some x =>
      List.ofFn <$> OracleComp.query (spec := ROResp (M := BitString (P.msgLen n))
        (CT := P.Ciphertext n) (BitString (P.coinLen n)) (BitString (keyLen n))) (ROQuery.H x)
    | none => pure []
  | .decaps, w =>
    if w.length ≤ P.ctLen n then
      (fun k => encSilentOption encBits (Option.map List.ofFn k)) <$>
        OracleComp.query (spec := ROResp (M := BitString (P.msgLen n))
          (CT := P.Ciphertext n) (BitString (P.coinLen n)) (BitString (keyLen n)))
          (ROQuery.decaps (P.toCiphertext n w))
    else pure []

/-- **The saved-coin view of a native adversary** at parameter `n`, as a randomized adversary of
the typed ROM IND-CCA game of `finiteScheme n`. Its coins are a uniform tape of
`savedCoinBudget c d keyC keyD n` bits. On the challenge `(pk, c*, k*)` it replays the
coin-tape machine `machine` on `(1ⁿ, encKEMChallenge (pk, k*, c*))` with the tape cut at the
machine's clock, sends each request through `typedQuery`, and decodes the output bit. A challenge
word longer than `keyC (n + 1) ^ keyD` gets `false` without any query. -/
noncomputable def savedCoinAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD n : ℕ) :
    RandomizedROAdversary (List Bool) (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (P.Ciphertext n) (BitString (keyLen n)) where
  Coins := List Bool
  coins := BitString.sampleList (savedCoinBudget c d keyC keyD n)
  run tape := fun ⟨pk, ct, key⟩ =>
    if (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)).length ≤ keyC * (n + 1) ^ keyD then
      Decoder.bool.decode <$> machine.runCoins (P.typedQuery keyLen n)
        (tape.take (c * ((encProd encUnary encBits
          (n, Encryption.encKEMChallenge (pk, List.ofFn key, ct.val))).length + 1) ^ d))
        (encProd encUnary encBits (n, Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)))
    else pure false

/-! ### Typed calls as word calls -/

variable {P keyLen}

/-- A word that fits the ciphertext space is its own ciphertext. -/
theorem toCiphertext_val {n : ℕ} {c : List Bool} (h : c.length ≤ P.ctLen n) :
    (P.toCiphertext n c).val = c := by
  simp [toCiphertext, h]

/-- Two words that fit the ciphertext space are equal as ciphertexts exactly when they are equal. -/
theorem toCiphertext_inj {n : ℕ} {c c' : List Bool} (h : c.length ≤ P.ctLen n)
    (h' : c'.length ≤ P.ctLen n) : P.toCiphertext n c = P.toCiphertext n c' ↔ c = c' := by
  refine ⟨fun heq => ?_, fun heq => heq ▸ rfl⟩
  rw [← toCiphertext_val h, ← toCiphertext_val h', heq]

/-- Typed `H` requests as word triples. -/
@[expose] def hKeyEmb (P : WordPKE) (n : ℕ) :
    Bool × BitString (P.msgLen n) × P.Ciphertext n ↪ Bool × List Bool × List Bool :=
  (Function.Embedding.refl Bool).prodMap
    ((BitString.ofFnEmb _).prodMap (Function.Embedding.subtype _))

/-- The typed random-oracle caches of the game at parameter `n` as word caches. -/
@[expose] def cacheRep (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (st : ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
      (BitString (keyLen n))) : ROCache (List Bool) (List Bool) (List Bool) (List Bool) where
  gCache := st.gCache.map fun e => (BitString.ofFnEmb _ e.1, List.ofFn e.2)
  hCache := st.hCache.map fun e => (hKeyEmb P n e.1, List.ofFn e.2)

/-- The typed secret key of `FO-notbot` as a word secret key. -/
private def skRep (P : WordPKE) (n : ℕ) (dk : ImplicitSK (List Bool) (List Bool)
    (BitString (P.msgLen n))) : ImplicitSK (List Bool) (List Bool) (List Bool) :=
  ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩

private theorem represents_roHashG (n : ℕ) (m : BitString (P.msgLen n)) :
    Represents (cacheRep P keyLen n) List.ofFn
      (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
        (ProbComp.uniform (BitString (P.coinLen n))) m)
      (roHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n))
        (List.ofFn m)) :=
  represents_zoomMemoize (instKey := instBEqOfDecidableEq) (instKey' := instBEqOfDecidableEq)
    (cacheRep P keyLen n) ROCache.gCache (fun st c => { st with gCache := c }) ROCache.gCache
    (fun st c => { st with gCache := c }) (BitString.ofFnEmb _) List.ofFn
    (fun _ => rfl)
    (fun _ _ => rfl) _ _ (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) m

private theorem represents_roHashH (n : ℕ) (x : Bool × BitString (P.msgLen n) × P.Ciphertext n) :
    Represents (cacheRep P keyLen n) List.ofFn
      (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
        (ProbComp.uniform (BitString (keyLen n))) x)
      (roHashH (M := List Bool) (R := List Bool) (BitString.sampleList (keyLen n))
        (hKeyEmb P n x)) :=
  represents_zoomMemoize (instKey := instBEqOfDecidableEq) (instKey' := instBEqOfDecidableEq)
    (cacheRep P keyLen n) ROCache.hCache (fun st c => { st with hCache := c }) ROCache.hCache
    (fun st c => { st with hCache := c }) (hKeyEmb P n) List.ofFn (fun _ => rfl)
    (fun _ _ => rfl) _ _ (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) x

private theorem roFunctionOracle_G (n : ℕ) (w : List Bool) :
    P.roFunctionOracle keyLen n (.G, w) =
      if w.length = P.msgLen n then
        roHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n)) w
      else pure [] := by
  funext st
  by_cases h : w.length = P.msgLen n
  · simp only [roFunctionOracle, h, ↓reduceIte]
  · simp only [roFunctionOracle, h, ↓reduceIte]
    rfl

private theorem roFunctionOracle_H (n : ℕ) (w : List Bool) :
    P.roFunctionOracle keyLen n (.H, w) =
      if P.isHQuery n w then
        roHashH (M := List Bool) (R := List Bool) (BitString.sampleList (keyLen n))
          (hQueryDecoder.decode w)
      else pure [] := by
  funext st
  by_cases h : P.isHQuery n w = true
  · simp only [roFunctionOracle, h, ↓reduceIte]
  · simp only [roFunctionOracle, h, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem hKeyEmb_apply (n : ℕ) (b : Bool) (m : BitString (P.msgLen n))
    (c : P.Ciphertext n) : hKeyEmb P n (b, m, c) = (b, List.ofFn m, c.val) :=
  rfl

/-- A word in the `H` domain names a typed `H` request, whose word triple it encodes. -/
private theorem typedHQuery_of_isHQuery {n : ℕ} {w : List Bool} (h : P.isHQuery n w = true) :
    ∃ x, P.typedHQuery n w = some x ∧ hKeyEmb P n x = hQueryDecoder.decode w := by
  have hy := h
  unfold isHQuery at hy
  unfold typedHQuery
  rcases hd : hQueryDecoder.decode w with ⟨b, m, c⟩
  rw [hd] at hy
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
  simp only [h, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [hKeyEmb_apply, BitString.ofFn_ofList hy.1.2, toCiphertext_val hy.2]

private theorem typedHQuery_of_not_isHQuery {n : ℕ} {w : List Bool}
    (h : ¬P.isHQuery n w = true) : P.typedHQuery n w = none := by
  unfold typedHQuery
  rcases hQueryDecoder.decode w with ⟨b, m, c⟩
  simp [h]

/-- Each key-oracle input has a canonical word in the domain of the word game. -/
private theorem isHQuery_encHQuery (n : ℕ) (m : BitString (P.msgLen n)) (c : P.Ciphertext n) :
    P.isHQuery n (encHQuery (hKeyEmb P n (false, m, c))) = true := by
  unfold isHQuery
  rw [hQueryDecoder.decode_enc, hKeyEmb_apply]
  simp [c.property]

private theorem withRO_queryG (n : ℕ) (m : List Bool) :
    P.withRO keyLen n (P.queryG n m) =
      List.take (P.coinLen n) <$> P.roFunctionOracle keyLen n (.G, m) := by
  simp only [withRO, queryG, OracleComp.interpret_map, ProbOracleComp.interpret_query]

private theorem withRO_queryH (n : ℕ) (x : List Bool × List Bool) :
    P.withRO keyLen n (queryH keyLen n x) =
      List.take (keyLen n) <$> P.roFunctionOracle keyLen n (.H, encHQuery (false, x)) := by
  simp only [withRO, queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query]

private theorem represents_withRO_queryG (n : ℕ) (m : BitString (P.msgLen n)) :
    Represents (cacheRep P keyLen n) List.ofFn
      (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
        (ProbComp.uniform (BitString (P.coinLen n))) m)
      (P.withRO keyLen n (P.queryG n (List.ofFn m))) := by
  simp only [withRO_queryG, roFunctionOracle_G, List.length_ofFn, ↓reduceIte]
  exact (represents_roHashG n m).map_right.congr_fun fun r =>
    List.take_of_length_le (by simp)

private theorem represents_withRO_queryH (n : ℕ) (m : BitString (P.msgLen n))
    (c : P.Ciphertext n) :
    Represents (cacheRep P keyLen n) List.ofFn
      (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
        (ProbComp.uniform (BitString (keyLen n))) (false, m, c))
      (P.withRO keyLen n (queryH keyLen n (List.ofFn m, c.val))) := by
  have hd := isHQuery_encHQuery (P := P) n m c
  rw [hKeyEmb_apply] at hd
  simp only [withRO_queryH, roFunctionOracle_H, hd, hQueryDecoder.decode_enc, ↓reduceIte]
  exact (represents_roHashH n (false, m, c)).map_right.congr_fun fun k =>
    List.take_of_length_le (by simp)

/-- At a key whose ciphertexts fit, typed re-encryption equals `c` iff word re-encryption equals
`c.val`. -/
private theorem finitePKE_encDet_eq_iff {n : ℕ} {pk : List Bool}
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (m : BitString (P.msgLen n)) (r : BitString (P.coinLen n)) (c : P.Ciphertext n) :
    (P.finitePKE n).encDet pk m r = c ↔ P.encDet n pk (List.ofFn m) (List.ofFn r) = c.val := by
  have hiff := toCiphertext_inj (P := P)
    (hfit _ _ (List.length_ofFn (f := m)) (List.length_ofFn (f := r))) c.property
  rwa [show P.toCiphertext n c.val = c from Subtype.ext (toCiphertext_val c.property)] at hiff

/-- Typed `T[PKE, G]` decryption against the typed random oracle `G` represents native `decTM`
against the word `G` oracle, for a ciphertext in the ciphertext space and a public key whose
ciphertexts fit. -/
private theorem represents_decTM {n : ℕ} (pk sk : List Bool)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (c : P.Ciphertext n) :
    Represents (cacheRep P keyLen n) (Option.map List.ofFn)
      (decTM (P.finiteScheme keyLen n).pke
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        pk sk c)
      (decTM (P.scheme keyLen n).pke (fun m => P.withRO keyLen n (P.queryG n m)) pk sk c.val) := by
  dsimp only [decTM, finiteScheme_pke, scheme, toExplicitCoin]
  have hdec : (P.finitePKE n).dec sk c =
      (P.dec n sk c.val).bind fun m =>
        if m.length = P.msgLen n then some (BitString.ofList _ m) else none :=
    rfl
  rw [hdec]
  cases P.dec n sk c.val with
  | none => exact Represents.pure none
  | some m =>
    by_cases hm : m.length = P.msgLen n
    · obtain ⟨m, rfl⟩ : ∃ m', m = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hm).symm⟩
      simp only [Option.bind_some, Option.filter_some, List.length_ofFn, ↓reduceIte,
        BitString.ofList_ofFn, beq_self_eq_true]
      refine (represents_withRO_queryG n m).bind fun r => ?_
      simp only [finitePKE_encDet_eq_iff hfit]
      by_cases henc : P.encDet n pk (List.ofFn m) (List.ofFn r) = c.val
      · simp only [henc, ↓reduceIte]
        exact Represents.pure (some m)
      · simp only [henc, ↓reduceIte]
        exact Represents.pure none
    · have hm' : (m.length == P.msgLen n) = false := by simpa using hm
      simp only [Option.bind_some, Option.filter_some, hm, hm', ↓reduceIte, Bool.false_eq_true]
      exact Represents.pure none

/-- Typed `FO-notbot` decapsulation against the typed random oracles represents native
decapsulation against the word random oracles, for a ciphertext in the ciphertext space and a key
whose ciphertexts fit. -/
private theorem represents_decapsNotBotM {n : ℕ}
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n dk.pk m r).length ≤ P.ctLen n)
    (c : P.Ciphertext n) :
    Represents (cacheRep P keyLen n) List.ofFn
      ((P.finiteScheme keyLen n).decapsNotBotM
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        (fun mc => roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
          (ProbComp.uniform (BitString (keyLen n))) (false, mc))
        dk c)
      ((P.scheme keyLen n).decapsNotBotM (fun m => P.withRO keyLen n (P.queryG n m))
        (fun mc => P.withRO keyLen n (queryH keyLen n mc)) (skRep P n dk) c.val) := by
  dsimp only [Scheme.decapsNotBotM]
  refine (represents_decTM dk.pk dk.sk hfit c).bind fun m? => ?_
  cases m? with
  | some m' => exact represents_withRO_queryH n m' c
  | none => exact represents_withRO_queryH n dk.fallback c

/-- Typed `FO^⊥` decapsulation against the typed random oracles represents native decapsulation
against the word random oracles, for a ciphertext in the ciphertext space and a public key whose
ciphertexts fit. -/
private theorem represents_decapsBotM {n : ℕ} (pk sk : List Bool)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (c : P.Ciphertext n) :
    Represents (cacheRep P keyLen n) (Option.map List.ofFn)
      ((P.finiteScheme keyLen n).decapsBotM
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        (fun mc => roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
          (ProbComp.uniform (BitString (keyLen n))) (false, mc))
        pk sk c)
      ((P.scheme keyLen n).decapsBotM (fun m => P.withRO keyLen n (P.queryG n m))
        (fun x => P.withRO keyLen n (queryH keyLen n x)) pk sk c.val) := by
  dsimp only [Scheme.decapsBotM]
  refine (represents_decTM pk sk hfit c).bind fun m? => ?_
  cases m? with
  | some m' =>
    exact Represents.map_left (f := Option.map List.ofFn)
      (represents_withRO_queryH n m' c).map_right
  | none => exact Represents.pure none

/-- The lazy handler of a typed game of `finiteScheme n` is the dispatcher of the lazy random
oracles, whose decapsulation runs the program `decaps'` against them. -/
private theorem romHandler_eq_dispatch {n : ℕ}
    (decaps' : P.Ciphertext n → OracleComp (ROSpec (BitString (P.msgLen n))
      (BitString (P.coinLen n)) (P.Ciphertext n) (BitString (keyLen n)))
      (Option (BitString (keyLen n)))) (cStar : P.Ciphertext n) :
    (P.finiteScheme keyLen n).romHandler decaps' cStar = ROQuery.dispatch
      (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
        (ProbComp.uniform (BitString (P.coinLen n))))
      (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
        (ProbComp.uniform (BitString (keyLen n))))
      (fun c => OracleComp.interpret (OracleComp.sumHandler
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
          (ProbComp.uniform (BitString (keyLen n))))) (decaps' c)) cStar := by
  funext q
  exact (Scheme.dispatch_eq_interpret_romProgram _ _ cStar q).symm

/-- A word-level CCA oracle with the FO domain guards: `G` on messages of length `msgLen n`, `H` on
words satisfying `isHQuery`, and punctured `decaps` on words of length at most `ctLen n` encoded
with `encSilentOption encBits`. Out-of-domain queries return `[]`. -/
private noncomputable def guardedFunctionOracle {σ : Type} (P : WordPKE) (n : ℕ)
    (hG : List Bool → StateT σ ProbComp (List Bool))
    (hH : Bool × List Bool × List Bool → StateT σ ProbComp (List Bool))
    (hDec : List Bool → StateT σ ProbComp (Option (List Bool)))
    (cStar : List Bool) : CCAOp × List Bool → StateT σ ProbComp (List Bool)
  | (.G, w) => if w.length = P.msgLen n then hG w else pure []
  | (.H, w) => if P.isHQuery n w then hH (hQueryDecoder.decode w) else pure []
  | (.decaps, w) =>
    if w.length ≤ P.ctLen n then
      encSilentOption encBits <$> (if w = cStar then pure none else hDec w)
    else pure []

/-- **Query-by-query representation for a typed `ROQuery.dispatch` handler.** If `hG'`, `hH'` and
`hDec'` represent `hG`, `hH` and `hDec` on their typed domains, then interpreting `typedQuery`
against `ROQuery.dispatch hG' hH' hDec' cStar` represents `guardedFunctionOracle` on every
`(op, w)`. -/
private theorem represents_typedQuery_dispatch {σ σ' : Type} {n : ℕ} {rep : σ' → σ}
    {hG' : BitString (P.msgLen n) → StateT σ' ProbComp (BitString (P.coinLen n))}
    {hH' : Bool × BitString (P.msgLen n) × P.Ciphertext n →
      StateT σ' ProbComp (BitString (keyLen n))}
    {hDec' : P.Ciphertext n → StateT σ' ProbComp (Option (BitString (keyLen n)))}
    {hG : List Bool → StateT σ ProbComp (List Bool)}
    {hH : Bool × List Bool × List Bool → StateT σ ProbComp (List Bool)}
    {hDec : List Bool → StateT σ ProbComp (Option (List Bool))}
    {cStar : P.Ciphertext n}
    (hrepG : ∀ m, Represents rep List.ofFn (hG' m) (hG (List.ofFn m)))
    (hrepH : ∀ x, Represents rep List.ofFn (hH' x) (hH (hKeyEmb P n x)))
    (hrepDec : ∀ c : P.Ciphertext n,
      Represents rep (Option.map List.ofFn) (hDec' c) (hDec c.val))
    (op : CCAOp) (w : List Bool) :
    Represents rep id
      (OracleComp.interpret (ROQuery.dispatch hG' hH' hDec' cStar) (P.typedQuery keyLen n op w))
      (guardedFunctionOracle P n hG hH hDec cStar.val (op, w)) := by
  cases op with
  | G =>
    simp only [typedQuery, guardedFunctionOracle]
    by_cases hw : w.length = P.msgLen n
    · obtain ⟨m, rfl⟩ : ∃ m', w = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hw).symm⟩
      simp only [List.length_ofFn, ↓reduceIte, OracleComp.interpret_map,
        OracleComp.interpret_query, ROQuery.dispatch, BitString.ofList_ofFn]
      exact Represents.map_left (hrepG m)
    · simp only [hw, ↓reduceIte, OracleComp.interpret_pure]
      exact Represents.pure []
  | H =>
    simp only [typedQuery, guardedFunctionOracle]
    by_cases hq : P.isHQuery n w = true
    · obtain ⟨x, hx, hxw⟩ := typedHQuery_of_isHQuery hq
      simp only [hx, hq, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query,
        ROQuery.dispatch, ← hxw]
      exact Represents.map_left (hrepH x)
    · simp only [typedHQuery_of_not_isHQuery hq, hq, Bool.false_eq_true, ↓reduceIte,
        OracleComp.interpret_pure]
      exact Represents.pure []
  | decaps =>
    simp only [typedQuery, guardedFunctionOracle]
    by_cases hw : w.length ≤ P.ctLen n
    · simp only [hw, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query,
        ROQuery.dispatch]
      by_cases hc : w = cStar.val
      · have hc' : P.toCiphertext n w = cStar := Subtype.ext (by rw [toCiphertext_val hw, hc])
        simp only [hc', ↓reduceIte]
        simp only [hc, ↓reduceIte, map_pure, Option.map_none, encSilentOption_none]
        exact Represents.pure []
      · have hc' : P.toCiphertext n w ≠ cStar := fun h => hc (by rw [← h, toCiphertext_val hw])
        simp only [hc', hc, ↓reduceIte]
        have h := hrepDec (P.toCiphertext n w)
        rw [toCiphertext_val hw] at h
        exact Represents.map_left ((h.map_right (g := ⇑(encSilentOption encBits))).congr_fun
          fun _ => rfl)
    · simp only [hw, ↓reduceIte, OracleComp.interpret_pure]
      exact Represents.pure []

/-- **The oracles of a word game, typed.** If a typed decapsulation program `decaps'`, run against
the typed random oracles, represents the native decapsulation `decaps` on every ciphertext of the
ciphertext space, and `decaps` rejects every longer word without a query, then the typed query of
every request, answered by the lazy handler `romHandler` of the typed game, represents the oracle
`ccaFunctionOracle` of the word game on represented caches. -/
private theorem represents_ccaFunctionOracle {n : ℕ}
    (decaps' : P.Ciphertext n → OracleComp (ROSpec (BitString (P.msgLen n))
      (BitString (P.coinLen n)) (P.Ciphertext n) (BitString (keyLen n)))
      (Option (BitString (keyLen n))))
    (decaps : List Bool → FunctionOracleComp RO (Option (List Bool)))
    (hdecaps : ∀ c : P.Ciphertext n, Represents (cacheRep P keyLen n) (Option.map List.ofFn)
      (OracleComp.interpret (OracleComp.sumHandler
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
          (ProbComp.uniform (BitString (keyLen n))))) (decaps' c))
      (P.withRO keyLen n (decaps c.val)))
    (hlong : ∀ w, ¬w.length ≤ P.ctLen n → decaps w = pure none)
    (cStar : P.Ciphertext n) (op : CCAOp) (w : List Bool) :
    Represents (cacheRep P keyLen n) id
      (OracleComp.interpret ((P.finiteScheme keyLen n).romHandler decaps' cStar)
        (P.typedQuery keyLen n op w))
      (P.ccaFunctionOracle keyLen n decaps cStar.val (op, w)) := by
  rw [romHandler_eq_dispatch]
  have hword : P.ccaFunctionOracle keyLen n decaps cStar.val (op, w) =
      guardedFunctionOracle P n
        (roHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n)))
        (roHashH (M := List Bool) (R := List Bool) (BitString.sampleList (keyLen n)))
        (fun w => P.withRO keyLen n (decaps w)) cStar.val (op, w) := by
    cases op with
    | G => exact roFunctionOracle_G (keyLen := keyLen) n w
    | H => exact roFunctionOracle_H n w
    | decaps =>
      simp only [ccaFunctionOracle, guardedFunctionOracle]
      by_cases hw : w.length ≤ P.ctLen n
      · by_cases hc : w = cStar.val <;> simp [hw, hc]
      · have hc : w ≠ cStar.val := fun h => hw (h ▸ cStar.property)
        simp [hw, hc, hlong w hw, withRO]
  rw [hword]
  exact represents_typedQuery_dispatch (hDec := fun w => P.withRO keyLen n (decaps w))
    (represents_roHashG n) (represents_roHashH n) hdecaps op w

/-- Typed `FO-notbot` decapsulation, run against the typed random oracles, represents native
`decapsNotBot` against the word random oracles on every ciphertext of the ciphertext space, for a
key whose ciphertexts fit. -/
private theorem represents_notBotDecaps {n : ℕ}
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n dk.pk m r).length ≤ P.ctLen n)
    (c : P.Ciphertext n) :
    Represents (cacheRep P keyLen n) (Option.map List.ofFn)
      (OracleComp.interpret (OracleComp.sumHandler
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
          (ProbComp.uniform (BitString (keyLen n)))))
        ((P.finiteScheme keyLen n).notBotDecaps dk c))
      (P.withRO keyLen n (P.decapsNotBot keyLen n (skRep P n dk) c.val)) := by
  simp only [Scheme.notBotDecaps, OracleComp.interpret_map, Scheme.interpret_decapsNotBotM,
    OracleComp.interpret_query, decapsNotBot, c.property, ↓reduceIte, withRO]
  exact Represents.map_left (((represents_decapsNotBotM dk hfit c).map_right
    (g := some)).congr_fun fun _ => rfl)

/-- **The `FO-notbot` function oracles, typed.** For a key whose ciphertexts fit, the typed query of
every request, answered by the lazy handler of the typed `FO-notbot` game, represents the oracle
`ccaFunctionOracle` of the word game on represented caches. -/
theorem represents_ccaFunctionOracle_notBot {n : ℕ}
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n dk.pk m r).length ≤ P.ctLen n)
    (cStar : P.Ciphertext n) (op : CCAOp) (w : List Bool) :
    Represents (cacheRep P keyLen n) id
      (OracleComp.interpret ((P.finiteScheme keyLen n).romHandler
        ((P.finiteScheme keyLen n).notBotDecaps dk) cStar) (P.typedQuery keyLen n op w))
      (P.ccaFunctionOracle keyLen n (P.decapsNotBot keyLen n ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩)
        cStar.val (op, w)) :=
  represents_ccaFunctionOracle _ _ (represents_notBotDecaps dk hfit)
    (fun w hw => by simp [decapsNotBot, hw]) cStar op w

/-! ### The native simulator, typed -/

/-- The typed state of the keyless simulator at parameter `n` as a word state. -/
private def simRep (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (st : SimState (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
      (BitString (keyLen n))) : SimState (List Bool) (List Bool) (List Bool) (List Bool) where
  gCache := st.gCache.map fun e => (BitString.ofFnEmb _ e.1, List.ofFn e.2)
  hCache := st.hCache.map fun e => (hKeyEmb P n e.1, List.ofFn e.2)
  hqCache := st.hqCache.map fun e => (Function.Embedding.subtype _ e.1, List.ofFn e.2)

private theorem represents_simHashG (n : ℕ) (m : BitString (P.msgLen n)) :
    Represents (simRep P keyLen n) List.ofFn
      (simHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
        (ProbComp.uniform (BitString (P.coinLen n))) m)
      (simHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n))
        (List.ofFn m)) :=
  represents_zoomMemoize (instKey := instBEqOfDecidableEq) (instKey' := instBEqOfDecidableEq)
    (simRep P keyLen n) (fun st => st.gCache)
    (fun st c => { st with gCache := c }) (fun st => st.gCache)
    (fun st c => { st with gCache := c }) (BitString.ofFnEmb _) List.ofFn (fun _ => rfl)
    (fun _ _ => rfl) _ _ (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) m

private theorem represents_simHashHRaw (n : ℕ)
    (x : Bool × BitString (P.msgLen n) × P.Ciphertext n) :
    Represents (simRep P keyLen n) List.ofFn
      (simHashHRaw (R := BitString (P.coinLen n)) (ProbComp.uniform (BitString (keyLen n))) x)
      (simHashHRaw (R := List Bool) (BitString.sampleList (keyLen n)) (hKeyEmb P n x)) :=
  represents_zoomMemoize (instKey := instBEqOfDecidableEq) (instKey' := instBEqOfDecidableEq)
    (simRep P keyLen n) (fun st => st.hCache)
    (fun st c => { st with hCache := c }) (fun st => st.hCache)
    (fun st c => { st with hCache := c }) (hKeyEmb P n) List.ofFn (fun _ => rfl)
    (fun _ _ => rfl) _ _ (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) x

private theorem represents_simHashHq (n : ℕ) (c : P.Ciphertext n) :
    Represents (simRep P keyLen n) List.ofFn
      (simHashHq (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
        (ProbComp.uniform (BitString (keyLen n))) c)
      (simHashHq (M := List Bool) (R := List Bool) (BitString.sampleList (keyLen n)) c.val) :=
  represents_zoomMemoize (instKey := instBEqOfDecidableEq) (instKey' := instBEqOfDecidableEq)
    (simRep P keyLen n) SimState.hqCache
    (fun st c' => { st with hqCache := c' }) SimState.hqCache
    (fun st c' => { st with hqCache := c' }) (Function.Embedding.subtype _) List.ofFn
    (fun _ => rfl) (fun _ _ => rfl) _ _
    (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) c

private theorem represents_simHashH {n : ℕ} (pk : List Bool)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (x : Bool × BitString (P.msgLen n) × P.Ciphertext n) :
    Represents (simRep P keyLen n) List.ofFn
      ((P.finiteScheme keyLen n).simHashH pk x)
      ((P.scheme keyLen n).simHashH pk (hKeyEmb P n x)) := by
  rcases x with ⟨false | true, m, c⟩
  · simp only [Scheme.simHashH, hKeyEmb_apply]
    refine (represents_simHashG n m).bind fun r => ?_
    simp only [finiteScheme_pke, scheme, toExplicitCoin, finitePKE_encDet_eq_iff hfit]
    by_cases henc : P.encDet n pk (List.ofFn m) (List.ofFn r) = c.val
    · simp only [henc, ↓reduceIte]
      exact represents_simHashHq n c
    · simp only [henc, ↓reduceIte]
      exact represents_simHashHRaw n (false, m, c)
  · exact represents_simHashHRaw n (true, m, c)

private theorem simFilterWordHandler_eq
    (d : ℕ → List Bool → List (List Bool × List Bool) → List Bool → Bool) (n : ℕ)
    (pk cStar : List Bool) (op : CCAOp) (w : List Bool) :
    P.simFilterWordHandler keyLen d n pk cStar (op, w) =
      guardedFunctionOracle P n
        (simHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n)))
        ((P.scheme keyLen n).simHashH pk)
        (filterDecaps (simHashHq (M := List Bool) (R := List Bool)
          (BitString.sampleList (keyLen n))) (d n pk)) cStar (op, w) := by
  funext st
  cases op with
  | G =>
    by_cases h : w.length = P.msgLen n <;>
      simp only [simFilterWordHandler, guardedFunctionOracle, h, ↓reduceIte] <;> rfl
  | H =>
    by_cases h : P.isHQuery n w = true <;>
      simp only
          [simFilterWordHandler, guardedFunctionOracle, h, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | decaps =>
    by_cases h : w.length ≤ P.ctLen n
    · simp only
        [simFilterWordHandler, guardedFunctionOracle, h, ↓reduceIte, Scheme.simFilterHandler,
        Scheme.simFilterDispatch, ROQuery.dispatch]
      exact (StateT.run_map (m := ProbComp) (encSilentOption encBits) _ st).symm
    · simp only [simFilterWordHandler, guardedFunctionOracle, h, ↓reduceIte]
      rfl

/-- A filtered decapsulation of the typed simulator represents the native one when the two
filters agree on represented states. -/
private theorem represents_filterDecaps {n : ℕ}
    (d : List (List Bool × List Bool) → List Bool → Bool)
    (d' : List (BitString (P.msgLen n) × BitString (P.coinLen n)) → P.Ciphertext n → Bool)
    (c : P.Ciphertext n)
    (hd : ∀ st, d (simRep P keyLen n st).gCache c.val = d' st.gCache c) :
    Represents (simRep P keyLen n) (Option.map List.ofFn)
      (filterDecaps (simHashHq (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
        (ProbComp.uniform (BitString (keyLen n)))) d' c)
      (filterDecaps (simHashHq (M := List Bool) (R := List Bool)
        (BitString.sampleList (keyLen n))) d c.val) := by
  intro st
  change (ProbComp.eval (filterDecaps _ d' c st)).map _ =
    ProbComp.eval (filterDecaps _ d c.val (simRep P keyLen n st))
  simp only [filterDecaps, hd st]
  cases d' st.gCache c
  · exact Represents.pure none st
  · exact ((represents_simHashHq n c).bind fun k => Represents.pure (some k)) st

/-- **The native simulator, typed.** For a word filter `d` and a typed filter `d'` that agree on
represented states, at a key whose ciphertexts fit, the typed query of every request, answered by
the typed keyless simulator with filter `d'`, represents the native simulator
`simFilterWordHandler d` on represented states. -/
private theorem represents_simFilterWordHandler {n : ℕ}
    (d : ℕ → List Bool → List (List Bool × List Bool) → List Bool → Bool)
    (d' : List Bool → List (BitString (P.msgLen n) × BitString (P.coinLen n)) → P.Ciphertext n →
      Bool) (pk : List Bool) (cStar : P.Ciphertext n)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hd : ∀ st (c : P.Ciphertext n), d n pk (simRep P keyLen n st).gCache c.val = d' pk st.gCache c)
    (op : CCAOp) (w : List Bool) :
    Represents (simRep P keyLen n) id
      (OracleComp.interpret ((P.finiteScheme keyLen n).simFilterHandler (d' pk) pk cStar)
        (P.typedQuery keyLen n op w))
      (P.simFilterWordHandler keyLen d n pk cStar.val (op, w)) := by
  rw [simFilterWordHandler_eq]
  exact represents_typedQuery_dispatch (represents_simHashG n) (represents_simHashH pk hfit)
    (fun c => represents_filterDecaps (d n pk) (d' pk) c (fun st => hd st c)) op w

/-- On represented states at a key whose ciphertexts fit, the `FO^⊥` filter of the explicit-coin
scheme over words agrees with the one of the finite scheme. -/
private theorem simBotCheck_simRep {n : ℕ} {pk : List Bool}
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (st : SimState (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
      (BitString (keyLen n))) (c : P.Ciphertext n) :
    Scheme.simBotCheck (P.toExplicitCoin n) pk (simRep P keyLen n st).gCache c.val =
      Scheme.simBotCheck (P.finitePKE n) pk st.gCache c := by
  simp only [Scheme.simBotCheck, simRep, List.any_map]
  congr 1 with e : 1
  have hlook := @List.lookup_map_of_injective _ _ _ _ instBEqOfDecidableEq _ instBEqOfDecidableEq _
    _ (BitString.ofFnEmb (P.msgLen n)).injective List.ofFn st.gCache e.1
  simp only [Function.comp_apply, hlook]
  cases st.gCache.lookup e.1 with
  | none => rfl
  | some r => exact decide_eq_decide.mpr (finitePKE_encDet_eq_iff hfit e.1 r c).symm

/-! ### Replaying the saved coins -/

/-- Replaying a coin-tape machine with typed queries against a typed handler represents its replay
with word queries against a word handler, when every typed query represents the word call. -/
private theorem run_runCoins_typedQuery {σ σ' : Type} (n : ℕ) (rep : σ' → σ)
    (handler' : (q : ROQuery (BitString (P.msgLen n)) (P.Ciphertext n)) →
      StateT σ' ProbComp (ROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q))
    (handler : CCAOp × List Bool → StateT σ ProbComp (List Bool))
    (hstep : ∀ op w, Represents rep id (OracleComp.interpret handler' (P.typedQuery keyLen n op w))
      (handler (op, w)))
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp)
    (tape input : List Bool) (s : σ') :
    (ProbComp.eval ((OracleComp.interpret handler'
        (machine.runCoins (P.typedQuery keyLen n) tape input)).run s)).map
        (fun p => (p.1, rep p.2)) =
      ProbOracleComp.runWith (fun q st => ProbComp.eval (handler q st))
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input) (rep s) := by
  let W := machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool) (op, w))
    tape input
  have h₁ : machine.runCoins (P.typedQuery keyLen n) tape input =
      OracleComp.interpret (fun q => P.typedQuery keyLen n q.1 q.2) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have h₂ : machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input =
      OracleComp.interpret (fun q => ProbOracleComp.query q) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  rw [h₁, h₂, OracleComp.interpret_interpret,
    OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  exact OracleComp.run_interpret_map_state _ _ rep (fun q st => hstep q.1 q.2 st) W s

/-- The challenge words of the saved-coin budget at parameter `n`: a generated public key, a
uniform key of length `keyLen n` and an encryption of a uniform message, as the word
`encKEMChallenge (pk, k, c)`. Every challenge of the word game and of the reduction's simulator
lies in its support. -/
@[expose] noncomputable def challengeWords (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (List Bool × Unit) := do
  let pk ← Prod.fst <$> P.keyGen n
  let m ← BitString.sampleList (P.msgLen n)
  let c ← P.encrypt n pk m
  let k ← BitString.sampleList (keyLen n)
  return (Encryption.encKEMChallenge (pk, k, c), ())

theorem isPPTOn_challengeWords (hP : P.IsEfficient)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encUnit) (challengeWords P keyLen) := by
  have := hP.keyGen
  have := hP.msgLen
  have := hP.isPPTOn_encrypt
  realize_ppt [challengeWords]

/-- Every challenge word of the games is a challenge word of `challengeWords`. -/
theorem mem_support_challengeWords {n : ℕ} {pk sk : List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (P.keyGen n)).support) (m : BitString (P.msgLen n))
    (r : BitString (P.coinLen n)) (k : BitString (keyLen n)) :
    (Encryption.encKEMChallenge (pk, List.ofFn k, P.encDet n pk (List.ofFn m) (List.ofFn r)),
      ()) ∈ (ProbComp.eval (challengeWords P keyLen n)).support := by
  simp only [challengeWords, encrypt, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.support_bind, PMF.support_map, PMF.support_pure, Set.mem_iUnion, Set.mem_image,
    Set.mem_singleton_iff, BitString.eval_sampleList, BitString.mem_support_uniformList_iff,
    exists_prop, exists_exists_and_eq_and]
  exact ⟨(pk, sk), hkeys, List.ofFn m, by simp, P.encDet n pk (List.ofFn m) (List.ofFn r),
    ⟨List.ofFn r, by simp, rfl⟩, List.ofFn k, by simp, rfl⟩

/-- The replay property of a coin-tape machine for `A` at parameter `n`: on every challenge word
of the games, running `A` against a word handler is drawing the coins of `savedCoinAdversary` and
running it against any typed handler that represents the word handler query by query. -/
private def Replays (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (A : ℕ → List Bool → FunctionOracleComp CCAOp Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ) : Prop :=
  ∀ (pk : List Bool) (ct : P.Ciphertext n) (key : BitString (keyLen n)),
    (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val), ()) ∈
      (ProbComp.eval (challengeWords P keyLen n)).support →
    ∀ {σ σ' : Type} (rep : σ' → σ)
      (handler' : (q : ROQuery (BitString (P.msgLen n)) (P.Ciphertext n)) →
        StateT σ' ProbComp (ROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q))
      (handler : CCAOp × List Bool → StateT σ ProbComp (List Bool)),
      (∀ op w, Represents rep id
        (OracleComp.interpret handler' (P.typedQuery keyLen n op w)) (handler (op, w))) →
      ∀ s : σ',
        ProbOracleComp.runWith (fun q st => ProbComp.eval (handler q st))
            (A n (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val))) (rep s) =
          (ProbComp.eval (P.savedCoinAdversary keyLen machine c d keyC keyD n).coins).bind
            fun ω => (ProbComp.eval ((OracleComp.interpret handler'
              ((P.savedCoinAdversary keyLen machine c d keyC keyD n).run ω ⟨pk, ct, key⟩)).run
                s)).map fun p => (p.1, rep p.2)

/-- **Saved coins of a native adversary.** For an efficient PKE family and a polynomial-time key
length, every uniform strict oracle PPT adversary has a coin-tape machine and polynomial clocks
such that, on every challenge of the word games, running the adversary against any word handler
is drawing the coins of `savedCoinAdversary` and running it against any typed handler that
represents the word handler query by query. -/
private theorem exists_savedCoins (hP : P.IsEfficient)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ),
      ∀ n, Replays P keyLen n A machine c d keyC keyD := by
  obtain ⟨k, Control, hfinite, machine, c, d, keyC, keyD, hkeys, -, -, hrun⟩ :=
    hA.exists_savedCoins_of_keyGen (isPPTOn_challengeWords hP hkeyLen)
  refine ⟨k, Control, hfinite, machine, c, d, keyC, keyD, ?_⟩
  intro n pk ct key hmem σ σ' rep handler' handler hstep s
  have hlen : (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)).length ≤
      keyC * (n + 1) ^ keyD := hkeys n _ hmem
  have hdecode (x : PMF (Bool × σ)) :
      (x.map (Prod.map encBool id)).map (Prod.map Decoder.bool.decode id) = x :=
    PMF.map_map_eq_self x fun _ => Prod.ext (Decoder.bool.decode_enc _) rfl
  rw [← hdecode (ProbOracleComp.runWith _ _ _), ← ProbOracleComp.runWith_map, hrun n _ hlen,
    PMF.map_bind]
  simp only [savedCoinAdversary, BitString.eval_sampleList]
  congr 1
  funext ω
  simp only [hlen, ↓reduceIte]
  rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.map_comp,
    ← run_runCoins_typedQuery n rep handler' handler hstep, PMF.map_comp]
  rfl

/-- Each typed query makes at most one call. -/
private theorem isQueryBounded_typedQuery (n : ℕ) (op : CCAOp) (w : List Bool) :
    OracleComp.IsQueryBounded (P.typedQuery keyLen n op w) 1 := by
  cases op <;> simp only [typedQuery] <;> split
  all_goals
    first
    | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    | exact .pure _ _

/-- **Query bounds of the saved-coin view.** Every coin value and challenge makes at most
`savedCoinBudget c d keyC keyD n` queries to `G`, as many to `H` and as many to decapsulation. -/
theorem savedCoinAdversary_fullQueryBounds {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD n : ℕ) :
    (P.savedCoinAdversary keyLen machine c d keyC keyD n).FullQueryBounds
      (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n)
      (savedCoinBudget c d keyC keyD n) := by
  intro ω
  change List Bool at ω
  have htotal (ch : KEM.Challenge (List Bool) (P.Ciphertext n) (BitString (keyLen n))) :
      OracleComp.IsQueryBounded
        ((P.savedCoinAdversary keyLen machine c d keyC keyD n).run ω ch)
        (savedCoinBudget c d keyC keyD n) := by
    obtain ⟨pk, ct, key⟩ := ch
    simp only [savedCoinAdversary]
    split
    · rename_i hlen
      apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
      apply (machine.isCostBounded_runCoins (P.typedQuery keyLen n) 1
        (isQueryBounded_typedQuery n) _ _).mono
      simp only [List.length_take, Nat.mul_one]
      exact (Nat.min_le_left _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hlen)
    · exact .pure _ _
  exact ⟨fun ch => ⟨(htotal ch).of_le fun q => by cases q <;> simp,
    (htotal ch).of_le fun q => by cases q <;> simp⟩,
    fun ch => (htotal ch).of_le fun q => by cases q <;> simp⟩

/-! ### The word game as the typed game -/

/-- Native key generation is typed key generation with the fallback seed read as a word. -/
private theorem eval_keyGenNotBot (n : ℕ) :
    ProbComp.eval (P.keyGenNotBot keyLen n) =
      (ProbComp.eval (P.finiteScheme keyLen n).keyGenNotBot).map
        fun x => (x.1, skRep P n x.2) := by
  simp only [keyGenNotBot, Scheme.keyGenNotBot, scheme, toExplicitCoin, finiteScheme, finitePKE,
    BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn, skRep, pmf_norm]

private theorem eval_roHashG_nil {M R CT K : Type} [DecidableEq M] (d : ProbComp R) (m : M)
    (h : List ((Bool × M × CT) × K)) :
    ProbComp.eval (roHashG (CT := CT) (K := K) d m { gCache := [], hCache := h }) =
      (ProbComp.eval d).map fun r => (r, { gCache := [(m, r)], hCache := h }) := by
  simp [roHashG, RandomOracle.zoomStateT, memoize, PMF.map]

private theorem eval_roHashH_nil {M R CT K : Type} [DecidableEq M] [DecidableEq CT]
    (d : ProbComp K) (x : Bool × M × CT) (g : List (M × R)) :
    ProbComp.eval (roHashH (M := M) (R := R) d x { gCache := g, hCache := [] }) =
      (ProbComp.eval d).map fun k => (k, { gCache := g, hCache := [(x, k)] }) := by
  simp [roHashH, RandomOracle.zoomStateT, memoize, PMF.map]

/-- **Native encapsulation against fresh random oracles** draws a uniform message, coins and
key, and leaves the caches of the typed challenge, at a key whose ciphertexts fit. -/
theorem eval_run_withRO_encaps {n : ℕ} {pk : List Bool}
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n) :
    ProbComp.eval ((P.withRO keyLen n (P.encaps keyLen n pk)).run {}) =
      (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n)))).bind fun m =>
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).bind fun r =>
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun k =>
        PMF.pure ((((P.finitePKE n).encDet pk m r).val, List.ofFn k),
          cacheRep P keyLen n
            ⟨[(m, r)], [((false, m, (P.finitePKE n).encDet pk m r), k)]⟩) := by
  rw [withRO, ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [encaps, ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
    BitString.uniformList_eq_map_ofFn, PMF.bind_map]
  congr 1
  funext m
  have hG : ProbOracleComp.runWith
      (fun q st => ProbComp.eval (P.roFunctionOracle keyLen n q st)) (P.queryG n (List.ofFn m)) {} =
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).map fun r =>
        (List.ofFn r, { gCache := [(List.ofFn m, List.ofFn r)] }) := by
    simp only [queryG, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, roFunctionOracle_G,
      List.length_ofFn, ↓reduceIte]
    rw [eval_roHashG_nil, BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn,
      PMF.map_comp, PMF.map_comp]
    congr 1
    funext r
    simp
  simp only [Function.comp_def, ProbOracleComp.runWith_bind, hG, PMF.bind_map]
  congr 1
  funext r
  have hc := hfit _ _ (List.length_ofFn (f := m)) (List.length_ofFn (f := r))
  have hx := isHQuery_encHQuery (P := P) n m (P.toCiphertext n
    (P.encDet n pk (List.ofFn m) (List.ofFn r)))
  rw [hKeyEmb_apply, toCiphertext_val hc] at hx
  simp only [queryH, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, roFunctionOracle_H,
    hx, ↓reduceIte, hQueryDecoder.decode_enc, ProbOracleComp.runWith_pure]
  change PMF.bind (PMF.map _ (ProbComp.eval (roHashH _ _ { gCache := _, hCache := [] }))) _ = _
  rw [eval_roHashH_nil, BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn, PMF.map_comp,
    PMF.map_comp, PMF.bind_map]
  congr 1
  funext k
  have hk : List.take (keyLen n) (List.ofFn k) = List.ofFn k := List.take_of_length_le (by simp)
  simp [cacheRep, finitePKE, toCiphertext_val hc, hKeyEmb_apply, BitString.ofFnEmb, hk]

private theorem mem_support_finiteKeyGenNotBot {n : ℕ} {pk : List Bool}
    {dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n))}
    (h : (pk, dk) ∈ (ProbComp.eval (P.finiteScheme keyLen n).keyGenNotBot).support) :
    dk.pk = pk ∧ (pk, dk.sk) ∈ (ProbComp.eval (P.keyGen n)).support := by
  simp only [Scheme.keyGenNotBot, finiteScheme, finitePKE, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, Prod.mk.injEq] at h
  obtain ⟨⟨_, _⟩, hkeys, _, -, rfl, rfl⟩ := h
  exact ⟨rfl, hkeys⟩

/-- **A word experiment is the typed experiment** of the saved-coin view, at a parameter where
the adversary's saved coins replay it. The word key generation must be the typed one with the
secret key read through `dkRep`, its public keys must be generated keys of `P`, and the typed
decapsulation program must represent the native one on the ciphertext space, which rejects longer
words without a query. -/
private theorem eval_romIndCcaExperimentWord_eq {n : ℕ} (hfit : P.CiphertextFits) {DK DK' : Type}
    (keyGen : ℕ → ProbComp (List Bool × DK))
    (decaps : ℕ → List Bool → DK → List Bool → FunctionOracleComp RO (Option (List Bool)))
    (keyGen' : ProbComp (List Bool × DK')) (dkRep : DK' → DK)
    (decaps' : List Bool → DK' → P.Ciphertext n → OracleComp (ROSpec (BitString (P.msgLen n))
      (BitString (P.coinLen n)) (P.Ciphertext n) (BitString (keyLen n)))
      (Option (BitString (keyLen n))))
    (hkeyGen : ProbComp.eval (keyGen n) = (ProbComp.eval keyGen').map fun x => (x.1, dkRep x.2))
    (hkeys : ∀ pk dk, (pk, dk) ∈ (ProbComp.eval keyGen').support →
      ∃ sk, (pk, sk) ∈ (ProbComp.eval (P.keyGen n)).support)
    (hdecaps : ∀ pk dk, (pk, dk) ∈ (ProbComp.eval keyGen').support → ∀ c : P.Ciphertext n,
      Represents (cacheRep P keyLen n) (Option.map List.ofFn)
        (OracleComp.interpret (OracleComp.sumHandler
          (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
            (ProbComp.uniform (BitString (P.coinLen n))))
          (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
            (ProbComp.uniform (BitString (keyLen n))))) (decaps' pk dk c))
        (P.withRO keyLen n (decaps n pk (dkRep dk) c.val)))
    (hlong : ∀ pk dk w, ¬w.length ≤ P.ctLen n → decaps n pk dk w = pure none)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ)
    (hreplay : Replays P keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (P.romIndCcaExperimentWord keyLen keyGen decaps A b n) =
      ProbComp.eval ((P.savedCoinAdversary keyLen machine c d keyC keyD n).play
        (fun A' b => (P.finiteScheme keyLen n).romIndCcaExperiment keyGen' decaps' A' b) b) := by
  simp only [romIndCcaExperimentWord, RandomizedROAdversary.play, Scheme.romIndCcaExperiment,
    hkeyGen, pmf_norm]
  pmf_hoist (ProbComp.eval keyGen')
  apply PMF.bind_congr_on_support
  rintro ⟨pk, dk⟩ hx
  obtain ⟨sk, hkeys'⟩ := hkeys pk dk hx
  have hfit' := hfit n pk sk hkeys'
  rw [eval_run_withRO_encaps hfit']
  simp only [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn,
    ProbOracleComp.eval_run_interpret_eq_runWith, finiteScheme_pke, finiteScheme_sampleMsg,
    finiteScheme_sampleKey, finitePKE_sampleCoins, pmf_norm]
  have hite (x y : BitString (keyLen n)) :
      (if b = true then List.ofFn x else List.ofFn y) = List.ofFn (if b = true then x else y) := by
    split <;> rfl
  have hct (m : BitString (P.msgLen n)) (r : BitString (P.coinLen n)) :
      ((P.finitePKE n).encDet pk m r).val = P.encDet n pk (List.ofFn m) (List.ofFn r) :=
    toCiphertext_val (hfit' _ _ (by simp) (by simp))
  have hrun (m : BitString (P.msgLen n)) (r : BitString (P.coinLen n))
      (kR kStar : BitString (keyLen n)) :=
    hreplay pk ((P.finitePKE n).encDet pk m r) kStar
      (by rw [hct]; exact mem_support_challengeWords hkeys' m r kStar)
      (cacheRep P keyLen n)
      ((P.finiteScheme keyLen n).romHandler (decaps' pk dk) ((P.finitePKE n).encDet pk m r))
      (P.ccaFunctionOracle keyLen n (decaps n pk (dkRep dk)) ((P.finitePKE n).encDet pk m r).val)
      (represents_ccaFunctionOracle _ _ (hdecaps pk dk hx) (hlong pk (dkRep dk)) _)
      ⟨[(m, r)], [((false, m, (P.finitePKE n).encDet pk m r), kR)]⟩
  simp only [hite, hrun, pmf_norm]
  pmf_swap

/-- **The `FO-notbot` word game is the typed game** of the saved-coin view, at a parameter where
the adversary's saved coins replay it. -/
private theorem eval_romIndCcaGameWord_eq {n : ℕ} (hfit : P.CiphertextFits)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ)
    (hreplay : Replays P keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (P.romIndCcaGameWord keyLen A b n) =
      ProbComp.eval ((P.savedCoinAdversary keyLen machine c d keyC keyD n).play
        (P.finiteScheme keyLen n).roIndCcaGame b) := by
  have h := eval_romIndCcaExperimentWord_eq hfit (P.keyGenNotBot keyLen)
    (fun n _ dk c => P.decapsNotBot keyLen n dk c) (P.finiteScheme keyLen n).keyGenNotBot
    (skRep P n) (fun _ dk => (P.finiteScheme keyLen n).notBotDecaps dk) (eval_keyGenNotBot n)
    (fun pk dk hx => ⟨dk.sk, (mem_support_finiteKeyGenNotBot hx).2⟩)
    (fun pk dk hx c => by
      obtain ⟨hpk, hkeys⟩ := mem_support_finiteKeyGenNotBot hx
      exact represents_notBotDecaps dk (hpk ▸ hfit n pk dk.sk hkeys) c)
    (fun pk dk w hw => by simp [decapsNotBot, hw]) machine c d keyC keyD hreplay b
  simpa only [romIndCcaGameWord, Scheme.romIndCcaExperiment_notBot] using h

/-- **The `FO^⊥` word game is the typed game** of the saved-coin view, at a parameter where the
adversary's saved coins replay it. -/
private theorem eval_romIndCcaBotGameWord_eq {n : ℕ} (hfit : P.CiphertextFits)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ)
    (hreplay : Replays P keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (P.romIndCcaBotGameWord keyLen A b n) =
      ProbComp.eval ((P.savedCoinAdversary keyLen machine c d keyC keyD n).play
        (P.finiteScheme keyLen n).roIndCcaBotGame b) := by
  have h := eval_romIndCcaExperimentWord_eq hfit P.keyGen
    (fun n pk sk c => P.decapsBot keyLen n pk sk c) (P.finiteScheme keyLen n).pke.keyGen id
    (P.finiteScheme keyLen n).botDecaps (PMF.map_id _).symm
    (fun pk sk hx => ⟨sk, hx⟩)
    (fun pk sk hx c => by
      simp only [Scheme.botDecaps, Scheme.interpret_decapsBotM, OracleComp.interpret_query,
        decapsBot, c.property, ↓reduceIte, withRO]
      exact represents_decapsBotM pk sk (hfit n pk sk hx) c)
    (fun pk sk w hw => by simp [decapsBot, hw]) machine c d keyC keyD hreplay b
  simpa only [romIndCcaBotGameWord, Scheme.romIndCcaExperiment_bot] using h

/-! ### The reduction's IND-CPA game as the typed IND-CPA game -/

private theorem lookup_simRep_isSome (n : ℕ)
    (st : SimState (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
      (BitString (keyLen n))) (m : BitString (P.msgLen n)) :
    ((simRep P keyLen n st).gCache.lookup (List.ofFn m)).isSome = (st.gCache.lookup m).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp [simRep, BitString.ofFnEmb, List.lookup_isSome_iff, List.ofFn_inj]

/-- **The reduction's game is the typed IND-CPA game** of the typed reduction of the saved-coin
view, at a parameter where the adversary's saved coins replay it, for a word filter `test` and a
typed filter `test'` that agree on represented states under every generated key. -/
private theorem eval_gameOn_romFilterCpaReductionWord_eq {n : ℕ} (hfit : P.CiphertextFits)
    (test : ℕ → List Bool → List (List Bool × List Bool) → List Bool → Bool)
    (test' : List Bool → List (BitString (P.msgLen n) × BitString (P.coinLen n)) →
      P.Ciphertext n → Bool)
    (htest : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (P.keyGen n)).support →
      ∀ st (ct : P.Ciphertext n), test n pk (simRep P keyLen n st).gCache ct.val =
        test' pk st.gCache ct)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ)
    (hreplay : Replays P keyLen n A machine c d keyC keyD) (bit : Bool) :
    ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
        (P.romFilterCpaReductionWord keyLen test A) bit n) =
      ProbComp.eval ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
        ((P.finiteScheme keyLen n).romFilterCpaReduction test'
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)) bit) := by
  simp only [Encryption.gameOn, PKE.cpaExperiment, ProbComp.eval_bind, eval_lrExperiment,
    ExplicitCoinPKE.toPKE, Scheme.romFilterCpaReduction, romFilterCpaReductionWord,
    finitePKE_keyGen]
  apply PMF.bind_congr_on_support
  rintro ⟨pk, sk⟩ hkeys
  have hfit' := hfit n pk sk hkeys
  have hvalid (m₀ m₁ : BitString (P.msgLen n)) :
      P.IsMessagePair n pk (List.ofFn m₀) (List.ofFn m₁) = true := by
    simp [IsMessagePair]
  simp only [hvalid, Decoder.decode_enc,
    ↓reduceIte, encrypt, ExplicitCoinPKE.encrypt, simFilterWordHit, Scheme.simFilterHit,
    BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn, finiteScheme_sampleKey,
    finiteScheme_sampleMsg, finitePKE_sampleCoins, ProbOracleComp.eval_run_interpret_eq_runWith,
    pmf_norm]
  have hsel (m₀ m₁ : BitString (P.msgLen n)) :
      (if bit = true then List.ofFn m₁ else List.ofFn m₀) =
        List.ofFn (({ msg₀ := m₀, msg₁ := m₁ } : MessagePair _).select bit) := by
    cases bit <;> rfl
  have hct (m : BitString (P.msgLen n)) (r : BitString (P.coinLen n)) :
      P.encDet n pk (List.ofFn m) (List.ofFn r) = ((P.finitePKE n).encDet pk m r).val :=
    (toCiphertext_val (hfit' _ _ (by simp) (by simp))).symm
  have hrun (m : BitString (P.msgLen n)) (r : BitString (P.coinLen n))
      (kStar : BitString (keyLen n)) :
      ProbOracleComp.runWith (fun q st => ProbComp.eval (P.simFilterWordHandler keyLen
          test n pk ((P.finitePKE n).encDet pk m r).val q st))
        (A n (Encryption.encKEMChallenge
          (pk, List.ofFn kStar, ((P.finitePKE n).encDet pk m r).val)))
        {} = _ :=
    hreplay pk ((P.finitePKE n).encDet pk m r) kStar
      (by rw [← hct]; exact mem_support_challengeWords hkeys m r kStar)
      (simRep P keyLen n)
      ((P.finiteScheme keyLen n).simFilterHandler (test' pk) pk ((P.finitePKE n).encDet pk m r))
      (P.simFilterWordHandler keyLen test n pk ((P.finitePKE n).encDet pk m r).val)
      (represents_simFilterWordHandler test test' pk _ hfit' (htest pk sk hkeys)) {}
  simp only [hsel, hct, hrun, pmf_norm, lookup_simRep_isSome]
  pmf_swap

/-- **The `FO-notbot` reduction's game is the typed IND-CPA game** of the typed reduction
`romCpaReduction` of the saved-coin view, at a parameter where the adversary's saved coins replay
it. -/
private theorem eval_gameOn_romCpaReductionWord_eq {n : ℕ} (hfit : P.CiphertextFits)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ)
    (hreplay : Replays P keyLen n A machine c d keyC keyD) (bit : Bool) :
    ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
        (P.romCpaReductionWord keyLen A) bit n) =
      ProbComp.eval ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
        ((P.finiteScheme keyLen n).romCpaReduction
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)) bit) :=
  eval_gameOn_romFilterCpaReductionWord_eq hfit _ _ (fun _ _ _ _ _ => rfl) machine c d keyC keyD
    hreplay bit

/-- **The `FO^⊥` reduction's game is the typed IND-CPA game** of the typed reduction
`romBotCpaReduction` of the saved-coin view, at a parameter where the adversary's saved coins
replay it. -/
private theorem eval_gameOn_romBotCpaReductionWord_eq {n : ℕ} (hfit : P.CiphertextFits)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ)
    (hreplay : Replays P keyLen n A machine c d keyC keyD) (bit : Bool) :
    ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
        (P.romBotCpaReductionWord keyLen A) bit n) =
      ProbComp.eval ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
        ((P.finiteScheme keyLen n).romBotCpaReduction
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)) bit) :=
  eval_gameOn_romFilterCpaReductionWord_eq hfit _ _
    (fun pk sk hkeys st ct => simBotCheck_simRep (hfit n pk sk hkeys) st ct) machine c d keyC keyD
    hreplay bit

/-! ### The bridge -/

/-- **The typed bridge of the word-level FO family.** For an efficient PKE family and a
polynomial-time key length, every uniform strict oracle PPT ROM IND-CCA adversary `A` has a typed
view: at each parameter `n`, a randomized adversary `B n` of the typed ROM IND-CCA games of
`finiteScheme n`, with a polynomial bound `q` on its `G`, `H` and decapsulation queries. When the
ciphertexts of `P` fit its ciphertext space,

* the word games `romIndCcaGameWord A b n` of `FO-notbot` and `romIndCcaBotGameWord A b n` of
  `FO^⊥` have the laws of `B n` playing the typed games `roIndCcaGame` and `roIndCcaBotGame` of
  `finiteScheme n`, for both challenge bits;
* the advantages of the native reductions `romCpaReductionWord A` and `romBotCpaReductionWord A`
  in the IND-CPA game of `P` at `n` are the two-stage IND-CPA advantages of the typed reductions
  `romCpaReduction (B n)` and `romBotCpaReduction (B n)` against `finitePKE n`.

`B n` replays `A` on a saved coin tape of polynomial length (`savedCoinAdversary`). -/
theorem IsEfficient.exists_typedAdversary (hP : P.IsEfficient)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ (B : (n : ℕ) → RandomizedROAdversary (List Bool) (BitString (P.msgLen n))
        (BitString (P.coinLen n)) (P.Ciphertext n) (BitString (keyLen n))) (q : ℕ → ℕ),
      PolynomiallyBounded q ∧ (∀ n, (B n).FullQueryBounds (q n) (q n) (q n)) ∧
      (P.CiphertextFits → ∀ n,
        (∀ b, ProbComp.eval (P.romIndCcaGameWord keyLen A b n) =
          ProbComp.eval ((B n).play (P.finiteScheme keyLen n).roIndCcaGame b)) ∧
        Encryption.advantage (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
            (P.romCpaReductionWord keyLen A)) n =
          Experiment.advantage
            ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
              ((P.finiteScheme keyLen n).romCpaReduction (B n)) false)
            ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
              ((P.finiteScheme keyLen n).romCpaReduction (B n)) true) ∧
        (∀ b, ProbComp.eval (P.romIndCcaBotGameWord keyLen A b n) =
          ProbComp.eval ((B n).play (P.finiteScheme keyLen n).roIndCcaBotGame b)) ∧
        Encryption.advantage (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt
            (P.romBotCpaReductionWord keyLen A)) n =
          Experiment.advantage
            ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
              ((P.finiteScheme keyLen n).romBotCpaReduction (B n)) false)
            ((P.finitePKE n).toPKE.cpaExperiment (fun _ _ _ => true)
              ((P.finiteScheme keyLen n).romBotCpaReduction (B n)) true)) := by
  obtain ⟨k, Control, -, machine, c, d, keyC, keyD, hrun⟩ := exists_savedCoins hP hkeyLen hA
  refine ⟨fun n => P.savedCoinAdversary keyLen machine c d keyC keyD n,
    savedCoinBudget c d keyC keyD, polynomiallyBounded_savedCoinBudget c d keyC keyD,
    fun n => savedCoinAdversary_fullQueryBounds machine c d keyC keyD n, fun hfit n =>
      ⟨fun b => eval_romIndCcaGameWord_eq hfit machine c d keyC keyD (hrun n) b, ?_,
        fun b => eval_romIndCcaBotGameWord_eq hfit machine c d keyC keyD (hrun n) b, ?_⟩⟩
  · simp only [Encryption.advantage, Experiment.advantage,
      eval_gameOn_romCpaReductionWord_eq hfit machine c d keyC keyD (hrun n)]
  · simp only [Encryption.advantage, Experiment.advantage,
      eval_gameOn_romBotCpaReductionWord_eq hfit machine c d keyC keyD (hrun n)]

/-! ### Direct uniform strict-PPT certificates for the typed FO IND-CPA reductions -/

/-- Canonical word encoding of the parameter-indexed first-stage output `(n, (⟨m₀, m₁⟩, (pk, m')))`
of `Scheme.romFilterCpaReduction` on `P.finiteScheme`: encodes `n` in unary paired with the
word-level `Encryption.encChoiceOut encBits` encoding. -/
def encFiniteChooseOut (P : WordPKE) :
    (Σ n : ℕ, MessagePair (BitString (P.msgLen n)) × (List Bool × BitString (P.msgLen n))) ↪
      List Bool where
  toFun
    | ⟨n, (mp, (pk, m'))⟩ =>
      encProd encUnary (Encryption.encChoiceOut encBits)
        (n, { msg₀ := List.ofFn mp.msg₀, msg₁ := List.ofFn mp.msg₁,
              state := encProd encBits encBits (pk, List.ofFn m') })
  inj' := by
    rintro ⟨n₁, ⟨⟨m₀, m₁⟩, ⟨pk₁, m'₁⟩⟩⟩ ⟨n₂, ⟨⟨m₀', m₁'⟩, ⟨pk₂, m'₂⟩⟩⟩ h
    rcases Prod.mk.inj ((encProd encUnary (Encryption.encChoiceOut encBits)).injective h) with
      ⟨rfl, hch⟩
    cases List.ofFn_injective (congrArg (fun c => c.msg₀) hch)
    cases List.ofFn_injective (congrArg (fun c => c.msg₁) hch)
    rcases Prod.mk.inj ((encProd encBits encBits).injective (congrArg (fun c => c.state) hch)) with
      ⟨rfl, hm'⟩
    cases List.ofFn_injective hm'
    rfl

/-- Canonical word encoding of the parameter-indexed second-stage input `(n, (pk, m₁), cStar)` of
`Scheme.romFilterCpaReduction` on `P.finiteScheme`: encodes
`(n, encProd encBits encBits (pk, List.ofFn m₁), cStar.val)` via `Encryption.encGuessInput`. -/
def encFiniteGuessIn (P : WordPKE) :
    (Σ n : ℕ, (List Bool × BitString (P.msgLen n)) × P.Ciphertext n) ↪ List Bool where
  toFun
    | ⟨n, ((pk, m₁), cStar)⟩ =>
      Encryption.encGuessInput (n, encProd encBits encBits (pk, List.ofFn m₁), cStar.val)
  inj' := by
    rintro ⟨n₁, ⟨⟨pk₁, m₁⟩, c₁⟩⟩ ⟨n₂, ⟨⟨pk₂, m₂⟩, c₂⟩⟩ h
    rcases Prod.mk.inj (Encryption.encGuessInput.injective h) with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hst, hc⟩
    rcases Prod.mk.inj ((encProd encBits encBits).injective hst) with ⟨rfl, hm⟩
    cases List.ofFn_injective hm
    cases Subtype.ext hc
    rfl

/-- Ciphertext-clipped view of `P`: identical to `P` except `encDet` projects outputs into
`Ciphertext n` via `toCiphertext`, so ciphertexts fit unconditionally for every public key while
inducing the exact same `finitePKE n` and `finiteScheme keyLen n`. -/
private def clip (P : WordPKE) : WordPKE where
  msgLen := P.msgLen
  coinLen := P.coinLen
  ctLen := P.ctLen
  keyGen := P.keyGen
  encDet n pk m r := (P.toCiphertext n (P.encDet n pk m r)).val
  dec := P.dec

private theorem clip_encDet_le (P : WordPKE) (n : ℕ) (pk m r : List Bool) :
    (P.clip.encDet n pk m r).length ≤ P.clip.ctLen n :=
  (P.toCiphertext n _).property

private theorem clip_finitePKE (P : WordPKE) (n : ℕ) : P.clip.finitePKE n = P.finitePKE n := by
  simp only [finitePKE, clip]
  exact congrArg (ExplicitCoinPKE.mk _ _ · _)
    (funext fun _ => funext fun _ => funext fun _ =>
      Subtype.ext (toCiphertext_val (P.toCiphertext n _).property))

private theorem clip_finiteScheme (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) :
    P.clip.finiteScheme keyLen n = P.finiteScheme keyLen n :=
  congrArg (Scheme.mk · _ _) (clip_finitePKE P n)

private theorem clip_typedQuery (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) :
    P.clip.typedQuery keyLen n = P.typedQuery keyLen n := by
  funext op w
  cases op with
  | G => rfl
  | H =>
    have hh : P.clip.typedHQuery n w = P.typedHQuery n w := by
      simp only [typedHQuery, isHQuery, toCiphertext, clip]
      rcases hQueryDecoder.decode w with ⟨b, m, c⟩
      split_ifs <;> rfl
    simp only [typedQuery, hh]
    cases P.typedHQuery n w <;> rfl
  | decaps => rfl

private theorem IsEfficient.clip {P : WordPKE} (hP : P.IsEfficient) : P.clip.IsEfficient where
  msgLen := hP.msgLen
  coinLen := hP.coinLen
  ctLen := hP.ctLen
  keyGen := hP.keyGen
  encDet := by
    have _ := hP.encDet
    have _ := hP.ctLen
    refine (by realize_ppt : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool × List Bool =>
          if (P.encDet x.1 x.2.1 x.2.2.1 x.2.2.2).length ≤ P.ctLen x.1 then
            P.encDet x.1 x.2.1 x.2.2.1 x.2.2.2
          else [])
        encEncDetInput encBits).of_enc_eq fun ⟨n, pk, m, r⟩ => congrArg encBits ?_
    simp only [WordPKE.clip, toCiphertext, apply_dite Subtype.val, dite_eq_ite]
  dec := hP.dec

/-- Word-level saved-coin replay program matching `savedCoinAdversary`: samples a uniform tape of
`savedCoinBudget c d keyC keyD n` bits and replays `machine` with word queries whenever the
challenge word fits within `keyC * (n + 1) ^ keyD`. -/
private noncomputable def savedCoinWordAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ) :
    ℕ → List Bool → FunctionOracleComp CCAOp Bool :=
  fun n ch => do
    let tape ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    if ch.length ≤ keyC * (n + 1) ^ keyD then
      Decoder.bool.decode <$> machine.runCoins (fun op w => ProbOracleComp.query (op, w))
        (tape.take (c * ((encProd encUnary encBits (n, ch)).length + 1) ^ d))
        (encProd encUnary encBits (n, ch))
    else pure false

private theorem isOraclePPT_savedCoinWordAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ) :
    IsOraclePPT encBool (savedCoinWordAdversary machine c d keyC keyD) := by
  have _ := Decoder.bool.computableInPolyTime
  realize_ppt [savedCoinWordAdversary]

private theorem isPPTOn_romFilterCpaReduction_of_word {P : WordPKE} {keyLen : ℕ → ℕ}
    {test : ℕ → List Bool → List (List Bool × List Bool) → List Bool → Bool}
    {test' : (n : ℕ) → List Bool → List (BitString (P.msgLen n) × BitString (P.coinLen n)) →
      P.Ciphertext n → Bool}
    (htest : ∀ n pk (gCache : List (BitString (P.msgLen n) × BitString (P.coinLen n)))
      (c : P.Ciphertext n),
      test n pk (gCache.map fun e => (List.ofFn e.1, List.ofFn e.2)) c.val = test' n pk gCache c)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp)
    (c d keyC keyD : ℕ)
    (hword : (P.clip.romFilterCpaReductionWord keyLen test
      (savedCoinWordAdversary machine c d keyC keyD)).IsPPT encBits) :
    IsPPTOn (encProd encUnary encBits) (encFiniteChooseOut P) (fun ⟨n, pk⟩ =>
        (fun out => ⟨n, out⟩) <$>
          ((P.finiteScheme keyLen n).romFilterCpaReduction (test' n)
            (P.savedCoinAdversary keyLen machine c d keyC keyD n)).choose pk) ∧
      IsPPTOn (encFiniteGuessIn P) encBool (fun ⟨n, state, cStar⟩ =>
        ((P.finiteScheme keyLen n).romFilterCpaReduction (test' n)
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)).guess state cStar) := by
  refine ⟨?_, ?_⟩
  · have _ := hword.choose
    refine (by realize_ppt : IsPPTOn (encProd encUnary encBits)
        (encProd encUnary (Encryption.encChoiceOut encBits))
        (fun p => (fun ch => (p.1, ch)) <$>
          (P.clip.romFilterCpaReductionWord keyLen test
            (savedCoinWordAdversary machine c d keyC keyD)).choose p.1 p.2)).congr_enc
      id (fun _ => rfl) fun ⟨n, pk⟩ => ?_
    simp only [id_eq, romFilterCpaReductionWord, Scheme.romFilterCpaReduction, clip,
      finiteScheme_sampleMsg, encFiniteChooseOut,
      BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn, pmf_norm]
    rfl
  · refine hword.guess.congr_enc
      (fun ⟨n, (pk, m₁), cStar⟩ =>
        (n, encProd encBits encBits (pk, List.ofFn m₁), cStar.val))
      (fun ⟨_, _, _⟩ => rfl) fun ⟨n, (pk, m₁), cStar⟩ => ?_
    simp only [romFilterCpaReductionWord, simFilterWordHit, Scheme.romFilterCpaReduction,
      Scheme.simFilterHit, savedCoinWordAdversary, savedCoinAdversary,
      Decoder.decode_enc, finiteScheme_sampleKey, BitString.eval_sampleList,
      BitString.uniformList_eq_map_ofFn, ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kStar _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun tape _ => ?_
    by_cases hlen :
        (Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)).length ≤ keyC * (n + 1) ^ keyD
    · simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_map, OracleComp.interpret_map,
        StateT.run_map, ProbComp.eval_map]
      have hstep := represents_simFilterWordHandler (P := P.clip) (keyLen := keyLen)
        test (test' n) pk cStar (fun m r _ _ => P.clip_encDet_le n pk m r)
        (fun st ct => htest n pk st.gCache ct)
      rw [P.clip_finiteScheme keyLen n] at hstep
      have hrun := run_runCoins_typedQuery (P := P.clip) (keyLen := keyLen) n
        (simRep P.clip keyLen n)
        ((P.finiteScheme keyLen n).simFilterHandler (test' n pk) pk cStar)
        (P.clip.simFilterWordHandler keyLen test n pk cStar.val) hstep machine
        ((List.ofFn tape).take (c * ((encProd encUnary encBits
          (n, Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val))).length + 1) ^ d))
        (encProd encUnary encBits
          (n, Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val))) {}
      rw [show ({} : SimState (List Bool) (List Bool) (List Bool) (List Bool)) =
          simRep P.clip keyLen n {} from rfl, ← hrun, P.clip_typedQuery keyLen n]
      simp only [Prod.map_apply, id_eq, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ =>
        congrArg (fun b => PMF.pure (encBool b))
          (lookup_simRep_isSome (P := P.clip) (keyLen := keyLen) n x.2 m₁).symm
    · simp only [hlen, ↓reduceIte, ProbOracleComp.runWith_pure, OracleComp.interpret_pure,
        StateT.run_pure, ProbComp.eval_pure, pmf_norm, List.lookup_nil, Option.isSome_none]

/-- **Direct uniform strict-PPT certificate for `Scheme.romFilterCpaReduction`** on
`P.finiteScheme` and `P.savedCoinAdversary`: whenever `P` is efficient, `keyLen` and the word
filter `test` are polynomial-time computable, and `test` agrees with the typed filter `test'` on
represented `G` caches, both stages of `(P.finiteScheme keyLen n).romFilterCpaReduction (test' n)
(P.savedCoinAdversary keyLen machine c d keyC keyD n)` are uniform strict PPT. -/
theorem IsEfficient.isPPTOn_romFilterCpaReduction {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {test : ℕ → List Bool → List (List Bool × List Bool) → List Bool → Bool}
    {test' : (n : ℕ) → List Bool → List (BitString (P.msgLen n) × BitString (P.coinLen n)) →
      P.Ciphertext n → Bool}
    (htestPoly : ComputableInPolyTime (fun (n, pk, cache, c) => test n pk cache c)
      encFilterInput encBool)
    (htest : ∀ n pk (gCache : List (BitString (P.msgLen n) × BitString (P.coinLen n)))
      (c : P.Ciphertext n),
      test n pk (gCache.map fun e => (List.ofFn e.1, List.ofFn e.2)) c.val = test' n pk gCache c)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ) :
    IsPPTOn (encProd encUnary encBits) (encFiniteChooseOut P) (fun ⟨n, pk⟩ =>
        (fun out => ⟨n, out⟩) <$>
          ((P.finiteScheme keyLen n).romFilterCpaReduction (test' n)
            (P.savedCoinAdversary keyLen machine c d keyC keyD n)).choose pk) ∧
      IsPPTOn (encFiniteGuessIn P) encBool (fun ⟨n, state, cStar⟩ =>
        ((P.finiteScheme keyLen n).romFilterCpaReduction (test' n)
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)).guess state cStar) :=
  isPPTOn_romFilterCpaReduction_of_word htest machine c d keyC keyD
    (hP.clip.isPPT_romFilterCpaReductionWord hkeyLen htestPoly
      (isOraclePPT_savedCoinWordAdversary machine c d keyC keyD))

/-- **Direct uniform strict-PPT certificate for `Scheme.romCpaReduction`** (`FO-notbot`) on
`P.finiteScheme` and `P.savedCoinAdversary`. -/
theorem IsEfficient.isPPTOn_romCpaReduction {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ) :
    IsPPTOn (encProd encUnary encBits) (encFiniteChooseOut P) (fun ⟨n, pk⟩ =>
        (fun out => ⟨n, out⟩) <$>
          ((P.finiteScheme keyLen n).romCpaReduction
            (P.savedCoinAdversary keyLen machine c d keyC keyD n)).choose pk) ∧
      IsPPTOn (encFiniteGuessIn P) encBool (fun ⟨n, state, cStar⟩ =>
        ((P.finiteScheme keyLen n).romCpaReduction
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)).guess state cStar) :=
  hP.isPPTOn_romFilterCpaReduction hkeyLen (test := fun _ _ _ _ => true)
    (ComputableInPolyTime.const true) (fun _ _ _ _ => rfl) machine c d keyC keyD

/-- **Direct uniform strict-PPT certificate for `Scheme.romBotCpaReduction`** (`FO^⊥`) on
`P.finiteScheme` and `P.savedCoinAdversary`. -/
theorem IsEfficient.isPPTOn_romBotCpaReduction {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control CCAOp) (c d keyC keyD : ℕ) :
    IsPPTOn (encProd encUnary encBits) (encFiniteChooseOut P) (fun ⟨n, pk⟩ =>
        (fun out => ⟨n, out⟩) <$>
          ((P.finiteScheme keyLen n).romBotCpaReduction
            (P.savedCoinAdversary keyLen machine c d keyC keyD n)).choose pk) ∧
      IsPPTOn (encFiniteGuessIn P) encBool (fun ⟨n, state, cStar⟩ =>
        ((P.finiteScheme keyLen n).romBotCpaReduction
          (P.savedCoinAdversary keyLen machine c d keyC keyD n)).guess state cStar) :=
  isPPTOn_romFilterCpaReduction_of_word
    (test := fun n => Scheme.simBotCheck (P.clip.toExplicitCoin n))
    (test' := fun n => Scheme.simBotCheck (P.finiteScheme keyLen n).pke)
    (fun n pk gCache ct => by
      have hbot := simBotCheck_simRep (P := P.clip) (keyLen := keyLen)
        (fun m r _ _ => P.clip_encDet_le n pk m r)
        ({ gCache := gCache, hCache := [], hqCache := [] } :
          SimState (BitString (P.clip.msgLen n)) (BitString (P.clip.coinLen n))
            (P.clip.Ciphertext n) (BitString (keyLen n))) ct
      rwa [P.clip_finitePKE n] at hbot)
    machine c d keyC keyD
    (hP.clip.isPPT_romBotCpaReductionWord hkeyLen
      (isOraclePPT_savedCoinWordAdversary machine c d keyC keyD))

end WordPKE

end Cslib.Crypto.Protocols.FujisakiOkamoto
