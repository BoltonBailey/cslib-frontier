/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract -- shake: keep
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Forking -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Data.List.GetD

/-!
# Word-level LSAG unforgeability and linkability in the random-oracle model

This module formalizes an **unregistered intermediate step** toward Liu, Wei, and Wong (*Linkable
Spontaneous Anonymous Group Signature for Ad Hoc Groups*, ACISP 2004, tracked in `#5293`, `#640`),
defining asymptotic word-level EUF-CMA unforgeability (`LSAGFixedBaseHonestRingEufCmaSecure`) and
computational `t`-linkability (`LSAGFixedBaseWitnessedLinkableSecure`) for word-level LSAG
signatures (`Cslib.Crypto.DecodablePrimeOrderGroupFamily`) in the shared word random-oracle model,
and proving both under `PrimeOrderGroupFamily.DiscreteLog`.

## Scope and proof structure

Both theorems are proved by one unified strict-PPT two-pass forking reduction building on
`Cslib.OracleComp.forkingAlgorithm`:

1. **Shared ROM world**: Channel `true` evaluates a lazily sampled `m`-bit random oracle
   (`lsagHashStep`), and channel `false` runs `lsagSignWord` using the secret key of an honest
   member `pk ∈ pkList` in an ad-hoc canonical ring.
2. **Ideal signing simulation**: When `h = β • g`, every honest key image satisfies
   `sk • h = β • pk`, so `lsagSignIdeal` simulates `Sign` queries without secret keys while
   programming fresh random-oracle entries (`closeTo_bind_lsagRestrictedWordROHandler_ideal`).
3. **Two-equation forking extraction**: For any cyclic verification walk `(x₀, …, x_{L-1})`,
   some index `k*` satisfies `pos((k* + 1) % L) ≤ pos(k*)`. Forking at `pos(k*)` aligns both the
   commitments `(A, B)` and distinct challenges `(c₁, c₂)` at index `(k* + 1) % L`, extracting
   `sk_ext` with `ring[t] = sk_ext • g` and `I = sk_ext • h`.
4. **EUF-CMA & Linkability**: EUF-CMA freshness forbids `Sign`-programmed verification queries,
   forcing `ring[t] ∈ pkList`. In linkability, `sigs.length > corruptKeys.length +
   signedHonestKeys.dedup.length` guarantees an unaccounted key image `I ∉ KnownKeyImages`, which
   rules out both `Sign`-programmed verification queries and corrupted keys in `corruptKeys`,
   again forcing `ring[t] ∈ pkList`.
5. **Model scope vs. Liu–Wei–Wong (2004, tracked in `#5293`, `#640`):** Unlike full ad-hoc ring
   EUF-CMA with an adaptive `Corrupt` oracle, `lsagEufCmaAccept` restricts forged rings to honest
   setup keys (`fg.ring.all (fun pk => pkList.contains pk)` from `lsagKeysGen`, with no `Corrupt`
   oracle), and `lsagLinkabilityAccept` uses adversary-supplied witnessed `(pk, sk)` pairs chosen
   at game end (`lsagValidCorruptPairs`) over `pkList ∪ corruptPks`. Moreover, the linkability tag
   base `h` is sampled once at setup (`lsagTagBaseGen`) rather than hashed per ring as `H₂(ring)`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGOracleState`, `lsagWordROHandler`,
  `lsagRestrictedWordROHandler`: shared stateful `Hash` / `Sign` random-oracle handler.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagGenericDLAdversary`: unified two-pass forking
  discrete-logarithm extractor targeting `lsagEufCmaGame` or `lsagLinkabilityGame`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagEufCmaAccept`, `lsagEufCmaGame`,
  `LSAGFixedBaseHonestRingEufCmaSecure`: word-level LSAG honest-ring, fixed-tag-base EUF-CMA
  unforgeability game and asymptotic security.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAllUnlinked`, `lsagValidCorruptPairs`,
  `lsagLinkabilityAccept`, `lsagLinkabilityGame`, `LSAGFixedBaseWitnessedLinkableSecure`: word-level
  LSAG fixed-tag-base `t`-linkability predicates, game, and asymptotic security with
  adversary-supplied witnessed `(pk, sk)` pairs.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_lsagGenericDLAdversary`: uniform
  strict-PPT certificate for `lsagGenericDLAdversary`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagEufCmaGame_succProb_le`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagLinkabilityGame_succProb_le`: intermediate
  non-asymptotic fixed-tag-base reduction bounds for concrete `MultiTapePTM.runOracle`
  realizations (`#5285`, `#5293`, `#640`).
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.lsagFixedBaseHonestRingEufCmaSecure`:
  word-level LSAG honest-ring, fixed-tag-base EUF-CMA unforgeability in the shared random-oracle
  model under `PrimeOrderGroupFamily.DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.lsagFixedBaseWitnessedLinkableSecure`:
  word-level LSAG fixed-tag-base computational `t`-linkability (against adversary-supplied witnessed
  `(pk, sk)` pairs) in the shared random-oracle model under `PrimeOrderGroupFamily.DiscreteLog`.

## References

This formalization provides intermediate word-level security theorems toward Liu, Wei, and Wong
(ACISP 2004) without registering additional assumptions or bibliographic entries.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Fork-pass data structures and framed encodings -/

/-- One recorded entry in the native forking random-oracle table. `tag = 0` marks entries
programmed by simulated `Sign` calls; `tag = pos + 1` marks `Hash` queries at index `pos`. -/
@[ext]
private structure WordLSAGForkEntry where
  /-- Queried input word (`lsagHashPointWord`). -/
  point : List Bool
  /-- Cached `m`-bit digest word. -/
  ans : List Bool
  /-- One-based external `Hash` index (`0` if programmed by `Sign`). -/
  tag : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkEntry`. -/
private enc_structure encWordLSAGForkEntry : WordLSAGForkEntry where
  point : encBits, ans : encBits, tag : encUnary

/-- Presampled coins `(sWords, cWords)` consumed by one simulated `Sign` call. -/
@[ext]
private structure WordLSAGSignBank where
  /-- `maxRing` canonical response scalar words. -/
  sWords : List (List Bool)
  /-- `maxRing` `m`-bit challenge words. -/
  cWords : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGSignBank`. -/
private enc_structure encWordLSAGSignBank : WordLSAGSignBank where
  sWords : (encList encBits), cWords : (encList encBits)

/-- Native stateful replay state used inside `lsagForkStep`. -/
@[ext]
private structure WordLSAGForkState where
  /-- Random-oracle table mapping query words to digests and tags. -/
  table : List WordLSAGForkEntry
  /-- Signed `(ring, msg)` pairs recorded during adversary execution. -/
  signedPairs : List (List (List Bool) × List Bool)
  /-- Honest public keys queried via `Sign`. -/
  signedHonestKeys : List (List Bool)
  /-- Number of simulated `Sign` queries consumed so far. -/
  simIdx : ℕ
  /-- Number of fresh external `Hash` answers consumed so far. -/
  hashCount : ℕ
  /-- Total oracle calls handled so far. -/
  used : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkState`. -/
private enc_structure encWordLSAGForkState : WordLSAGForkState where
  table : (encList encWordLSAGForkEntry),
  signedPairs : (encList (encProd (encList encBits) encBits)),
  signedHonestKeys : (encList encBits),
  simIdx : encUnary, hashCount : encUnary, used : encUnary

/-- Pre-sampled banks supplying ideal `Sign` transcripts and external `Hash` answers. -/
@[ext]
private structure WordLSAGForkBanks where
  /-- Pre-sampled `Sign` simulation banks (one per adversary call). -/
  simBanks : List WordLSAGSignBank
  /-- Pre-sampled `m`-bit external `Hash` answer words. -/
  answers : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkBanks`. -/
private enc_structure encWordLSAGForkBanks : WordLSAGForkBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits)

/-- Public and guessed parameters passed to one native forking pass. -/
@[ext]
private structure WordLSAGForkContext (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Challenge bit width `m`. -/
  chalBits : ℕ
  /-- Encoded linkability tag base `h`. -/
  tagBase : List Bool
  /-- Honest public key list `pkList`. -/
  pkList : List (List Bool)
  /-- Scalar word for `β` where `h = β • g`. -/
  beta : ℕ
  /-- Ring length bound on decoded verification targets. -/
  maxVerify : ℕ
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ

/-- Framed word encoding of `WordLSAGForkContext F`. -/
private enc_structure encWordLSAGForkContext (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGForkContext F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary,
  tagBase : encBits, pkList : (encList encBits), beta : encNat,
  maxVerify : encUnary, kStarGuess : encUnary, qNextGuess : encUnary

/-- Complete input tuple for `lsagForkRun` and `lsagGenericForkPass`. -/
@[ext]
private structure WordLSAGForkPassInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Replay context and guessed indices. -/
  ctx : WordLSAGForkContext F
  /-- Guarded saved-coin tape prefix of the adversary machine. -/
  coins : List Bool
  /-- Pre-sampled simulation and answer banks. -/
  banks : WordLSAGForkBanks

/-- Framed word encoding of `WordLSAGForkPassInput F`. -/
private enc_structure encWordLSAGForkPassInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGForkPassInput F where
  ctx : (encWordLSAGForkContext F), coins : encBits, banks : encWordLSAGForkBanks

/-- Output emitted by a native forking pass for discrete-log extraction. -/
@[ext]
private structure WordLSAGForkOut where
  /-- Encoded fork position (`0` = reject, `j + 1` = fork at index `j`). -/
  forkCode : ℕ
  /-- Target public key extracted at `(k* + 1) % L`. -/
  pkTarget : List Bool
  /-- Signature key image word `I`. -/
  keyImage : List Bool
  /-- Response scalar word `s_{(k* + 1) % L}`. -/
  sTarget : List Bool
  /-- Challenge bit word `c_{(k* + 1) % L}`. -/
  cNext : List Bool
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkOut`. -/
private enc_structure encWordLSAGForkOut : WordLSAGForkOut where
  forkCode : encUnary, pkTarget : encBits, keyImage : encBits,
  sTarget : encBits, cNext : encBits

namespace DecodablePrimeOrderGroupFamily

/-! ### Shared Word-ROM games: EUF-CMA and computational linkability -/

/-- Lazily sample or retrieve an `m`-bit random-oracle digest on list cache `table`. -/
@[expose] noncomputable def lsagHashStep (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    PMF (List Bool × List (List Bool × List Bool)) :=
  match table.lookup x with
  | some ans => PMF.pure (ans, table)
  | none =>
    (PMF.uniformOfFintype (BitString m)).map fun c =>
      let ans := List.ofFn c
      (ans, (x, ans) :: table)

/-- Framed word encoding of an LSAG random-oracle lookup table. -/
abbrev encLSAGROTable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Shared oracle state for LSAG word-ROM games. -/
@[ext]
structure LSAGOracleState where
  /-- Random-oracle query cache. -/
  table : List (List Bool × List Bool) := []
  /-- `(ring, msg)` pairs submitted to `Sign`. -/
  signedPairs : List (List (List Bool) × List Bool) := []
  /-- Honest public keys signed for via `Sign`. -/
  signedHonestKeys : List (List Bool) := []
  deriving DecidableEq

/-- Framed word encoding of `LSAGOracleState`. -/
enc_structure encLSAGOracleState : LSAGOracleState where
  table : encLSAGROTable,
  signedPairs : (encList (encProd (encList encBits) encBits)),
  signedHonestKeys : (encList encBits)

variable (F : DecodablePrimeOrderGroupFamily)

/-- Shared word-ROM handler: channel `true` answers `Hash`, channel `false` decodes
`WordLSAGSignReq` and runs `lsagSignWord` using the secret key of an honest member in
`keyPairs`. -/
@[expose] noncomputable def lsagWordROHandler (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (keyPairs : List (List Bool × List Bool)) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStep m x st.table
    return (res.1, { st with table := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      match keyPairs.find? (fun p => p.1 == pk) with
      | some (_, skWord) => do
        let run ← ProbOracleComp.runWith
          (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          (F.lsagSignWord n d m hWord req.ring req.msg req.signerIdx skWord) st.table
        return (encWordLSAGSig run.1,
          { table := run.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      | none => PMF.pure ([], st)
    else
      PMF.pure ([], st)

/-- Restricted word-ROM handler identical to `lsagWordROHandler`, except `Sign` queries whose
signer public key satisfies `forbid` return `([], st)` without oracle queries or signing. -/
@[expose] noncomputable def lsagRestrictedWordROHandler (n : ℕ) (d : F.Desc) (m : ℕ)
    (hWord : List Bool) (keyPairs : List (List Bool × List Bool)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => F.lsagWordROHandler n d m hWord keyPairs (true, x) st
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else F.lsagWordROHandler n d m hWord keyPairs (false, reqWord) st

/-- When `forbid` is identically `false`, `lsagRestrictedWordROHandler` equals
`lsagWordROHandler`. -/
theorem lsagRestrictedWordROHandler_false (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (keyPairs : List (List Bool × List Bool)) :
    F.lsagRestrictedWordROHandler n d m hWord keyPairs (fun _ => false) =
      F.lsagWordROHandler n d m hWord keyPairs := by
  funext ⟨b, _⟩ st
  cases b <;> simp [lsagRestrictedWordROHandler]

/-- EUF-CMA acceptance check on decoded forgery `fg` and final oracle state `st`, restricting
forged rings to honest setup keys (`pkList`) with no unqueried honest `(ring, msg)` reuse. -/
@[expose] def lsagEufCmaAccept (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGOracleState) (verifyOk : Bool) : Bool :=
  verifyOk && fg.ring.all (fun pk => pkList.contains pk) &&
    !st.signedPairs.contains (fg.ring, fg.msg)

/-- Word-level LSAG EUF-CMA security game in the shared random-oracle model. -/
@[expose] noncomputable def lsagEufCmaGame (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (F.lsagVerifyWord d (chalBits n) hWord res.1.ring res.1.msg res.1.sig) res.2.table
  return lsagEufCmaAccept pkList res.1 res.2 ver.1

/-- Asymptotic word-level LSAG honest-ring, fixed-tag-base EUF-CMA unforgeability against uniform
oracle-PPT adversaries (with adaptive `Hash` and `Sign` queries on honest `pkList`, no `Corrupt`
oracle, fixed setup tag base `h` vs. `H₂(ring)`, and forged rings restricted to `pkList`;
intermediate step toward Liu–Wei–Wong, ACISP 2004, `#5293`, `#640`). -/
@[expose] def LSAGFixedBaseHonestRingEufCmaSecure (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) : Prop :=
  ∀ program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge,
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge program →
    Negligible fun n => Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n)

/-- Pairwise unlinked predicate across a list of LSAG signatures (`keyImage` distinctness). -/
@[expose] def lsagAllUnlinked : List WordLSAGSig → Bool
  | [] => true
  | sig :: rest => rest.all (fun other => !lsagLinkWord sig other) && lsagAllUnlinked rest

/-- Check that every `(pk, skWord)` in `corruptKeys` is a valid canonical keypair `pk = sk • g`.
-/
@[expose] def lsagValidCorruptPairs (d : F.Desc)
    (corruptKeys : List (List Bool × List Bool)) : Bool :=
  corruptKeys.all fun (pk, skWord) =>
    F.lsagIsScalarWord d skWord &&
      (pk == F.smul (d, ofBits skWord, F.encode d (F.generator d)))

/-- Linkability acceptance check: valid corruptions, all signatures verify with rings drawn from
`pkList ∪ corruptKeys`, all pairwise unlinked, and `sigs.length > #corrupt + #signedHonest`. -/
@[expose] def lsagLinkabilityAccept (d : F.Desc) (pkList : List (List Bool))
    (out : WordLSAGLinkOut) (st : LSAGOracleState) (verifies : List Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys &&
    (verifies.length == out.sigs.length) &&
    verifies.all id &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

/-- Word-level LSAG computational `t`-linkability game in the shared random-oracle model. -/
@[expose] noncomputable def lsagLinkabilityGame (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (res.1.sigs.mapM fun fg =>
      F.lsagVerifyWord d (chalBits n) hWord fg.ring fg.msg fg.sig)
    res.2.table
  return F.lsagLinkabilityAccept d pkList res.1 res.2 ver.1

/-- Asymptotic word-level LSAG fixed-tag-base `t`-linkability against uniform oracle-PPT
adversaries with adversary-supplied witnessed `(pk, sk)` pairs chosen at game end
(`lsagValidCorruptPairs` over `pkList ∪ corruptPks`, fixed `h` vs. `H₂(ring)`; intermediate step
toward Liu–Wei–Wong, ACISP 2004, `#5293`, `#640`). -/
@[expose] def LSAGFixedBaseWitnessedLinkableSecure (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) : Prop :=
  ∀ program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut,
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut program →
    Negligible fun n =>
      Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n)

/-! ### Ideal signing simulation and bounded statistical closeness -/

/-- Build the `k` random-oracle query-answer pairs produced by an ideal signing simulation over
`sWords` (`k` canonical scalar words) and `cWords` (`k` `m`-bit challenge words). -/
@[expose] def lsagIdealEntries (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sWords cWords : List (List Bool)) :
    List (List Bool × List Bool) :=
  (List.range ring.length).map fun t =>
    let commit := F.lsagStepCommitWord d hWord keyImage
      (ring.getD t []) (sWords.getD t []) (cWords.getD t [])
    let x := lsagHashPointWord ring keyImage msg commit.1 commit.2
    let ans := cWords.getD ((t + 1) % ring.length) []
    (x, ans)

/-- Insert query-answer pairs into `table` only when absent, matching lazy RO caching. -/
@[expose] def lsagInsertFreshTable :
    List (List Bool × List Bool) → List (List Bool × List Bool) → List (List Bool × List Bool)
  | [], table => table
  | kv :: rest, table =>
    let tbl := match table.lookup kv.1 with
      | some _ => table
      | none => kv :: table
    lsagInsertFreshTable rest tbl

/-- Pure ideal LSAG signing using `(sWords, cWords)` coins and `keyImage` without any secret
key, returning the simulated word signature and updated random-oracle table. -/
@[expose] def lsagSignIdealWithCoins (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sWords cWords : List (List Bool))
    (table : List (List Bool × List Bool)) : WordLSAGSig × List (List Bool × List Bool) :=
  let entries := F.lsagIdealEntries d hWord keyImage ring msg sWords cWords
  (⟨keyImage, cWords.getD 0 [], sWords.take ring.length⟩, lsagInsertFreshTable entries table)

/-- Randomized ideal LSAG signing drawing uniform `ZMod (F.order d)` responses and uniform
`m`-bit challenges without secret keys. -/
@[expose] noncomputable def lsagSignIdeal (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (table : List (List Bool × List Bool)) :
    PMF (WordLSAGSig × List (List Bool × List Bool)) := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length
  let sWords := List.ofFn fun i => (sVec i).val.bits
  let cWords := List.ofFn fun i => List.ofFn (cVec i)
  return F.lsagSignIdealWithCoins d hWord keyImage ring msg sWords cWords table

/-- Ideal word-ROM handler replacing `lsagSignWord` with `lsagSignIdeal` using `I = β • pk`. -/
@[expose] noncomputable def lsagIdealROHandler (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStep m x st.table
    return (res.1, { st with table := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if pkList.contains pk then do
        let keyImage := F.smul (d, beta.val, pk)
        let res ← F.lsagSignIdeal d m hWord keyImage req.ring req.msg st.table
        return (encWordLSAGSig res.1,
          { table := res.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      else
        PMF.pure ([], st)
    else
      PMF.pure ([], st)

/-- Restricted ideal word-ROM handler identical to `lsagIdealROHandler`, except `Sign` queries
whose signer public key satisfies `forbid` return `([], st)`. -/
@[expose] noncomputable def lsagRestrictedIdealROHandler (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => F.lsagIdealROHandler d m hWord pkList beta (true, x) st
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else F.lsagIdealROHandler d m hWord pkList beta (false, reqWord) st

/-- When `forbid` is identically `false`, `lsagRestrictedIdealROHandler` equals
`lsagIdealROHandler`. -/
theorem lsagRestrictedIdealROHandler_false (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) :
    F.lsagRestrictedIdealROHandler d m hWord pkList beta (fun _ => false) =
      F.lsagIdealROHandler d m hWord pkList beta := by
  funext ⟨b, _⟩ st
  cases b <;> simp [lsagRestrictedIdealROHandler]

/-- Function-table representation of `LSAGOracleState` identifying permutation-equivalent
random-oracle tables. -/
@[ext]
private structure LSAGFuncState where
  /-- Functional view `x ↦ table.lookup x` of the random oracle. -/
  cache : List Bool → Option (List Bool)
  /-- Signed `(ring, msg)` pairs recorded during adversary execution. -/
  signedPairs : List (List (List Bool) × List Bool)
  /-- Honest public keys queried via `Sign`. -/
  signedHonestKeys : List (List Bool)

/-- Map `LSAGOracleState` to `LSAGFuncState`. -/
private def lsagStateToFunc (st : LSAGOracleState) : LSAGFuncState :=
  ⟨fun x => st.table.lookup x, st.signedPairs, st.signedHonestKeys⟩

section IdealSignSimulation

/-- Bounded functional random-oracle cache predicate: supported keys lie in a list of length
at most `bound`. -/
private def IsBoundedCache (bound : ℕ) (cache : List Bool → Option (List Bool)) : Prop :=
  ∃ keys : List (List Bool), keys.length ≤ bound ∧ ∀ x, x ∉ keys → cache x = none

private theorem isBoundedCache_empty : IsBoundedCache 0 (fun _ => none) :=
  ⟨[], le_rfl, fun _ _ => rfl⟩

private theorem isBoundedCache_mono {b₁ b₂ : ℕ} {c : List Bool → Option (List Bool)}
    (hb : b₁ ≤ b₂) (hc : IsBoundedCache b₁ c) : IsBoundedCache b₂ c :=
  let ⟨keys, hlen, hmiss⟩ := hc
  ⟨keys, hlen.trans hb, hmiss⟩

private theorem isBoundedCache_update {b : ℕ} {c : List Bool → Option (List Bool)}
    (hc : IsBoundedCache b c) (x v : List Bool) :
    IsBoundedCache (b + 1) (Function.update c x (some v)) := by
  rcases hc with ⟨keys, hlen, hmiss⟩
  refine ⟨x :: keys, by simp [hlen], fun y hy => ?_⟩
  simp only [List.mem_cons, not_or] at hy
  simpa only [Function.update_of_ne hy.1] using hmiss y hy.2

/-- Insert entries into a functional cache whenever absent. -/
private def lsagInsertFunc :
    List (List Bool × List Bool) → (List Bool → Option (List Bool)) →
      (List Bool → Option (List Bool))
  | [], cache => cache
  | kv :: rest, cache =>
    let cache' := match cache kv.1 with
      | some _ => cache
      | none => Function.update cache kv.1 (some kv.2)
    lsagInsertFunc rest cache'

private theorem lookup_lsagInsertFreshTable (entries table : List (List Bool × List Bool))
    (x : List Bool) :
    (lsagInsertFreshTable entries table).lookup x =
      lsagInsertFunc entries (fun y => table.lookup y) x := by
  induction entries generalizing table with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [lsagInsertFreshTable, lsagInsertFunc]
    cases hlu : table.lookup k with
    | some _ => exact ih table
    | none =>
      simpa only [Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate] using ih ((k, v) :: table)

/-! #### Ideal signing statistical closeness (`lsagSignWord` vs `lsagSignIdeal`) -/

/-- Functional random-oracle hash step mirroring `lsagHashStep` on `cache : List Bool → Option _`.
-/
private noncomputable def lsagHashStepFunc (m : ℕ) (x : List Bool)
    (cache : List Bool → Option (List Bool)) :
    PMF (List Bool × (List Bool → Option (List Bool))) :=
  match cache x with
  | some ans => PMF.pure (ans, cache)
  | none =>
    (PMF.uniformOfFintype (BitString m)).map fun c =>
      let ans := List.ofFn c
      (ans, Function.update cache x (some ans))

private theorem lsagHashStep_toFunc (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    (lsagHashStep m x table).map (Prod.map id fun tbl y => tbl.lookup y) =
      lsagHashStepFunc m x (fun y => table.lookup y) := by
  dsimp only [lsagHashStep, lsagHashStepFunc]
  cases hlu : table.lookup x with
  | some ans => simp [PMF.pure_map]
  | none =>
    rw [PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
    simp only [Function.comp_apply, Prod.map, id_eq]
    congr 1
    exact Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate x (List.ofFn c) table

/-- Replacing `lsagSignSampleCoins n d k` by exact uniform `(u, sVec)` modulo `F.order d` incurs
statistical distance at most `(k + 1) / 2 ^ n`. -/
private theorem closeTo_lsagSignSampleCoins_u (n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val)
      ((ProbComp.eval (F.sampleExp n d)).map (· % F.order d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have h := (F.closeTo_uniform_sampleExp n d).map ZMod.val
  rw [PMF.map_comp] at h
  have hrhs : (ProbComp.eval (F.sampleExp n d)).map
        (ZMod.val ∘ (Nat.cast : ℕ → ZMod (F.order d))) =
      (ProbComp.eval (F.sampleExp n d)).map (· % F.order d) := by
    congr 1 with s
    simp only [Function.comp_apply, ZMod.val_natCast]
  rwa [hrhs] at h

private theorem closeTo_lsagSignSampleCoins (n : ℕ) (d : F.Desc) (k : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          (u.val, List.ofFn fun i => (sVec i).val.bits))
      (ProbComp.eval (F.lsagSignSampleCoins n d k))
      (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hu := F.closeTo_lsagSignSampleCoins_u n d
  have hsItem : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun s => s.val.bits)
      (ProbComp.eval ((fun x => (x % F.order d).bits) <$> F.sampleExp n d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [PMF.map_comp, ProbComp.eval_map, Function.comp_def] using hu.map Nat.bits
  have hs : CloseTo
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map
        fun sVec => List.ofFn fun i => (sVec i).val.bits)
      (ProbComp.eval (OracleComp.replicate k
        ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)))
      (((k : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have h := CloseTo.iid_replicate hsItem k
    rw [PMF.iid_map, PMF.map_comp] at h
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, Function.comp_def] using h
  have hcomb := hu.bind (fun u _ => hs.map (u, ·))
  rw [lsagSignSampleCoins, ProbComp.eval_bind]
  have hlhsEval :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val).bind (fun u =>
        ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          List.ofFn fun i => (sVec i).val.bits).map (u, ·)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          (u.val, List.ofFn fun i => (sVec i).val.bits) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp]
    rfl
  have hrhsEval :
      ((ProbComp.eval (F.sampleExp n d)).map (· % F.order d)).bind (fun u =>
        (ProbComp.eval (OracleComp.replicate k
          ((fun x => (x % F.order d).bits) <$> F.sampleExp n d))).map (u, ·)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun u =>
        ProbComp.eval ((fun sWords => (u % F.order d, sWords)) <$>
          OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) := by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    rw [ProbComp.eval_map]
    rfl
  rw [hlhsEval, hrhsEval] at hcomb
  refine hcomb.mono (le_of_eq ?_)
  rw [← ENNReal.coe_add]; congr 1; rw [Nat.cast_add, Nat.cast_one, add_div]; ring

/-- Functional-cache execution of a deterministic signing loop step. -/
private noncomputable def lsagSignFuncStep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (signerIdx : ℕ) (sWords : List (List Bool))
    (state : ℕ × List Bool × List Bool) :
    StateT (List Bool → Option (List Bool)) PMF (ℕ × List Bool × List Bool) :=
  fun cache =>
    let (t, c, c0) := state
    let pos := (signerIdx + 1 + t) % ring.length
    let c0Next := if pos == 0 then c else c0
    let commit := F.lsagStepCommitWord d hWord keyImage
      (ring.getD pos []) (sWords.getD pos []) c
    let x := lsagHashPointWord ring keyImage msg commit.1 commit.2
    (lsagHashStepFunc m x cache).map fun (ans, cache') =>
      ((t + 1, ans.take m, c0Next), cache')

/-- Recursive functional-cache execution of `lsagSignLoop` matching `OracleComp.iterate`. -/
private noncomputable def lsagSignFuncLoop (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (sWords : List (List Bool)) :
    ℕ → ℕ × List Bool × List Bool → (List Bool → Option (List Bool)) →
      PMF ((ℕ × List Bool × List Bool) × (List Bool → Option (List Bool)))
  | 0, st, cache => PMF.pure (st, cache)
  | steps + 1, st, cache =>
    (lsagSignFuncStep F d m hWord keyImage ring msg signerIdx sWords st cache).bind
      fun (st', cache') =>
        lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords steps st' cache'

private theorem lsagSignFuncLoop_eq_runWith (m : ℕ) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (signerIdx : ℕ) (sWords : List (List Bool))
    {d : F.Desc} : ∀ (steps : ℕ) (init : ℕ × List Bool × List Bool)
      (table : List (List Bool × List Bool)),
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (OracleComp.iterate steps
          (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords) init) table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords steps init
        (fun y => table.lookup y)
  | 0, init, table => by simp [lsagSignFuncLoop, OracleComp.iterate]
  | steps + 1, init, table => by
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    have hstep :
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords init) table).map
          (Prod.map id fun tbl y => tbl.lookup y) =
        lsagSignFuncStep F d m hWord keyImage ring msg signerIdx sWords init
          (fun y => table.lookup y) := by
      dsimp only [lsagSignStep, lsagSignFuncStep]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
      rw [PMF.map_bind, ← lsagHashStep_toFunc, PMF.bind_map, PMF.map_comp]
      change (lsagHashStep _ _ _).bind _ = (lsagHashStep _ _ _).bind _
      congr 1 with a
      dsimp only [Function.comp_def, Prod.map, id_eq]
      rw [PMF.pure_map]
      rfl
    have hcont :
        (fun a : (ℕ × List Bool × List Bool) × List (List Bool × List Bool) =>
          (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
            (OracleComp.iterate steps
              (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords) a.1) a.2).map
            (Prod.map id fun tbl y => tbl.lookup y)) =
        fun a =>
          lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords steps a.1
            (fun y => a.2.lookup y) := by
      funext a
      exact lsagSignFuncLoop_eq_runWith m hWord keyImage ring msg signerIdx sWords steps a.1 a.2
    rw [hcont,
      show (fun a : (ℕ × List Bool × List Bool) × List (List Bool × List Bool) =>
          lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords steps a.1
            (fun y => a.2.lookup y)) =
        (fun a => lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords steps a.1 a.2) ∘
          Prod.map id (fun tbl y => tbl.lookup y) from funext fun ⟨_, _⟩ => rfl,
      ← PMF.bind_map, hstep]
    rfl

/-- Functional-cache execution of `lsagSignWord` given `(u : ℕ, sWords : List (List Bool))` after
`lsagSignPrecheck` passes. -/
private noncomputable def lsagSignWithCoinsFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (skWord : List Bool) (u : ℕ) (sWords : List (List Bool))
    (cache : List Bool → Option (List Bool)) :
    PMF (WordLSAGSig × (List Bool → Option (List Bool))) :=
  let keyImage := F.lsagKeyImage d hWord skWord
  let lhs0 := F.smul (d, u, F.encode d (F.generator d))
  let rhs0 := F.smul (d, u, hWord)
  let x0 := lsagHashPointWord ring keyImage msg lhs0 rhs0
  (lsagHashStepFunc m x0 cache).bind fun (ans0, cache1) =>
    let cStart := ans0.take m
    let c0Init := if signerIdx + 1 == ring.length then cStart else []
    (lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords
      (ring.length - 1) (0, cStart, c0Init) cache1).map fun ((_, cPi, c0Rest), cache') =>
      let c0 := if signerIdx == 0 then cPi else c0Rest
      let sPi := ((u + F.order d - (ofBits cPi * ofBits skWord) % F.order d) % F.order d).bits
      (⟨keyImage, c0, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩, cache')

private theorem lsagSignWord_toFunc {n : ℕ} {d : F.Desc} (m : ℕ) (hWord : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (signerIdx : ℕ) (skWord : List Bool)
    (hpre : F.lsagSignPrecheck d hWord ring signerIdx = true)
    (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagSignWord n d m hWord ring msg signerIdx skWord) table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      (ProbComp.eval (F.lsagSignSampleCoins n d ring.length)).bind fun (u, sWords) =>
        lsagSignWithCoinsFunc F d m hWord ring msg signerIdx skWord u sWords
          (fun y => table.lookup y) := by
  rw [lsagSignWord, ite_eq_left hpre]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  dsimp only [Function.comp_def, lsagSignWithCoinsFunc]
  rw [PMF.map_bind, PMF.bind_map, ← lsagHashStep_toFunc, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  dsimp only [Function.comp_def, Prod.map, id_eq]
  simp only [lsagSignLoop]
  rw [← lsagSignFuncLoop_eq_runWith, PMF.map_comp, PMF.map_comp]
  congr 1 with ⟨⟨_, _, _⟩, _⟩

/-- Deterministic functional-cache loop consuming pre-sampled `BitString m` values `cSeq`. -/
private def lsagSignDetLoop (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (sWords : List (List Bool)) :
    (steps : ℕ) → (Fin steps → BitString m) → ℕ × List Bool × List Bool →
      (List Bool → Option (List Bool)) →
      (ℕ × List Bool × List Bool) × (List Bool → Option (List Bool))
  | 0, _, st, cache => (st, cache)
  | steps + 1, cSeq, (t, c, c0), cache =>
    let pos := (signerIdx + 1 + t) % ring.length
    let c0Next := if pos == 0 then c else c0
    let commit := F.lsagStepCommitWord d hWord keyImage
      (ring.getD pos []) (sWords.getD pos []) c
    let x := lsagHashPointWord ring keyImage msg commit.1 commit.2
    let (ans, cache') := match cache x with
      | some a => (a, cache)
      | none =>
        let a := List.ofFn (cSeq 0)
        (a, Function.update cache x (some a))
    lsagSignDetLoop F d m hWord keyImage ring msg signerIdx sWords
      steps (Fin.tail cSeq) (t + 1, ans.take m, c0Next) cache'

private theorem lsagSignFuncLoop_eq_iid (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (sWords : List (List Bool)) : ∀ (steps : ℕ)
      (st : ℕ × List Bool × List Bool) (cache : List Bool → Option (List Bool)),
      lsagSignFuncLoop F d m hWord keyImage ring msg signerIdx sWords steps st cache =
        (PMF.iid (PMF.uniformOfFintype (BitString m)) steps).map fun cSeq =>
          lsagSignDetLoop F d m hWord keyImage ring msg signerIdx sWords steps cSeq st cache
  | 0, st, cache => by simp [lsagSignFuncLoop, lsagSignDetLoop, PMF.iid, PMF.pure_map]
  | steps + 1, (t, c, c0), cache => by
    dsimp only [lsagSignFuncLoop, lsagSignFuncStep, lsagSignDetLoop]
    rw [PMF.iid]
    change _ = PMF.map _ ((PMF.uniformOfFintype (BitString m)).bind fun a =>
      PMF.map (Fin.cons (α := fun _ => BitString m) a)
        (PMF.iid (PMF.uniformOfFintype (BitString m)) steps))
    rw [PMF.map_bind]
    cases hlu : cache (lsagHashPointWord ring keyImage msg
        (F.lsagStepCommitWord d hWord keyImage (ring.getD ((signerIdx + 1 + t) % ring.length) [])
          (sWords.getD ((signerIdx + 1 + t) % ring.length) []) c).1
        (F.lsagStepCommitWord d hWord keyImage (ring.getD ((signerIdx + 1 + t) % ring.length) [])
          (sWords.getD ((signerIdx + 1 + t) % ring.length) []) c).2) with
    | some a =>
      simp only [lsagHashStepFunc, hlu, PMF.pure_map, PMF.pure_bind,
        lsagSignFuncLoop_eq_iid F d m hWord keyImage ring msg signerIdx sWords steps _ cache,
        PMF.map_comp, Function.comp_def, Fin.tail_cons, PMF.bind_const]
    | none =>
      simp only [lsagHashStepFunc, hlu, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun cNew => ?_)
      rw [PMF.map_comp]
      simp only [Function.comp_def, Fin.cons_zero, Fin.tail_cons]
      exact lsagSignFuncLoop_eq_iid F d m hWord keyImage ring msg signerIdx sWords steps _ _

private def rotateChal {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) : Fin k → BitString m := fun i =>
  let r := (i - (π + 1)).val
  if hr : r = 0 then c0 else cSeq ⟨r - 1, by have := (i - (π + 1)).isLt; omega⟩

private theorem bind_rotateChal_eq_iid {α : Type} (m : ℕ) {k : ℕ} (hk : 0 < k) (π : Fin k)
    (f : (Fin k → BitString m) → PMF α) :
    ((PMF.uniformOfFintype (BitString m)).bind fun c0 =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) (k - 1)).bind fun cSeq =>
        f (@rotateChal m k ⟨hk.ne'⟩ π c0 cSeq)) =
      (PMF.iid (PMF.uniformOfFintype (BitString m)) k).bind f := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨k', hkEq⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  subst hkEq
  have hiid : ∀ {β : Type} (μ : PMF β) (n : ℕ),
      PMF.iid μ (n + 1) =
        μ.bind fun a => (PMF.iid μ n).map (Fin.cons (α := fun _ => β) a) := fun μ n => by
    rw [← PMF.piFin_const μ (n + 1), PMF.piFin]
    congr 1; funext a; rw [PMF.piFin_const]
  have hcons : ∀ c0 (cSeq : Fin ((k' + 1) - 1) → BitString m),
      rotateChal π c0 cSeq = fun i =>
        Fin.cons (α := fun _ => BitString m) c0 (fun j : Fin k' => cSeq j) (i - (π + 1)) := by
    intro c0 cSeq
    funext i
    dsimp only [rotateChal]
    split_ifs with hr
    · have h0 : i - (π + 1) = 0 := Fin.ext hr
      rw [h0, Fin.cons_zero]
    · let j : Fin k' := ⟨(i - (π + 1)).val - 1, by have := (i - (π + 1)).isLt; omega⟩
      have hj : i - (π + 1) = j.succ := Fin.ext (by simp [j]; omega)
      simp only [hj, Fin.cons_succ]
      rfl
  have hL :
      ((PMF.uniformOfFintype (BitString m)).bind fun c0 =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ((k' + 1) - 1)).bind fun cSeq =>
          f (rotateChal π c0 cSeq)) =
        ((PMF.iid (PMF.uniformOfFintype (BitString m)) (k' + 1)).map
          (fun c i => c (Equiv.subRight (π + 1) i))).bind f := by
    rw [hiid (PMF.uniformOfFintype (BitString m)) k', PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun c0 => ?_)
    rw [PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun cSeq => ?_)
    simp only [Function.comp_def, hcons c0 cSeq]
    rfl
  rw [hL, PMF.bind_map, PMF.iid_uniformOfFintype]
  exact (PMF.uniformOfFintype_bind_equiv
    ((Equiv.subRight (π + 1)).symm.arrowCongr (Equiv.refl (BitString m))) f).trans
    (by rw [← PMF.iid_uniformOfFintype])

/-- Canonical random-oracle query point `t ∈ Fin ring.length` parameterized by `(u, sVec, cIdeal)`.
At `t = π`, commit is `(u • g, u • h)`; elsewhere it uses `sVec t` and `cIdeal t`. -/
private def lsagSimPoint (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (π : Fin ring.length) (u : ZMod (F.order d))
    (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m) (t : Fin ring.length) : List Bool :=
  if t = π then
    lsagHashPointWord ring keyImage msg
      (F.smul (d, u.val, F.encode d (F.generator d)))
      (F.smul (d, u.val, hWord))
  else
    let commit := F.lsagStepCommitWord d hWord keyImage
      (ring.getD t.val []) ((sVec t).val.bits) (List.ofFn (cIdeal t))
    lsagHashPointWord ring keyImage msg commit.1 commit.2

private def IsGoodSimPoints {k : ℕ} (cache : List Bool → Option (List Bool))
    (pts : Fin k → List Bool) : Prop :=
  (∀ t : Fin k, cache (pts t) = none) ∧ Function.Injective pts

private theorem lsagInsertFunc_eq_find_of_good :
    ∀ (entries : List (List Bool × List Bool)) (cache : List Bool → Option (List Bool)),
      (∀ p ∈ entries, cache p.1 = none) → (entries.map Prod.fst).Nodup →
      lsagInsertFunc entries cache = fun y =>
        match entries.find? (fun p => p.1 == y) with
        | some p => some p.2
        | none => cache y
  | [], _, _, _ => funext fun _ => rfl
  | (k, v) :: rest, cache, hmiss, hnodup => by
    have hk : cache k = none := hmiss (k, v) List.mem_cons_self
    have hnodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hnk : ∀ p ∈ rest, p.1 ≠ k := fun p hp heq =>
      (List.nodup_cons.mp hnodup).1 (List.mem_map.mpr ⟨p, hp, heq⟩)
    have hmiss' : ∀ p ∈ rest, Function.update cache k (some v) p.1 = none := fun p hp => by
      rw [Function.update_of_ne (hnk p hp)]
      exact hmiss p (List.mem_cons_of_mem _ hp)
    have ih := lsagInsertFunc_eq_find_of_good rest (Function.update cache k (some v)) hmiss' hnodup'
    dsimp only [lsagInsertFunc]
    rw [hk, ih]
    funext y
    by_cases hy : k = y
    · subst hy
      have hnone : rest.find? (fun p => p.1 == k) = none :=
        List.find?_eq_none.mpr fun p hp => by simp [hnk p hp]
      simp [hnone]
    · have hne : (k == y) = false := beq_false_of_ne hy
      simp only [List.find?_cons, hne]
      cases rest.find? (fun p => p.1 == y) with
      | some p => rfl
      | none => simp [Function.update_of_ne (Ne.symm hy)]

private theorem rotateChal_step_zero {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) :
    rotateChal π c0 cSeq (π + 1) = c0 := by
  simp [rotateChal]

private theorem fin_add_one_add_eq {k : ℕ} [NeZero k] (π : Fin k) {j : ℕ}
    (hj : j < k) :
    (⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) =
      π + 1 + ⟨j, hj⟩ := by
  ext
  simp [Fin.add_def]

private theorem fin_add_one_add_succ_eq {k : ℕ} [NeZero k] (π : Fin k) {j : ℕ}
    (hj : j < k - 1) :
    (⟨(π.val + 1 + j + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) =
      π + 1 + ⟨j + 1, by omega⟩ := by
  ext
  simp [Fin.add_def, Nat.add_assoc]

private theorem rotateChal_step_succ {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) (t : Fin (k - 1)) :
    rotateChal π c0 cSeq
      ⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ = cSeq t := by
  have ht1 : t.val + 1 < k := by have := t.isLt; omega
  have heq : (⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) - (π + 1) =
      ⟨t.val + 1, ht1⟩ := by
    rw [fin_add_one_add_succ_eq π t.isLt, add_sub_cancel_left]
  dsimp only [rotateChal]
  split_ifs with h
  · exfalso; rw [heq] at h; simp at h
  · congr 1; exact Fin.ext (by simp [heq])

private noncomputable def stepCache (cache0 : List Bool → Option (List Bool)) {m k : ℕ} [NeZero k]
    (pts : Fin k → List Bool) (cIdeal : Fin k → BitString m) (π : Fin k)
    (j : ℕ) : List Bool → Option (List Bool) :=
  fun y =>
    if h : ∃ t : Fin k, pts t = y ∧
        (t = π ∨ ∃ i < j, t = ⟨(π.val + 1 + i) % k, Nat.mod_lt _ (NeZero.pos k)⟩)
    then some (List.ofFn (cIdeal (h.choose + 1)))
    else cache0 y

private theorem stepCache_eq_update {cache0 : List Bool → Option (List Bool)} {m k : ℕ}
    [NeZero k] {pts : Fin k → List Bool} (hgood : IsGoodSimPoints cache0 pts)
    (cIdeal : Fin k → BitString m) (π : Fin k) (j : ℕ) (hj : j < k - 1) :
    let t := (⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k)
    stepCache cache0 pts cIdeal π j (pts t) = none ∧
      Function.update (stepCache cache0 pts cIdeal π j) (pts t)
        (some (List.ofFn (cIdeal (t + 1)))) =
      stepCache cache0 pts cIdeal π (j + 1) := by
  intro t
  have hk := NeZero.pos k
  have htEq : t = π + ⟨1 + j, by omega⟩ := by
    ext
    simp [t, Fin.add_def, Nat.add_assoc]
  have htNePi : t ≠ π := fun h => by
    have h' : (π + ⟨1 + j, by omega⟩) - π = π - π := congrArg (· - π) (htEq.symm.trans h)
    simp only [add_sub_cancel_left, sub_self] at h'
    have h0 := congrArg Fin.val h'
    simp at h0
  have htMiss : ¬∃ r : Fin k, pts r = pts t ∧ (r = π ∨ ∃ i < j,
      r = ⟨(π.val + 1 + i) % k, Nat.mod_lt _ hk⟩) := by
    rintro ⟨r, hrEq, hrCase⟩
    have hrt : r = t := hgood.2 hrEq
    rcases hrCase with hp | ⟨i, hi, hr⟩
    · exact htNePi (hrt.symm.trans hp)
    · have hrEq' : t = π + ⟨1 + i, by omega⟩ := by
        rw [← hrt, hr]
        ext
        simp [Fin.add_def, Nat.add_assoc]
      have hfin : (⟨1 + j, by omega⟩ : Fin k) = ⟨1 + i, by omega⟩ :=
        add_left_cancel (htEq.symm.trans hrEq')
      have hval := congrArg Fin.val hfin
      simp at hval
      omega
  refine ⟨?_, funext fun y => ?_⟩
  · dsimp only [stepCache]
    split_ifs with h
    · exact absurd h htMiss
    · exact hgood.1 t
  · by_cases hy : y = pts t
    · subst hy
      have hex : ∃ r : Fin k, pts r = pts t ∧ (r = π ∨ ∃ i < j + 1,
          r = ⟨(π.val + 1 + i) % k, Nat.mod_lt _ hk⟩) :=
        ⟨t, rfl, Or.inr ⟨j, Nat.lt_succ_self j, rfl⟩⟩
      rw [Function.update_self]
      dsimp only [stepCache]
      split_ifs with h
      · rw [hgood.2 h.choose_spec.1]
      · exact absurd hex h
    · simp only [Function.update_of_ne hy, stepCache]
      split_ifs with h₁ h₂ h₂
      · rw [hgood.2 (h₁.choose_spec.1.trans h₂.choose_spec.1.symm)]
      · exfalso
        rcases h₁.choose_spec.2 with hp | ⟨i, hi, hr⟩
        · exact h₂ ⟨h₁.choose, h₁.choose_spec.1, Or.inl hp⟩
        · exact h₂ ⟨h₁.choose, h₁.choose_spec.1, Or.inr ⟨i, Nat.lt_succ_of_lt hi, hr⟩⟩
      · exfalso
        rcases h₂.choose_spec.2 with hp | ⟨i, hi, hr⟩
        · exact h₁ ⟨h₂.choose, h₂.choose_spec.1, Or.inl hp⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact h₁ ⟨h₂.choose, h₂.choose_spec.1, Or.inr ⟨i, hi', hr⟩⟩
          · exact hy (by rw [← h₂.choose_spec.1, hr])
      · rfl

private theorem lsagSignDetLoop_c0_ite {m k : ℕ} [NeZero k] (π : Fin k)
    (cIdeal : Fin k → BitString m) (c0Acc : List Bool) (j : ℕ) (hjLt : j < k - 1) :
    let tFin : Fin k := ⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩
    (if ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0 then List.ofFn (cIdeal 0) else
      if ((π.val + 1 + j) % k == 0) = true then List.ofFn (cIdeal tFin) else c0Acc) =
      if ∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 then
        List.ofFn (cIdeal 0)
      else c0Acc := by
  intro tFin
  have hk := NeZero.pos k
  have hsplit : (∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0) ↔
      ((π.val + 1 + j) % k = 0 ∨ ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0) :=
    ⟨fun ⟨i, hi2, hi1, hi0⟩ => by
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
      · exact Or.inl hi0
      · exact Or.inr ⟨i, hi2, hlt, hi0⟩,
     fun h => h.elim (fun h0 => ⟨j, hjLt, le_rfl, h0⟩) fun ⟨i, hi2, hi1, hi0⟩ =>
      ⟨i, hi2, by omega, hi0⟩⟩
  by_cases h0 : (π.val + 1 + j) % k = 0
  · have ht0 : tFin = 0 := Fin.ext h0
    have hnone : ¬∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0 := by
      rintro ⟨i, hi2, hi1, hi0⟩
      have he1 : (π + 1 + ⟨j, by omega⟩ : Fin k) = 0 := by
        rw [← fin_add_one_add_eq π (by omega)]; exact Fin.ext h0
      have he2 : (π + 1 + ⟨i, by omega⟩ : Fin k) = 0 := by
        rw [← fin_add_one_add_eq π (by omega)]; exact Fin.ext hi0
      have hfin : (⟨j, by omega⟩ : Fin k) = ⟨i, by omega⟩ := add_left_cancel (he1.trans he2.symm)
      have hval := congrArg Fin.val hfin; simp at hval; omega
    have hex : ∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 := ⟨j, hjLt, le_rfl, h0⟩
    simp [h0, ht0, hex]
  · have hiff : (∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0) ↔
        (∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0) := by
      rw [hsplit]; simp [h0]
    have h0b : ((π.val + 1 + j) % k == 0) = false := beq_false_of_ne h0
    rw [h0b]
    by_cases h1 : ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0
    · simp only [h1, ite_true, hiff.mp h1]
    · simp only [h1, ite_false, Bool.false_eq_true,
        show ¬∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 from fun h => h1 (hiff.mpr h)]

private theorem lsagSignDetLoop_step_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length)
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (c0 : BitString m) (cSeq : Fin (ring.length - 1) → BitString m)
    (cache0 : List Bool → Option (List Bool)) {steps j : ℕ}
    (hj : j + (steps + 1) = ring.length - 1) (c0Acc : List Bool)
    (hgood : IsGoodSimPoints cache0
      (F.lsagSimPoint d hWord keyImage ring msg π u sVec (rotateChal π c0 cSeq))) :
    let cIdeal := rotateChal π c0 cSeq
    let pts := F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal
    let tFin : Fin ring.length := ⟨(π.val + 1 + j) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩
    lsagSignDetLoop F d m hWord keyImage ring msg π.val
      (List.ofFn fun i => (sVec i).val.bits) (steps + 1)
      (fun t => cSeq ⟨j + t.val, by omega⟩) (j, List.ofFn (cIdeal tFin), c0Acc)
      (stepCache cache0 pts cIdeal π j) =
      lsagSignDetLoop F d m hWord keyImage ring msg π.val
        (List.ofFn fun i => (sVec i).val.bits) steps
        (fun t => cSeq ⟨j + 1 + t.val, by omega⟩)
        (j + 1,
          List.ofFn (cIdeal ⟨(π.val + 1 + (j + 1)) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩),
          if ((π.val + 1 + j) % ring.length == 0) = true then List.ofFn (cIdeal tFin) else c0Acc)
        (stepCache cache0 pts cIdeal π (j + 1)) := by
  intro cIdeal pts tFin
  have hjLt : j < ring.length - 1 := by omega
  have hk := NeZero.pos ring.length
  have htEq : tFin = π + ⟨1 + j, by omega⟩ := by
    ext
    simp [tFin, Fin.add_def, Nat.add_assoc]
  have htNePi : tFin ≠ π := fun h => by
    have h' : (π + ⟨1 + j, by omega⟩) - π = π - π := congrArg (· - π) (htEq.symm.trans h)
    simp only [add_sub_cancel_left, sub_self] at h'
    have h0 := congrArg Fin.val h'
    simp at h0
  have hxEq : lsagHashPointWord ring keyImage msg
      (F.lsagStepCommitWord d hWord keyImage (ring.getD tFin.val [])
        ((List.ofFn fun i => (sVec i).val.bits).getD tFin.val []) (List.ofFn (cIdeal tFin))).1
      (F.lsagStepCommitWord d hWord keyImage (ring.getD tFin.val [])
        ((List.ofFn fun i => (sVec i).val.bits).getD tFin.val []) (List.ofFn (cIdeal tFin))).2 =
      pts tFin := by
    dsimp only [pts, lsagSimPoint]
    split_ifs with h
    · exact absurd h htNePi
    · simp [List.getD_eq_getElem?_getD, tFin.isLt]
  obtain ⟨hmissJ, hupdJ⟩ := stepCache_eq_update hgood cIdeal π j hjLt
  have hansEq : List.ofFn (cSeq ⟨j, hjLt⟩) = List.ofFn (cIdeal (tFin + 1)) := by
    congr 1
    have hsucc := rotateChal_step_succ π c0 cSeq ⟨j, hjLt⟩
    have hid : (⟨(π.val + 1 + j + 1) % ring.length, Nat.mod_lt _ hk⟩ :
        Fin ring.length) = tFin + 1 := Fin.ext (by simp [tFin, Fin.add_def, Nat.add_assoc])
    exact (hid ▸ hsucc).symm
  have htake : (List.ofFn (cSeq ⟨j, hjLt⟩)).take m =
      List.ofFn (cIdeal ⟨(π.val + 1 + (j + 1)) % ring.length, Nat.mod_lt _ hk⟩) := by
    rw [hansEq, List.take_of_length_le (by simp)]
    congr 2
    exact Fin.ext (by simp [tFin, Fin.add_def, Nat.add_assoc])
  have htail : (Fin.tail fun t : Fin (steps + 1) => cSeq ⟨j + t.val, by omega⟩) =
      fun t : Fin steps => cSeq ⟨j + 1 + t.val, by omega⟩ := by
    funext t
    exact congrArg cSeq (Fin.ext (by dsimp [Fin.tail]; omega))
  dsimp only [lsagSignDetLoop]
  rw [show (π.val + 1 + j) % ring.length = tFin.val from rfl, hxEq, hmissJ]
  simp only [Fin.val_zero, Nat.add_zero]
  rw [htake, show Function.update (stepCache cache0 pts cIdeal π j) (pts tFin)
      (some (List.ofFn (cSeq ⟨j, hjLt⟩))) = stepCache cache0 pts cIdeal π (j + 1) from
      by rw [hansEq]; exact hupdJ, htail]

private theorem lsagSignDetLoop_agree (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length)
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (c0 : BitString m) (cSeq : Fin (ring.length - 1) → BitString m)
    (cache0 : List Bool → Option (List Bool)) :
    let cIdeal := rotateChal π c0 cSeq
    let pts := F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal
    IsGoodSimPoints cache0 pts →
    ∀ (steps j : ℕ) (hj : j + steps = ring.length - 1) (c0Acc : List Bool),
      let posJ : Fin ring.length := ⟨(π.val + 1 + j) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩
      let c0Final := if ∃ i < ring.length - 1, j ≤ i ∧ (π.val + 1 + i) % ring.length = 0
        then List.ofFn (cIdeal 0) else c0Acc
      lsagSignDetLoop F d m hWord keyImage ring msg π.val
        (List.ofFn fun i => (sVec i).val.bits) steps
        (fun t => cSeq ⟨j + t.val, by omega⟩) (j, List.ofFn (cIdeal posJ), c0Acc)
        (stepCache cache0 pts cIdeal π j) =
        ((ring.length - 1, List.ofFn (cIdeal π), c0Final),
          stepCache cache0 pts cIdeal π (ring.length - 1)) := by
  intro cIdeal pts hgood steps
  induction steps with
  | zero =>
    intro j hj c0Acc
    obtain rfl : j = ring.length - 1 := by omega
    have hpos := NeZero.pos ring.length
    have hpi : (⟨(π.val + 1 + (ring.length - 1)) % ring.length, Nat.mod_lt _ hpos⟩ :
        Fin ring.length) = π := Fin.ext (by
      have h : π.val + 1 + (ring.length - 1) = π.val + ring.length := by omega
      change (π.val + 1 + (ring.length - 1)) % ring.length = π.val
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt π.isLt])
    have hex : ¬∃ i < ring.length - 1, ring.length - 1 ≤ i ∧
        (π.val + 1 + i) % ring.length = 0 := by rintro ⟨i, hi2, hi1, -⟩; omega
    dsimp only [lsagSignDetLoop]; rw [hpi]; simp only [hex, ite_false]
  | succ steps ih =>
    intro j hj c0Acc
    dsimp only
    rw [lsagSignDetLoop_step_eq F d hWord keyImage ring msg π u sVec c0 cSeq cache0 hj c0Acc hgood,
      ih (j + 1) (by omega) _]
    exact congrArg (fun x => ((ring.length - 1, List.ofFn (cIdeal π), x), _))
      (lsagSignDetLoop_c0_ite π cIdeal c0Acc j (by omega))

private theorem stepCache_zero_eq {cache0 : List Bool → Option (List Bool)} {m k : ℕ}
    [NeZero k] (pts : Fin k → List Bool) (cIdeal : Fin k → BitString m) (π : Fin k) :
    Function.update cache0 (pts π) (some (List.ofFn (cIdeal (π + 1)))) =
      stepCache cache0 pts cIdeal π 0 := by
  funext y
  by_cases hy : y = pts π
  · subst hy
    have hex : ∃ t : Fin k, pts t = pts π ∧
        (t = π ∨ ∃ i < 0, t = ⟨(π.val + 1 + i) % k, Nat.mod_lt _ (NeZero.pos k)⟩) :=
      ⟨π, rfl, Or.inl rfl⟩
    rw [Function.update_self]; dsimp only [stepCache]; split_ifs with h
    · rcases h.choose_spec.2 with hp | ⟨i, hi, -⟩
      · rw [hp]
      · omega
    · exact absurd hex h
  · have hnone : ¬∃ t : Fin k, pts t = y ∧
        (t = π ∨ ∃ i < 0, t = ⟨(π.val + 1 + i) % k, Nat.mod_lt _ (NeZero.pos k)⟩) := by
      rintro ⟨t, ht, hp | ⟨i, hi, -⟩⟩
      · exact hy (ht.symm.trans (congrArg pts hp))
      · omega
    rw [Function.update_of_ne hy]; dsimp only [stepCache]; split_ifs with h
    · exact absurd h hnone
    · rfl

private theorem lsagIdealEntry_eq_simPoint (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (h : F.Carrier d) (sk : ZMod (F.order d)) (ring : List (List Bool)) (msg : List Bool)
    (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m) (t : Fin ring.length) :
    let hWord := F.encode d h
    let keyImage := F.encode d (sk • h)
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk)
    let commit := F.lsagStepCommitWord d hWord keyImage (ring.getD t.val [])
      ((List.ofFn fun i => (sIdeal i).val.bits).getD t.val [])
      ((List.ofFn fun i => List.ofFn (cIdeal i)).getD t.val [])
    lsagHashPointWord ring keyImage msg commit.1 commit.2 =
      F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal t := by
  intro hWord keyImage sIdeal commit
  have hsGet : (List.ofFn fun i : Fin ring.length => (sIdeal i).val.bits).getD t.val [] =
      (sIdeal t).val.bits := by simp [List.getD_eq_getElem?_getD, t.isLt]
  have hcGet : (List.ofFn fun i : Fin ring.length => List.ofFn (cIdeal i)).getD t.val [] =
      List.ofFn (cIdeal t) := by simp [List.getD_eq_getElem?_getD, t.isLt]
  dsimp only [commit]; rw [hsGet, hcGet]
  by_cases ht : t = π
  · subst ht
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    simp only [lsagSimPoint, ite_true, sIdeal, Function.update_self, lsagStepCommitWord, hpk,
      ofBits_bits, ZMod.natCast_zmod_val, F.smul_encode, F.add_encode, hWord, keyImage]
    congr 1
    · congr 1; rw [← mul_smul, ← add_smul, sub_add_cancel]
    · congr 1; rw [← mul_smul, ← add_smul, sub_add_cancel]
  · simp only [lsagSimPoint, show (t = π) = False from eq_false ht, ite_false, sIdeal,
      Function.update_of_ne ht]

private theorem lsagIdealEntries_find_some (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (h : F.Carrier d) (sk : ZMod (F.order d)) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m)
    (hinj : Function.Injective (F.lsagSimPoint d (F.encode d h) (F.encode d (sk • h))
      ring msg π u sVec cIdeal))
    (t0 : Fin ring.length) :
    let hWord := F.encode d h
    let keyImage := F.encode d (sk • h)
    let pts := F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk)
    let entries := F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    entries.find? (fun p => p.1 == pts t0) = some (pts t0, List.ofFn (cIdeal (t0 + 1))) := by
  intro hWord keyImage pts sIdeal entries
  have hk := NeZero.pos ring.length
  have hiLt : t0.val < entries.length := by simp [entries, lsagIdealEntries, t0.isLt]
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp, t0.val, hiLt, ?_, fun j hj => ?_⟩
  · have he := F.lsagIdealEntry_eq_simPoint d h sk ring msg π hpk u sVec cIdeal t0
    have hid : (⟨(t0.val + 1) % ring.length, Nat.mod_lt _ hk⟩ : Fin ring.length) = t0 + 1 :=
      Fin.ext (by simp [Fin.add_def])
    have hc : (List.ofFn fun i : Fin ring.length => List.ofFn (cIdeal i)).getD
        ((t0.val + 1) % ring.length) [] = List.ofFn (cIdeal (t0 + 1)) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.mod_lt _ hk,
        dite_true, Option.getD_some]
      exact congrArg (List.ofFn ∘ cIdeal) hid
    simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range]
    dsimp only at he; rw [he, hc]
  · have hjLt : j < ring.length := by simp [entries, lsagIdealEntries] at hiLt; omega
    have he := F.lsagIdealEntry_eq_simPoint d h sk ring msg π hpk u sVec cIdeal ⟨j, hjLt⟩
    simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range]
    dsimp only at he; rw [he]; simp only [Bool.not_eq_eq_eq_not, Bool.not_true,
      beq_eq_false_iff_ne, ne_eq]; intro hEq
    have hval := congrArg Fin.val (hinj hEq); simp at hval; omega

private theorem lsagIdealEntries_to_stepCache (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (h : F.Carrier d) (sk : ZMod (F.order d)) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m) (cache0 : List Bool → Option (List Bool)) :
    let hWord := F.encode d h
    let keyImage := F.encode d (sk • h)
    let pts := F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk)
    let entries := F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    IsGoodSimPoints cache0 pts →
    lsagInsertFunc entries cache0 = stepCache cache0 pts cIdeal π (ring.length - 1) := by
  intro hWord keyImage pts sIdeal entries hgood
  have hk := NeZero.pos ring.length
  have hmap : entries.map Prod.fst = List.ofFn pts :=
    List.ext_getElem (by simp [entries, lsagIdealEntries]) fun i hi _ => by
      simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact F.lsagIdealEntry_eq_simPoint d h sk ring msg π hpk u sVec cIdeal
        ⟨i, by simpa [entries, lsagIdealEntries] using hi⟩
  have hnodup : (entries.map Prod.fst).Nodup := by rw [hmap, List.nodup_ofFn]; exact hgood.2
  have hmiss : ∀ p ∈ entries, cache0 p.1 = none := fun p hp => by
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hmap ▸ List.mem_map_of_mem hp)
    exact ht ▸ hgood.1 t
  rw [lsagInsertFunc_eq_find_of_good entries cache0 hmiss hnodup]
  funext y
  by_cases hy : ∃ t : Fin ring.length, pts t = y
  · obtain ⟨t0, rfl⟩ := hy
    have hex : ∃ t : Fin ring.length, pts t = pts t0 ∧ (t = π ∨ ∃ i < ring.length - 1,
        t = ⟨(π.val + 1 + i) % ring.length, Nat.mod_lt _ hk⟩) := by
      refine ⟨t0, rfl, ?_⟩
      by_cases hpi : t0 = π
      · exact Or.inl hpi
      · right
        let diffFin := t0 - (π + 1)
        have hne : diffFin.val ≠ ring.length - 1 := fun hc => by
          have hlast : diffFin + 1 = 0 := Fin.ext (by
            simp [Fin.add_def, hc, show ring.length - 1 + 1 = ring.length by omega])
          apply hpi
          calc t0 = π + (diffFin + 1) := by rw [add_comm diffFin 1, ← add_assoc, add_sub_cancel]
            _ = π := by rw [hlast, add_zero]
        refine ⟨diffFin.val, by have := diffFin.isLt; omega, ?_⟩
        rw [fin_add_one_add_eq π diffFin.isLt]
        exact (add_sub_cancel (π + 1) t0).symm
    have hfind := F.lsagIdealEntries_find_some d h sk ring msg π hpk u sVec cIdeal hgood.2 t0
    dsimp only [stepCache]
    rw [hfind]
    split_ifs with h
    · rw [hgood.2 h.choose_spec.1]
    · exact absurd hex h
  · have hnone : entries.find? (fun p => p.1 == y) = none := List.find?_eq_none.mpr fun p hp => by
      obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hmap ▸ List.mem_map_of_mem hp)
      simp only [beq_iff_eq]
      intro hEq
      exact hy ⟨t, ht.trans hEq⟩
    have hex : ¬∃ t : Fin ring.length, pts t = y ∧
        (t = π ∨ ∃ i < ring.length - 1,
          t = ⟨(π.val + 1 + i) % ring.length, Nat.mod_lt _ hk⟩) :=
      fun ⟨t, ht, _⟩ => hy ⟨t, ht⟩
    rw [hnone]
    dsimp only [stepCache]
    split_ifs with h
    · exact absurd h hex
    · rfl

/-- Deterministic functional-cache execution of `lsagSignWithCoinsFunc` taking all `k` challenge
coins `(c0, cSeq)`. -/
private def lsagSignDetAllCoins (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (skWord : List Bool) (u : ℕ) (sWords : List (List Bool))
    (c0 : BitString m) (cSeq : Fin (ring.length - 1) → BitString m)
    (cache : List Bool → Option (List Bool)) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  let lhs0 := F.smul (d, u, F.encode d (F.generator d))
  let rhs0 := F.smul (d, u, hWord)
  let x0 := lsagHashPointWord ring keyImage msg lhs0 rhs0
  let (ans0, cache1) := match cache x0 with
    | some ans => (ans, cache)
    | none =>
      let ans := List.ofFn c0
      (ans, Function.update cache x0 (some ans))
  let cStart := ans0.take m
  let c0Init := if signerIdx + 1 == ring.length then cStart else []
  let ((_, cPi, c0Rest), cache') := lsagSignDetLoop F d m hWord keyImage ring msg signerIdx sWords
    (ring.length - 1) cSeq (0, cStart, c0Init) cache1
  let c0Out := if signerIdx == 0 then cPi else c0Rest
  let sPi := ((u + F.order d - (ofBits cPi * ofBits skWord) % F.order d) % F.order d).bits
  (⟨keyImage, c0Out, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩, cache')

private theorem lsagSignWithCoinsFunc_eq_detAll (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (skWord : List Bool) (u : ℕ) (sWords : List (List Bool))
    (cache : List Bool → Option (List Bool)) :
    lsagSignWithCoinsFunc F d m hWord ring msg signerIdx skWord u sWords cache =
      (PMF.uniformOfFintype (BitString m)).bind fun c0 =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) (ring.length - 1)).map fun cSeq =>
          lsagSignDetAllCoins F d m hWord (F.lsagKeyImage d hWord skWord) ring msg signerIdx
            skWord u sWords c0 cSeq cache := by
  dsimp only [lsagSignWithCoinsFunc, lsagSignDetAllCoins]
  cases hlu : cache (lsagHashPointWord ring (F.lsagKeyImage d hWord skWord) msg
      (F.smul (d, u, F.encode d (F.generator d))) (F.smul (d, u, hWord))) with
  | some ans =>
    simp [lsagHashStepFunc, hlu, lsagSignFuncLoop_eq_iid, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
  | none =>
    simp [lsagHashStepFunc, hlu, PMF.bind_map, lsagSignFuncLoop_eq_iid,
      PMF.map_comp, Function.comp_def]

/-- Deterministic signing parameterized directly by an ideal `Fin ring.length → BitString m` vector.
-/
private def lsagSignFromIdealCoins (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length) (skWord : List Bool) (u : ZMod (F.order d))
    (sVec : Fin ring.length → ZMod (F.order d)) (cIdeal : Fin ring.length → BitString m)
    (cache : List Bool → Option (List Bool)) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  lsagSignDetAllCoins F d m hWord keyImage ring msg π.val skWord u.val
    (List.ofFn fun i => (sVec i).val.bits) (cIdeal (π + 1))
    (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩)
    cache

private theorem lsagSignWithCoinsFunc_eq_ideal_coins (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length) (skWord : List Bool) (u : ZMod (F.order d))
    (sVec : Fin ring.length → ZMod (F.order d)) (cache : List Bool → Option (List Bool)) :
    lsagSignWithCoinsFunc F d m hWord ring msg π.val skWord u.val
        (List.ofFn fun i => (sVec i).val.bits) cache =
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
        lsagSignFromIdealCoins F d hWord (F.lsagKeyImage d hWord skWord) ring msg π skWord u sVec
          cIdeal cache := by
  rw [lsagSignWithCoinsFunc_eq_detAll]
  have hconv : ∀ c0 (cSeq : Fin (ring.length - 1) → BitString m),
      lsagSignDetAllCoins F d m hWord (F.lsagKeyImage d hWord skWord) ring msg π.val skWord
          u.val (List.ofFn fun i => (sVec i).val.bits) c0 cSeq cache =
        lsagSignFromIdealCoins F d hWord (F.lsagKeyImage d hWord skWord) ring msg π skWord u sVec
          (rotateChal π c0 cSeq) cache := by
    intro c0 cSeq
    dsimp only [lsagSignFromIdealCoins]
    rw [rotateChal_step_zero]
    congr 1
    funext t
    exact (rotateChal_step_succ π c0 cSeq t).symm
  simp only [PMF.map, Function.comp_def, hconv]
  exact bind_rotateChal_eq_iid m (NeZero.pos ring.length) π
    (fun cIdeal => PMF.pure (lsagSignFromIdealCoins F d hWord (F.lsagKeyImage d hWord skWord)
      ring msg π skWord u sVec cIdeal cache))

private theorem c0Out_eq_ideal_zero {k m : ℕ} [NeZero k] (π : Fin k)
    (cIdeal : Fin k → BitString m) :
    let cStart := List.ofFn (cIdeal (π + 1))
    let c0Init := if π.val + 1 == k then cStart else []
    let c0Final :=
      if ∃ i < k - 1, 0 ≤ i ∧ (π.val + 1 + i) % k = 0 then List.ofFn (cIdeal 0) else c0Init
    (if π.val == 0 then List.ofFn (cIdeal π) else c0Final) = List.ofFn (cIdeal 0) := by
  intro cStart c0Init c0Final
  by_cases h0 : π.val = 0
  · have hp : π = 0 := Fin.ext h0
    simp [hp]
  · have hne : (π.val == 0) = false := beq_false_of_ne h0
    have hk : 2 ≤ k := by have := π.isLt; omega
    have hex : ∃ i < k - 1, 0 ≤ i ∧ (π.val + 1 + i) % k = 0 := by
      refine ⟨k - (π.val + 1), by omega, Nat.zero_le _, ?_⟩
      by_cases hwrap : π.val + 1 = k
      · simp [hwrap]
      · have hsum : π.val + 1 + (k - (π.val + 1)) = k := by omega
        rw [hsum, Nat.mod_self]
    dsimp only [c0Final]
    simp only [hne, Bool.false_eq_true, ite_false, hex, ite_true]

private theorem sPi_eq_sub (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u sk : ZMod (F.order d)) (cPi : List Bool) :
    ((u.val + F.order d - (ofBits cPi * ofBits sk.val.bits) % F.order d) % F.order d).bits =
      (u - (ofBits cPi : ZMod (F.order d)) * sk).val.bits := by
  congr 1
  have hq : 0 < F.order d := (F.prime_order d).pos
  have hlt : (ofBits cPi * sk.val) % F.order d < F.order d := Nat.mod_lt _ hq
  rw [ofBits_bits, ← ZMod.val_natCast (n := F.order d), Nat.cast_sub (by omega),
    Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem rotateChal_self {m k : ℕ} [NeZero k] (π : Fin k) (cIdeal : Fin k → BitString m) :
    rotateChal π (cIdeal (π + 1))
      (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) = cIdeal := by
  funext i
  dsimp only [rotateChal]
  split_ifs with hr
  · have hi : i = π + 1 := sub_eq_zero.mp (Fin.ext hr)
    rw [hi]
  · have hpos := NeZero.pos k
    have hsum : (⟨(π.val + 1 + ((i - (π + 1)).val - 1) + 1) % k, Nat.mod_lt _ hpos⟩ : Fin k) =
        (π + 1) + (i - (π + 1)) := by
      apply Fin.ext
      dsimp only
      rw [Fin.val_add, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1; omega
    rw [hsum, add_sub_cancel]

private theorem lsagSignFromIdealCoins_agree_on_good (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {m : ℕ} (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) [NeZero ring.length] (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m) (cache0 : List Bool → Option (List Bool)) :
    let hWord := F.encode d h
    let keyImage := F.encode d (sk • h)
    let pts := F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk)
    let entries := F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    IsGoodSimPoints cache0 pts →
    lsagSignFromIdealCoins F d hWord keyImage ring msg π sk.val.bits u sVec cIdeal cache0 =
      (⟨keyImage, List.ofFn (cIdeal 0), List.ofFn fun i => (sIdeal i).val.bits⟩,
        lsagInsertFunc entries cache0) := by
  intro hWord keyImage pts sIdeal entries hgood
  have hrot := rotateChal_self π cIdeal
  have hx0 : lsagHashPointWord ring keyImage msg
      (F.smul (d, u.val, F.encode d (F.generator d))) (F.smul (d, u.val, hWord)) = pts π := by
    simp [pts, lsagSimPoint]
  have hloop := lsagSignDetLoop_agree F d hWord keyImage ring msg π u sVec (cIdeal (π + 1))
    (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩)
    cache0 (by rwa [hrot]) (ring.length - 1) 0 (by simp)
    (if π.val + 1 == ring.length then (List.ofFn (cIdeal (π + 1))).take m else [])
  dsimp only at hloop
  rw [hrot] at hloop
  have hpos0 : (⟨(π.val + 1 + 0) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩ : Fin ring.length) =
      π + 1 := Fin.ext (by simp [Fin.add_def])
  rw [hpos0, ← stepCache_zero_eq _ cIdeal π] at hloop
  dsimp only [lsagSignFromIdealCoins, lsagSignDetAllCoins]
  rw [hx0, hgood.1 π]
  dsimp only
  have htake : (List.ofFn (cIdeal (π + 1))).take m = List.ofFn (cIdeal (π + 1)) :=
    List.take_of_length_le (by simp)
  rw [htake]
  rw [htake, show (fun t : Fin (ring.length - 1) =>
      cIdeal ⟨(π.val + 1 + (0 + t.val) + 1) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩) =
      fun t : Fin (ring.length - 1) =>
        cIdeal ⟨(π.val + 1 + t.val + 1) % ring.length, Nat.mod_lt _ (NeZero.pos _)⟩ from
      funext fun t => by simp] at hloop
  rw [hloop]
  dsimp only
  have hresp :
      (List.ofFn fun i : Fin ring.length => (sVec i).val.bits).take π.val ++
        (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk).val.bits ::
          (List.ofFn fun i : Fin ring.length => (sVec i).val.bits).drop (π.val + 1) =
        List.ofFn fun i : Fin ring.length => (sIdeal i).val.bits := by
    have hset :
        (List.ofFn fun i : Fin ring.length => (sVec i).val.bits).set π.val
            (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk).val.bits =
          (List.ofFn fun i : Fin ring.length => (sVec i).val.bits).take π.val ++
            (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk).val.bits ::
              (List.ofFn fun i : Fin ring.length => (sVec i).val.bits).drop (π.val + 1) := by
      rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [π.isLt])]
    rw [← hset]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    by_cases h : i = π.val <;> simp [sIdeal, h, Fin.ext_iff, Ne.symm]
  rw [c0Out_eq_ideal_zero π cIdeal, sPi_eq_sub, hresp,
    lsagIdealEntries_to_stepCache F d h sk ring msg π hpk u sVec cIdeal cache0 hgood]

private theorem lsagSimPoint_inj_u (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (π : Fin ring.length) (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m) :
    Function.Injective fun u : ZMod (F.order d) =>
      F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal π := by
  intro u₁ u₂ hEq
  simp only [lsagSimPoint, ite_true, lsagHashPointWord] at hEq
  have hq := encWordLSAGHashQuery.injective hEq
  have hlhs := congrArg WordLSAGHashQuery.lhs hq
  dsimp only at hlhs
  rw [F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlhs
  exact F.smul_generator_injective d (F.encode_injective d hlhs)

private theorem lsagSimPoint_inj_s (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (π t : Fin ring.length) (ht : t ≠ π)
    (hpkRing : ring.all (fun pk => F.isElem (d, pk)) = true)
    (u : ZMod (F.order d)) (sVec : Fin ring.length → ZMod (F.order d))
    (cIdeal : Fin ring.length → BitString m) :
    Function.Injective fun s : ZMod (F.order d) =>
      F.lsagSimPoint d hWord keyImage ring msg π u (Function.update sVec t s) cIdeal t := by
  intro s₁ s₂ hEq
  have hpkMem : F.isElem (d, ring.getD t.val []) = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
    exact List.all_eq_true.mp hpkRing _ (List.getElem_mem t.isLt)
  obtain ⟨y, hy⟩ := (F.isElem_eq_true_iff d _).mp hpkMem
  simp only [lsagSimPoint, show (t = π) = False from eq_false ht, ite_false,
    Function.update_self, lsagStepCommitWord, lsagHashPointWord] at hEq
  have hlhs := congrArg WordLSAGHashQuery.lhs (encWordLSAGHashQuery.injective hEq)
  dsimp only at hlhs
  simp only [← hy, ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val] at hlhs
  have hadd := F.encode_injective d hlhs
  exact F.smul_generator_injective d (add_right_cancel hadd)

private theorem toOuterMeasure_uniform_mem_list_le {α β : Type} [Fintype α] [Nonempty α]
    {f : α → β} (hf : Function.Injective f) (L : List β) :
    (PMF.uniformOfFintype α).toOuterMeasure { a | f a ∈ L } ≤
      (L.length : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  let S : Finset α := Finset.univ.filter fun a => f a ∈ L
  have hsum : (∑ a : α, Set.indicator { a | f a ∈ L } (PMF.uniformOfFintype α) a) =
      (S.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    simp only [S, Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hcard : S.card ≤ L.length :=
    (Finset.card_le_card_of_injOn f (fun a ha => by simpa [S] using ha) hf.injOn).trans
      (List.toFinset_card_le L)
  rw [hsum, div_eq_mul_inv]
  gcongr

private theorem toOuterMeasure_iid_coord_mem_list_le {α β : Type} [Fintype α] [Nonempty α]
    {k : ℕ} (t : Fin k) (g : (Fin k → α) → β)
    (L : (Fin k → α) → List β) {M : ℕ}
    (hLupd : ∀ v a, L (Function.update v t a) = L v)
    (hLlen : ∀ v, (L v).length ≤ M)
    (hg : ∀ v, Function.Injective fun a => g (Function.update v t a)) :
    (PMF.iid (PMF.uniformOfFintype α) k).toOuterMeasure { v | g v ∈ L v } ≤
      (M : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [← PMF.iid_bind_update (PMF.uniformOfFintype α) t]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v => ?_
  calc
    ((PMF.uniformOfFintype α).bind fun y => PMF.pure (Function.update v t y)).toOuterMeasure
        { w | g w ∈ L w }
      = ((PMF.uniformOfFintype α).map (Function.update v t)).toOuterMeasure { w | g w ∈ L w } :=
          rfl
    _ = (PMF.uniformOfFintype α).toOuterMeasure { y | g (Function.update v t y) ∈ L v } := by
          rw [PMF.toOuterMeasure_map_apply]
          congr 1 with y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hLupd v y]
    _ ≤ ((L v).length : ℝ≥0∞) / Fintype.card α := toOuterMeasure_uniform_mem_list_le (hg v) (L v)
    _ ≤ (M : ℝ≥0∞) / Fintype.card α := by gcongr; exact hLlen v

private theorem toOuterMeasure_badPi_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m b : ℕ} (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (π : Fin ring.length) (keys : List (List Bool))
    (hkeys : keys.length ≤ b) :
    let badPi : Set (ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
        (Fin ring.length → BitString m)) :=
      { x | F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 π ∈
        keys ++ ((List.finRange ring.length).filter (fun t => decide (t ≠ π))).map
          (F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2) }
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
          (u, sVec, cIdeal)).toOuterMeasure badPi ≤
      ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d := by
  intro badPi
  have hswap :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
          (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
            (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
          (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).bind fun cIdeal =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]
    pmf_swap
  rw [hswap]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun sVec =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun cIdeal => ?_
  let L : List (List Bool) :=
    keys ++ ((List.finRange ring.length).filter (fun t => decide (t ≠ π))).map fun t =>
      let commit := F.lsagStepCommitWord d hWord keyImage (ring.getD t.val [])
        (sVec t).val.bits (List.ofFn (cIdeal t))
      lsagHashPointWord ring keyImage msg commit.1 commit.2
  have hLlen : L.length ≤ b + ring.length := by
    simp only [L, List.length_append, List.length_map]
    have hfil := List.length_filter_le (fun t : Fin ring.length => decide (t ≠ π))
      (List.finRange ring.length)
    rw [List.length_finRange] at hfil; omega
  have hpre :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun u => (u, sVec, cIdeal)).toOuterMeasure
        badPi = (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure
          { u | F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal π ∈ L } := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1 with u
    simp only [Set.mem_preimage, badPi, Set.mem_ofPred_eq, L, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor <;> rintro (h | ⟨t, ht, hpt⟩)
    · exact Or.inl h
    · right; refine ⟨t, ht, ?_⟩
      simpa only [lsagSimPoint, ht, ite_false] using hpt
    · exact Or.inl h
    · right; refine ⟨t, ht, ?_⟩
      simpa only [lsagSimPoint, ht, ite_false] using hpt
  rw [hpre]
  calc (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure _
      ≤ (L.length : ℝ≥0∞) / Fintype.card (ZMod (F.order d)) :=
        toOuterMeasure_uniform_mem_list_le
          (F.lsagSimPoint_inj_u d hWord keyImage ring msg π sVec cIdeal) L
    _ ≤ ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d := by
        rw [ZMod.card]; gcongr

private theorem toOuterMeasure_badOther_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m b : ℕ} (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (π t : Fin ring.length) (hne : t ≠ π)
    (hpkRing : ring.all (fun pk => F.isElem (d, pk)) = true) (keys : List (List Bool))
    (hkeys : keys.length ≤ b) :
    let Lother (sVec : Fin ring.length → ZMod (F.order d))
        (cIdeal : Fin ring.length → BitString m) : List (List Bool) :=
      keys ++ (List.finRange t.val).map fun j =>
        let jFin : Fin ring.length := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
        let commit := F.lsagStepCommitWord d hWord keyImage (ring.getD jFin.val [])
          (sVec jFin).val.bits (List.ofFn (cIdeal jFin))
        lsagHashPointWord ring keyImage msg commit.1 commit.2
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
          (u, sVec, cIdeal)).toOuterMeasure
      { x | t ≠ π ∧ F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 t ∈
        Lother x.2.1 x.2.2 } ≤
      ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d := by
  intro Lother
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun u => ?_
  have hswap2 :
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
          (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).bind fun cIdeal =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).map fun sVec =>
            (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
  rw [hswap2]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun cIdeal => ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hset : ((fun sVec => (u, sVec, cIdeal)) ⁻¹'
      { x | t ≠ π ∧ F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 t ∈
        Lother x.2.1 x.2.2 }) =
      { sVec | F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal t ∈
        Lother sVec cIdeal } := by
    ext sVec; simp [hne]
  rw [hset]
  calc (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).toOuterMeasure _
      ≤ ((b + ring.length : ℕ) : ℝ≥0∞) / Fintype.card (ZMod (F.order d)) :=
        toOuterMeasure_iid_coord_mem_list_le t
          (fun sVec => F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal t)
          (fun sVec => Lother sVec cIdeal)
          (fun sVec a =>
            congrArg (keys ++ ·) (List.map_congr_left fun (j : Fin t.val) _ => by
              dsimp only
              rw [Function.update_of_ne (Fin.ne_of_val_ne j.isLt.ne)]))
          (fun sVec => by
            simp only [Lother, List.length_append, List.length_map, List.length_finRange]
            have := t.isLt; omega)
          (fun sVec =>
            F.lsagSimPoint_inj_s d hWord keyImage ring msg π t hne hpkRing u sVec cIdeal)
    _ = ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d := by rw [ZMod.card]

private theorem lsag_mem_badSim_union (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (π : Fin ring.length) (keys : List (List Bool))
    {cache0 : List Bool → Option (List Bool)} (hmiss : ∀ x, x ∉ keys → cache0 x = none) :
    let Lother (t : Fin ring.length) (sVec : Fin ring.length → ZMod (F.order d))
        (cIdeal : Fin ring.length → BitString m) : List (List Bool) :=
      keys ++ (List.finRange t.val).map fun j =>
        let jFin : Fin ring.length := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
        let commit := F.lsagStepCommitWord d hWord keyImage (ring.getD jFin.val [])
          (sVec jFin).val.bits (List.ofFn (cIdeal jFin))
        lsagHashPointWord ring keyImage msg commit.1 commit.2
    { x : ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
        (Fin ring.length → BitString m) |
      ¬IsGoodSimPoints cache0
        (F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2) } ⊆
      { x | F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 π ∈
        keys ++ ((List.finRange ring.length).filter (fun t => decide (t ≠ π))).map
          (F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2) } ∪
      ⋃ t ∈ Finset.univ.erase π,
        { x | t ≠ π ∧ F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 t ∈
          Lother t x.2.1 x.2.2 } := by
  intro Lother ⟨u, sVec, cIdeal⟩ hx
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    Finset.mem_erase, Finset.mem_univ, and_true] at hnot
  obtain ⟨hpi, hoth⟩ := hnot
  have hltOther : ∀ {a b : Fin ring.length}, a ≠ π → b ≠ π → a.val < b.val →
      F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal a =
      F.lsagSimPoint d hWord keyImage ring msg π u sVec cIdeal b → False :=
    fun {a b} ha hb hlt hEq => by
    apply hoth b hb
    refine ⟨hb, List.mem_append_right _ (List.mem_map.mpr
      ⟨⟨a.val, hlt⟩, List.mem_finRange _, ?_⟩)⟩
    simpa only [lsagSimPoint, ha, ite_false] using hEq
  apply hx
  refine ⟨fun t => hmiss _ ?_, fun t₁ t₂ hEq => ?_⟩
  · by_cases ht : t = π
    · subst ht; exact fun hmem => hpi (List.mem_append_left _ hmem)
    · exact fun hmem => hoth t ht ⟨ht, List.mem_append_left _ hmem⟩
  · by_cases h1 : t₁ = π <;> by_cases h2 : t₂ = π
    · exact h1.trans h2.symm
    · exfalso; apply hpi
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t₂, by simp [h2], (h1 ▸ hEq).symm⟩)
    · exfalso; apply hpi
      exact List.mem_append_right _ (List.mem_map.mpr ⟨t₁, by simp [h1], h2 ▸ hEq⟩)
    · rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
      · exact False.elim (hltOther h1 h2 hlt hEq)
      · exact Fin.ext heq
      · exact False.elim (hltOther h2 h1 hgt hEq.symm)

private theorem toOuterMeasure_badSim_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {m : ℕ} (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    [NeZero ring.length] (π : Fin ring.length)
    (hpkRing : ring.all (fun pk => F.isElem (d, pk)) = true)
    {b : ℕ} {cache0 : List Bool → Option (List Bool)} (hc : IsBoundedCache b cache0) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
          (u, sVec, cIdeal)).toOuterMeasure
      { x | ¬IsGoodSimPoints cache0
        (F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2) } ≤
      (((ring.length * (b + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  rcases hc with ⟨keys, hkeys, hmiss⟩
  let badPi : Set (ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
      (Fin ring.length → BitString m)) :=
    { x | F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 π ∈
      keys ++ ((List.finRange ring.length).filter (fun t => decide (t ≠ π))).map
        (F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2) }
  let Lother (t : Fin ring.length) (sVec : Fin ring.length → ZMod (F.order d))
      (cIdeal : Fin ring.length → BitString m) : List (List Bool) :=
    keys ++ (List.finRange t.val).map fun j =>
      let jFin : Fin ring.length := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
      let commit := F.lsagStepCommitWord d hWord keyImage (ring.getD jFin.val [])
        (sVec jFin).val.bits (List.ofFn (cIdeal jFin))
      lsagHashPointWord ring keyImage msg commit.1 commit.2
  let badOther (t : Fin ring.length) :
      Set (ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
        (Fin ring.length → BitString m)) :=
    { x | t ≠ π ∧ F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2 t ∈
      Lother t x.2.1 x.2.2 }
  let μ := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
        (u, sVec, cIdeal)
  have hsub := F.lsag_mem_badSim_union d hWord keyImage ring msg π keys hmiss (m := m)
  have hpiBound := toOuterMeasure_badPi_le F d (m := m) hWord keyImage ring msg π keys hkeys
  have hothBound : ∀ t ∈ Finset.univ.erase π,
      μ.toOuterMeasure (badOther t) ≤ ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d :=
    fun t ht => toOuterMeasure_badOther_le F d hWord keyImage ring msg π t
      (Finset.mem_erase.mp ht).1 hpkRing keys hkeys
  have hbi : μ.toOuterMeasure (badPi ∪ ⋃ t ∈ Finset.univ.erase π, badOther t) ≤
      μ.toOuterMeasure badPi + ∑ t ∈ Finset.univ.erase π, μ.toOuterMeasure (badOther t) :=
    le_trans (MeasureTheory.measure_union_le _ _)
      (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le _ _))
  refine (μ.toOuterMeasure.mono hsub).trans (hbi.trans ?_)
  calc μ.toOuterMeasure badPi + ∑ t ∈ Finset.univ.erase π, μ.toOuterMeasure (badOther t)
      ≤ ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d +
          ∑ _t ∈ Finset.univ.erase π, ((b + ring.length : ℕ) : ℝ≥0∞) / F.order d :=
        add_le_add hpiBound (Finset.sum_le_sum hothBound)
    _ = ((1 + (ring.length - 1) : ℕ) : ℝ≥0∞) * (((b + ring.length : ℕ) : ℝ≥0∞) / F.order d) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ π), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = (((ring.length * (b + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
        have hk : 0 < ring.length := NeZero.pos ring.length
        rw [show 1 + (ring.length - 1) = ring.length by omega]
        push_cast; rw [mul_div_assoc', mul_comm]

/-- Functional-cache view of `lsagSignIdeal`. -/
private noncomputable def lsagSignIdealFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (cache : List Bool → Option (List Bool)) :
    PMF (WordLSAGSig × (List Bool → Option (List Bool))) := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length
  let sWords := List.ofFn fun i => (sVec i).val.bits
  let cWords := List.ofFn fun i => List.ofFn (cVec i)
  let entries := F.lsagIdealEntries d hWord keyImage ring msg sWords cWords
  return (⟨keyImage, cWords.getD 0 [], sWords.take ring.length⟩, lsagInsertFunc entries cache)

private theorem lsagSignIdeal_toFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    (F.lsagSignIdeal d m hWord keyImage ring msg table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      lsagSignIdealFunc F d m hWord keyImage ring msg (fun y => table.lookup y) := by
  simp only [lsagSignIdeal, lsagSignIdealFunc, lsagSignIdealWithCoins, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  refine congrArg (PMF.bind _) (funext fun cVec => ?_)
  dsimp only [Function.comp_def, Prod.map, id_eq]
  congr 1; congr 1; funext x; exact lookup_lsagInsertFreshTable _ _ x

private theorem lsagSignIdealFromCoins_eq_func (F : DecodablePrimeOrderGroupFamily)
    {d : F.Desc} (m : ℕ) (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) [NeZero ring.length] (π : Fin ring.length)
    (cache : List Bool → Option (List Bool)) :
    let hWord := F.encode d h
    let keyImage := F.encode d (sk • h)
    let fIdeal (x : ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
        (Fin ring.length → BitString m)) :=
      let sIdeal := Function.update x.2.1 π
        (x.1 - (ofBits (List.ofFn (x.2.2 π)) : ZMod (F.order d)) * sk)
      let entries := F.lsagIdealEntries d hWord keyImage ring msg
        (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (x.2.2 i))
      ((⟨keyImage, List.ofFn (x.2.2 0), List.ofFn fun i => (sIdeal i).val.bits⟩ : WordLSAGSig),
        lsagInsertFunc entries cache)
    (((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
          (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
            (u, sVec, cIdeal)).map fIdeal) =
      lsagSignIdealFunc F d m hWord keyImage ring msg cache := by
  intro hWord keyImage fIdeal
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hswap :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
          (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal =>
            fIdeal (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).bind fun cIdeal =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => fIdeal (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]
    pmf_swap
  rw [hswap]
  conv_rhs =>
    simp only [lsagSignIdealFunc, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun cIdeal => ?_)
  let shift := (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order d)) * sk
  have hshift : ∀ sVec : Fin ring.length → ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun u => fIdeal (u, sVec, cIdeal)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun y =>
          fIdeal (y + shift, sVec, cIdeal) := fun sVec => by
    simpa only [PMF.map, Function.comp_def, Equiv.coe_addRight] using
      (Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift)
        (fun u => PMF.pure (fIdeal (u, sVec, cIdeal)))).symm
  have hget : (List.ofFn fun i : Fin ring.length => List.ofFn (cIdeal i)).getD 0 [] =
      List.ofFn (cIdeal 0) := by simp [NeZero.pos ring.length]
  calc ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => fIdeal (u, sVec, cIdeal))
      = (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
          (PMF.uniformOfFintype (ZMod (F.order d))).map fun y =>
            let sIdeal := Function.update sVec π y
            (⟨keyImage, List.ofFn (cIdeal 0), List.ofFn fun i => (sIdeal i).val.bits⟩,
              lsagInsertFunc (F.lsagIdealEntries d hWord keyImage ring msg
                (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i)))
                cache) := by
          refine congrArg (PMF.bind _) (funext fun sVec => ?_)
          rw [hshift sVec]
          refine congrArg (PMF.map · _) (funext fun y => ?_)
          simp [fIdeal, shift, add_sub_cancel_right]
    _ = (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).map fun sIdeal =>
          let sWords := List.ofFn fun i => (sIdeal i).val.bits
          let cWords := List.ofFn fun i => List.ofFn (cIdeal i)
          (⟨keyImage, cWords.getD 0 [], sWords.take ring.length⟩,
            lsagInsertFunc (F.lsagIdealEntries d hWord keyImage ring msg sWords cWords) cache) := by
          conv_rhs => rw [← PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (F.order d))) π,
            PMF.map_bind]
          refine congrArg (PMF.bind _) (funext fun sVec => ?_)
          simp only [PMF.map_bind, PMF.pure_map]
          refine congrArg (PMF.bind _) (funext fun y => ?_)
          simp only [Function.comp_def, hget, List.take_of_length_le (by simp :
            (List.ofFn fun i : Fin ring.length => (Function.update sVec π y i).val.bits).length ≤
              ring.length)]

private theorem closeTo_lsagSignWord_lsagSignIdealFunc (F : DecodablePrimeOrderGroupFamily)
    {n m b : ℕ} {d : F.Desc} (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) [NeZero ring.length] (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (hpre : F.lsagSignPrecheck d (F.encode d h) ring π.val = true)
    (table : List (List Bool × List Bool)) (hc : IsBoundedCache b (fun y => table.lookup y)) :
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m (F.encode d h) ring msg π.val sk.val.bits) table).map
          (Prod.map id fun tbl y => tbl.lookup y))
      (lsagSignIdealFunc F d m (F.encode d h) (F.encode d (sk • h)) ring msg
        (fun y => table.lookup y))
      (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ring.length * (b + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  let hWord := F.encode d h
  let keyImage := F.encode d (sk • h)
  have hki : F.lsagKeyImage d hWord sk.val.bits = keyImage := by
    simp [lsagKeyImage, hWord, keyImage, F.smul_encode]
  have hpkRing : ring.all (fun pk => F.isElem (d, pk)) = true :=
    (by simpa [lsagSignPrecheck] using hpre : _ ∧ _).2
  rw [lsagSignWord_toFunc F m hWord ring msg π.val sk.val.bits hpre table]
  let μ := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length).bind fun sVec =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length).map fun cIdeal => (u, sVec, cIdeal)
  let fReal (x : ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
      (Fin ring.length → BitString m)) :=
    lsagSignFromIdealCoins F d hWord keyImage ring msg π sk.val.bits x.1 x.2.1 x.2.2
      (fun y => table.lookup y)
  let fIdeal (x : ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
      (Fin ring.length → BitString m)) :=
    let sIdeal := Function.update x.2.1 π
      (x.1 - (ofBits (List.ofFn (x.2.2 π)) : ZMod (F.order d)) * sk)
    let entries := F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (x.2.2 i))
    ((⟨keyImage, List.ofFn (x.2.2 0), List.ofFn fun i => (sIdeal i).val.bits⟩ : WordLSAGSig),
      lsagInsertFunc entries (fun y => table.lookup y))
  have hcoins : CloseTo
      ((ProbComp.eval (F.lsagSignSampleCoins n d ring.length)).bind fun p =>
        lsagSignWithCoinsFunc F d m hWord ring msg π.val sk.val.bits p.1 p.2
          (fun y => table.lookup y))
      (μ.map fReal) (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have h1 := ((closeTo_lsagSignSampleCoins F n d ring.length).symm).bind_left
      fun p => lsagSignWithCoinsFunc F d m hWord ring msg π.val sk.val.bits p.1 p.2
        (fun y => table.lookup y)
    rw [PMF.bind_bind] at h1
    have hrealEq :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.map (fun sVec => (a.val, List.ofFn fun i => (sVec i).val.bits))
            (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length)).bind fun p =>
              lsagSignWithCoinsFunc F d m hWord ring msg π.val sk.val.bits p.1 p.2
                (fun y => table.lookup y)) = μ.map fReal := by
      simp only [μ, PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun sVec => ?_))
      rw [lsagSignWithCoinsFunc_eq_ideal_coins, hki, PMF.map_comp]
      rfl
    rwa [hrealEq] at h1
  let bad := { x : ZMod (F.order d) × (Fin ring.length → ZMod (F.order d)) ×
      (Fin ring.length → BitString m) |
    ¬IsGoodSimPoints (fun y => table.lookup y)
      (F.lsagSimPoint d hWord keyImage ring msg π x.1 x.2.1 x.2.2) }
  have hgoodEq : ∀ x ∉ bad, fReal x = fIdeal x := fun ⟨u, sVec, cIdeal⟩ hnot =>
    lsagSignFromIdealCoins_agree_on_good F d h sk ring msg π hpk u sVec cIdeal _ (not_not.mp hnot)
  have hbad0 : CloseTo (μ.map fReal) (μ.map fIdeal) (μ.toOuterMeasure bad) := by
    simpa only [PMF.bind_pure_comp] using Cslib.Interactive.CloseTo.bind_of_eq_on μ
      (PMF.pure ∘ fReal) (PMF.pure ∘ fIdeal) bad fun a _ hnot => congrArg PMF.pure (hgoodEq a hnot)
  have hbad := CloseTo.mono hbad0
    (toOuterMeasure_badSim_le F d hWord keyImage ring msg π hpkRing hc)
  have hideal : μ.map fIdeal =
      lsagSignIdealFunc F d m hWord keyImage ring msg (fun y => table.lookup y) := by
    simpa only [μ, PMF.map_bind, PMF.map_comp, Function.comp_def] using
      lsagSignIdealFromCoins_eq_func F m h sk ring msg π (fun y => table.lookup y)
  rw [← hideal]
  simpa only [ENNReal.coe_add] using CloseTo.trans hcoins hbad

/-- Functional-cache ideal word-ROM handler mirroring `lsagIdealROHandler`. -/
private noncomputable def lsagIdealFuncROHandler (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) :
    Bool × List Bool → StateT LSAGFuncState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStepFunc m x st.cache
    return (res.1, { st with cache := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if pkList.contains pk then do
        let keyImage := F.smul (d, beta.val, pk)
        let res ← lsagSignIdealFunc F d m hWord keyImage req.ring req.msg st.cache
        return (encWordLSAGSig res.1,
          { cache := res.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      else
        PMF.pure ([], st)
    else
      PMF.pure ([], st)

private theorem lsagIdealROHandler_toFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (q : Bool × List Bool) (st : LSAGOracleState) :
    (F.lsagIdealROHandler d m hWord pkList beta q st).map (Prod.map id lsagStateToFunc) =
      lsagIdealFuncROHandler F d m hWord pkList beta q (lsagStateToFunc st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagIdealROHandler, lsagIdealFuncROHandler, lsagStateToFunc]
    split_ifs with hpre hpk
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [← lsagSignIdeal_toFunc F d m hWord _ _ _ st.table, PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun res => ?_)
      rw [PMF.pure_map]
      rfl
    · rw [PMF.pure_map]; rfl
    · rw [PMF.pure_map]; rfl
  · dsimp only [lsagIdealROHandler, lsagIdealFuncROHandler, lsagStateToFunc]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [← lsagHashStep_toFunc m word st.table, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun res => ?_)
    rw [PMF.pure_map]
    rfl

private theorem runWith_lsagHashStep_toFunc {α : Type} (m : ℕ)
    (program : FunctionOracleComp Bool α) (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      program table).map (Prod.map id fun tbl y => tbl.lookup y) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
        program (fun y => table.lookup y) :=
  ProbOracleComp.runWith_map_state _ _ (fun tbl y => tbl.lookup y)
    (fun q s => lsagHashStep_toFunc m q.2 s) program table

private theorem runWith_lsagIdealROHandler_toFunc (F : DecodablePrimeOrderGroupFamily)
    {α : Type} (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (program : FunctionOracleComp Bool α) (st : LSAGOracleState) :
    (ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta) program st).map
        (Prod.map id lsagStateToFunc) =
      ProbOracleComp.runWith (lsagIdealFuncROHandler F d m hWord pkList beta) program
        (lsagStateToFunc st) :=
  ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
    (fun q s => F.lsagIdealROHandler_toFunc d m hWord pkList beta q s) program st

private noncomputable def lsagRestrictedIdealFuncROHandler (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGFuncState PMF (List Bool)
  | (true, x), st => lsagIdealFuncROHandler F d m hWord pkList beta (true, x) st
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else lsagIdealFuncROHandler F d m hWord pkList beta (false, reqWord) st

private theorem lsagRestrictedIdealROHandler_toFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (beta : ZMod (F.order d)) (forbid : List Bool → Bool)
    (q : Bool × List Bool) (st : LSAGOracleState) :
    (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid q st).map
        (Prod.map id lsagStateToFunc) =
      lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid q (lsagStateToFunc st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedIdealROHandler, lsagRestrictedIdealFuncROHandler]
    split_ifs
    · rw [PMF.pure_map]; rfl
    · exact F.lsagIdealROHandler_toFunc d m hWord pkList beta (false, word) st
  · exact F.lsagIdealROHandler_toFunc d m hWord pkList beta (true, word) st

/-- Running a function oracle program with `lsagRestrictedIdealROHandler` gives the same marginal
output distribution for any two oracle states with equal lookup tables, signed pairs, and signed
honest keys. -/
theorem runWith_lsagRestrictedIdealROHandler_congr_state {α : Type}
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) (forbid : List Bool → Bool)
    (program : FunctionOracleComp Bool α) {s₁ s₂ : LSAGOracleState}
    (htbl : (fun y => s₁.table.lookup y) = fun y => s₂.table.lookup y)
    (hpairs : s₁.signedPairs = s₂.signedPairs)
    (hkeys : s₁.signedHonestKeys = s₂.signedHonestKeys) :
    (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s₁).map Prod.fst =
      (ProbOracleComp.runWith
        (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s₂).map Prod.fst := by
  have hrun : ∀ s, (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) program s).map Prod.fst =
      (ProbOracleComp.runWith
        (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) program
        (lsagStateToFunc s)).map Prod.fst := fun s => by
    rw [← ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
      (fun q st => F.lsagRestrictedIdealROHandler_toFunc d m hWord pkList beta forbid q st)]
    rw [PMF.map_comp]; rfl
  have hst : lsagStateToFunc s₁ = lsagStateToFunc s₂ := by
    ext <;> simp [lsagStateToFunc, htbl, hpairs, hkeys]
  rw [hrun s₁, hrun s₂, hst]

private theorem isBoundedCache_lsagHashStep {m b : ℕ} {x : List Bool}
    {table : List (List Bool × List Bool)} (hc : IsBoundedCache b (fun y => table.lookup y))
    {ans : List Bool} {table' : List (List Bool × List Bool)}
    (hmem : (ans, table') ∈ (lsagHashStep m x table).support) :
    IsBoundedCache (b + 1) (fun y => table'.lookup y) := by
  dsimp only [lsagHashStep] at hmem
  cases hlu : table.lookup x with
  | some a =>
    rw [hlu, PMF.support_pure] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact isBoundedCache_mono (Nat.le_succ b) hc
  | none =>
    rw [hlu, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨c, _, hcEq⟩
    cases hcEq
    rw [Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate]
    exact isBoundedCache_update hc x (List.ofFn c)

private theorem isQueryBounded_iterate {α Query : Type} {spec : Query → Type} {k : ℕ}
    (step : α → ProbOracleComp spec α) (hstep : ∀ a, ProbOracleComp.IsQueryBounded (step a) k) :
    ∀ steps init, ProbOracleComp.IsQueryBounded (OracleComp.iterate steps step init) (steps * k)
  | 0, init => by
    dsimp only [OracleComp.iterate]; rw [Nat.zero_mul]; exact IsCostBounded.pure init 0
  | steps + 1, init => by
    rw [OracleComp.iterate_succ_bind, show (steps + 1) * k = k + steps * k by ring]
    exact IsCostBounded.bind (hstep init) (fun a => isQueryBounded_iterate step hstep steps a)

private theorem isQueryBounded_lsagSignStep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (signerIdx : ℕ) (sWords : List (List Bool))
    (state : ℕ × List Bool × List Bool) :
    ProbOracleComp.IsQueryBounded
      (F.lsagSignStep d m hWord keyImage ring msg signerIdx sWords state) 1 := by
  dsimp only [lsagSignStep]
  let commit := F.lsagStepCommitWord d hWord keyImage
    (ring.getD ((signerIdx + 1 + state.1) % ring.length) [])
    (sWords.getD ((signerIdx + 1 + state.1) % ring.length) []) state.2.1
  have hq : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (true, lsagHashPointWord ring keyImage msg commit.1 commit.2)) 1 :=
    IsCostBounded.query (Sum.inr (true, _))
  have hm := (isCostBounded_map_iff (List.take m) _ 1).mpr hq
  exact IsCostBounded.bind hm fun _ => IsCostBounded.pure _ 0

private theorem isQueryBounded_lsagSignWord (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (signerIdx : ℕ) (skWord : List Bool) :
    ProbOracleComp.IsQueryBounded
      (F.lsagSignWord n d m hWord ring msg signerIdx skWord) (max 1 ring.length) := by
  dsimp only [lsagSignWord]
  by_cases hpre : F.lsagSignPrecheck d hWord ring signerIdx = true
  · simp only [hpre, ite_true, lsagSignLoop]
    have hpos : 0 < ring.length := by
      simp only [lsagSignPrecheck, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hpre
      exact List.length_pos_of_ne_nil hpre.1.1.2
    have hsamp : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := fun _ : Bool × List Bool => List Bool)
          (F.lsagSignSampleCoins n d ring.length)) 0 :=
      ProbOracleComp.isCostBounded_sample (fun _ => 1) (F.lsagSignSampleCoins n d ring.length)
    refine IsCostBounded.mono ?_
      (show 0 + (1 + (ring.length - 1) * 1) ≤ max 1 ring.length by omega)
    exact IsCostBounded.bind hsamp (m := 1 + (ring.length - 1) * 1) fun coins =>
      IsCostBounded.bind
        ((isCostBounded_map_iff (List.take m) _ 1).mpr
          (ProbOracleComp.isCostBounded_query (fun _ => 1)
            (true, lsagHashPointWord ring (F.lsagKeyImage d hWord skWord) msg
              (F.smul (d, coins.1, F.encode d (F.generator d)))
              (F.smul (d, coins.1, hWord)))))
        (m := (ring.length - 1) * 1) fun cStart =>
          (isCostBounded_map_iff _ _ ((ring.length - 1) * 1)).mpr
            (isQueryBounded_iterate (k := 1) _
              (F.isQueryBounded_lsagSignStep d m hWord (F.lsagKeyImage d hWord skWord)
                ring msg signerIdx coins.2)
              (ring.length - 1) _)
  · simp only [hpre]
    exact IsCostBounded.pure _ _

private theorem runWith_lsagHashStep_invariant {α : Type} {m k : ℕ}
    {Inv : ℕ → List (List Bool × List Bool) → Prop}
    (hmono : ∀ {b₁ b₂ table}, b₁ ≤ b₂ → Inv b₁ table → Inv b₂ table)
    (hstep : ∀ {b table x ans table'}, Inv b table →
      (ans, table') ∈ (lsagHashStep m x table).support → Inv (b + 1) table')
    {p : FunctionOracleComp Bool α} (hp : ProbOracleComp.IsQueryBounded p k)
    {b : ℕ} {table : List (List Bool × List Bool)} (hInv : Inv b table)
    {a : α} {table' : List (List Bool × List Bool)}
    (hmem : (a, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s) p table).support) :
    Inv (b + k) table' := by
  induction hp generalizing b table with
  | pure x n =>
    rw [ProbOracleComp.runWith_pure, PMF.support_pure] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact hmono (Nat.le_add_right b n) hInv
  | liftBind q cont n hcont ih =>
    cases q with
    | inl r =>
      change (a, table') ∈ (ProbOracleComp.runWith _
        (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) table).support at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.bind_map, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨ans, _, hmem⟩
      simpa only [Sum.elim_inl, Nat.add_zero] using ih ans hInv hmem
    | inr req =>
      change (a, table') ∈ (ProbOracleComp.runWith _
        (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)
        table).support at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨ans, table₁⟩, hst, hrest⟩
      simpa only [Sum.elim_inr, Nat.add_assoc, Nat.add_comm 1 n] using
        ih ans (hstep hInv hst) hrest

private theorem isBoundedCache_runWith_lsagHashStep {α : Type} {m b k : ℕ}
    {p : FunctionOracleComp Bool α} (hp : ProbOracleComp.IsQueryBounded p k)
    {table : List (List Bool × List Bool)} (hc : IsBoundedCache b (fun y => table.lookup y))
    {a : α} {table' : List (List Bool × List Bool)}
    (hmem : (a, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s) p table).support) :
    IsBoundedCache (b + k) (fun y => table'.lookup y) :=
  runWith_lsagHashStep_invariant
    (Inv := fun b tbl => IsBoundedCache b (fun y => tbl.lookup y))
    (fun hle ht => isBoundedCache_mono hle ht)
    (fun ht hst => isBoundedCache_lsagHashStep ht hst)
    hp hc hmem

private theorem isBoundedCache_lsagWordROHandler (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax : ℕ} {d : F.Desc} {hWord : List Bool}
    {keyPairs : List (List Bool × List Bool)} {q : Bool × List Bool} {st : LSAGOracleState}
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hring : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    {ans : List Bool} {st' : LSAGOracleState}
    (hmem : (ans, st') ∈ (F.lsagWordROHandler n d m hWord keyPairs q st).support) :
    IsBoundedCache (b + max 1 ringMax) (fun y => st'.table.lookup y) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagWordROHandler] at hmem
    split_ifs at hmem with hpre
    · split at hmem
      · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
        rcases hmem with ⟨⟨sig, tbl'⟩, hrun, hpure⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj hpure
        have hb := isBoundedCache_runWith_lsagHashStep
          (F.isQueryBounded_lsagSignWord n d m hWord _ _ _ _) hc hrun
        have hlen := hring rfl
        exact isBoundedCache_mono (Nat.add_le_add_left (max_le_max le_rfl hlen) b) hb
      · rw [PMF.support_pure] at hmem
        obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
        exact isBoundedCache_mono (Nat.le_add_right b _) hc
    · rw [PMF.support_pure] at hmem
      obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
      exact isBoundedCache_mono (Nat.le_add_right b _) hc
  · dsimp only [lsagWordROHandler] at hmem
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨res, tbl'⟩, hstep, _, rfl⟩
    exact isBoundedCache_mono (Nat.add_le_add_left (le_max_left 1 ringMax) b)
      (isBoundedCache_lsagHashStep hc hstep)

private theorem find?_keyPairs_iff_contains (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {L : ℕ} (sks : Fin L → ZMod (F.order d)) (pk : List Bool) :
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    (keyPairs.find? (fun p => p.1 == pk) = none → pkList.contains pk = false) ∧
      (∀ pk' skWord, keyPairs.find? (fun p => p.1 == pk) = some (pk', skWord) →
        pkList.contains pk = true ∧ ∃ π : Fin L,
          pk = F.encode d (sks π • F.generator d) ∧ skWord = (sks π).val.bits) := by
  intro keyPairs pkList
  constructor
  · intro hnone
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨pair, hpair, hpk⟩
    have hfalse := List.find?_eq_none.mp hnone pair hpair
    rw [hpk, beq_self_eq_true] at hfalse
    exact hfalse rfl
  · intro pk' skWord hsome
    have hmem := List.mem_of_find?_eq_some hsome
    have hbeq : (pk' == pk) = true :=
      List.find?_some (p := fun p : List Bool × List Bool => p.1 == pk) hsome
    have hpkEq : pk' = pk := beq_iff_eq.mp hbeq
    have hcon : pkList.contains pk = true :=
      List.contains_iff_mem.mpr (hpkEq ▸ List.mem_map.mpr ⟨(pk', skWord), hmem, rfl⟩)
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨π, hpi⟩
    have hpkF : pk = F.encode d (sks π • F.generator d) :=
      hpkEq.symm.trans (congrArg Prod.fst hpi.symm)
    have hskF : skWord = (sks π).val.bits := congrArg Prod.snd hpi.symm
    exact ⟨hcon, π, hpkF, hskF⟩

private theorem closeTo_lsagWordROHandler_signSome (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax L : ℕ} (d : F.Desc) (beta : ZMod (F.order d))
    (sks : Fin L → ZMod (F.order d)) (word : List Bool) (st : LSAGOracleState)
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hlen : (decoderWordLSAGSignReq.decode word).ring.length ≤ ringMax)
    (hpre : F.lsagSignPrecheck d (F.encode d (beta • F.generator d))
      (decoderWordLSAGSignReq.decode word).ring
      (decoderWordLSAGSignReq.decode word).signerIdx = true)
    (pk' skWord : List Bool)
    (hfind : (List.ofFn fun i : Fin L => (F.encode d (sks i • F.generator d),
      (sks i).val.bits)).find? (fun p => p.1 ==
        (decoderWordLSAGSignReq.decode word).ring.getD
          (decoderWordLSAGSignReq.decode word).signerIdx []) = some (pk', skWord)) :
    let req := decoderWordLSAGSignReq.decode word
    let pk := req.ring.getD req.signerIdx []
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m hWord req.ring req.msg req.signerIdx skWord) st.table).bind fun r =>
          PMF.pure (encWordLSAGSig r.1, lsagStateToFunc
            { table := r.2, signedPairs := (req.ring, req.msg) :: st.signedPairs,
              signedHonestKeys := pk :: st.signedHonestKeys }))
      (if pkList.contains pk then
        (lsagSignIdealFunc F d m hWord (F.smul (d, beta.val, pk)) req.ring req.msg
          (lsagStateToFunc st).cache).bind fun r =>
          PMF.pure (encWordLSAGSig r.1,
            { cache := r.2, signedPairs := (req.ring, req.msg) :: (lsagStateToFunc st).signedPairs,
              signedHonestKeys := pk :: (lsagStateToFunc st).signedHonestKeys })
      else PMF.pure ([], lsagStateToFunc st))
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMax * (b + ringMax) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) : ℝ≥0∞) := by
  intro req pk hWord keyPairs pkList
  have hkp := F.find?_keyPairs_iff_contains d sks pk
  obtain ⟨hcon, π, hpkF, hskF⟩ := hkp.2 pk' skWord hfind
  rw [hcon]
  simp only [ite_true]
  have hlt : req.signerIdx < req.ring.length := by
    simp only [lsagSignPrecheck, Bool.and_eq_true, decide_eq_true_eq] at hpre
    exact hpre.1.2
  have : NeZero req.ring.length := ⟨Nat.ne_zero_of_lt hlt⟩
  let sIdx : Fin req.ring.length := ⟨req.signerIdx, hlt⟩
  have hkeyImg : F.encode d (sks π • (beta • F.generator d)) = F.smul (d, beta.val, pk) := by
    rw [← mul_smul, mul_comm, mul_smul, hpkF, F.smul_encode, ZMod.natCast_zmod_val]
  have hsign := closeTo_lsagSignWord_lsagSignIdealFunc F (n := n) (m := m) (b := b)
    (beta • F.generator d) (sks π) req.ring req.msg sIdx hpkF hpre st.table hc
  let mkFunc : WordLSAGSig × (List Bool → Option (List Bool)) → List Bool × LSAGFuncState :=
    fun res => (encWordLSAGSig res.1,
      { cache := res.2, signedPairs := (req.ring, req.msg) :: st.signedPairs,
        signedHonestKeys := pk :: st.signedHonestKeys })
  have hsignMap := hsign.map mkFunc
  rw [PMF.map_comp, ← hskF] at hsignMap
  have hleftEq :
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m hWord req.ring req.msg req.signerIdx skWord) st.table).map
          (mkFunc ∘ Prod.map id fun tbl y => tbl.lookup y) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m hWord req.ring req.msg req.signerIdx skWord) st.table).bind
          fun r => PMF.pure (encWordLSAGSig r.1, lsagStateToFunc
            { table := r.2, signedPairs := (req.ring, req.msg) :: st.signedPairs,
              signedHonestKeys := pk :: st.signedHonestKeys }) := by
    simp only [PMF.map, Function.comp_def]; rfl
  have hrightEq :
      (lsagSignIdealFunc F d m hWord (F.encode d (sks π • (beta • F.generator d)))
        req.ring req.msg (fun y => st.table.lookup y)).map mkFunc =
      (lsagSignIdealFunc F d m hWord (F.smul (d, beta.val, pk)) req.ring req.msg
        (lsagStateToFunc st).cache).bind fun res => PMF.pure (mkFunc res) := by
    rw [hkeyImg]; rfl
  rw [hleftEq, hrightEq] at hsignMap
  exact hsignMap.mono (ENNReal.coe_le_coe.mpr (by dsimp only [req]; gcongr))

private theorem closeTo_lsagWordROHandler_step (F : DecodablePrimeOrderGroupFamily)
    {n m b ringMax L : ℕ} (d : F.Desc) (beta : ZMod (F.order d))
    (sks : Fin L → ZMod (F.order d)) (q : Bool × List Bool) (st : LSAGOracleState)
    (hc : IsBoundedCache b (fun y => st.table.lookup y))
    (hring : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    CloseTo
      ((F.lsagWordROHandler n d m hWord keyPairs q st).map (Prod.map id lsagStateToFunc))
      (lsagIdealFuncROHandler F d m hWord pkList beta q (lsagStateToFunc st))
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMax * (b + ringMax) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) : ℝ≥0∞) := by
  intro hWord keyPairs pkList
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagWordROHandler, lsagIdealFuncROHandler]
    let req := decoderWordLSAGSignReq.decode word
    by_cases hpre : F.lsagSignPrecheck d hWord req.ring req.signerIdx = true
    · simp only [req, hpre, ite_true]
      let pk := req.ring.getD req.signerIdx []
      cases hfind : keyPairs.find? (fun p => p.1 == pk) with
      | none =>
        rw [(F.find?_keyPairs_iff_contains d sks pk).1 hfind]
        simp only [Bool.false_eq_true, ite_false, PMF.pure_map]
        exact (CloseTo.refl _).mono zero_le
      | some p =>
        rcases p with ⟨pk', skWord⟩
        simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
          Prod.map, id_eq, hWord, pkList, keyPairs]
          using F.closeTo_lsagWordROHandler_signSome d beta sks word st hc (hring rfl) hpre
            pk' skWord hfind
    · have hpreF : F.lsagSignPrecheck d hWord req.ring req.signerIdx = false :=
        Bool.eq_false_iff.mpr hpre
      simp only [req, hpreF, Bool.false_eq_true, ite_false, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · dsimp only [lsagWordROHandler, lsagIdealFuncROHandler, lsagStateToFunc]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hstep := lsagHashStep_toFunc m word st.table
    rw [← hstep, PMF.bind_map, PMF.map_bind]
    simp only [PMF.pure_map, Function.comp_def, Prod.map, id_eq]
    exact (CloseTo.refl _).mono zero_le

private theorem closeTo_runWith_boundedCache {α σ₁ σ₂ : Type}
    (h1 : Bool × List Bool → StateT σ₁ PMF (List Bool))
    (h2 : Bool × List Bool → StateT σ₂ PMF (List Bool))
    (repr : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop) (P : Bool × List Bool → Prop)
    (stepMax : ℕ) (err : ℕ → ℝ≥0) (hmono : ∀ b₁ b₂, b₁ ≤ b₂ → err b₁ ≤ err b₂)
    (hstep : ∀ q s b, inv b s → P q → CloseTo ((h1 q s).map (Prod.map id repr)) (h2 q (repr s))
      (err b : ℝ≥0∞))
    (hpres : ∀ q s b a s', inv b s → P q → (a, s') ∈ (h1 q s).support → inv (b + stepMax) s')
    (prog : FunctionOracleComp Bool α) {Q : ℕ} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy P) :
    ∀ b s, inv b s →
      CloseTo ((ProbOracleComp.runWith h1 prog s).map (Prod.map id repr))
        (ProbOracleComp.runWith h2 prog (repr s))
        ((((Q : ℕ) : ℝ≥0) * err (b + Q * stepMax) : ℝ≥0) : ℝ≥0∞) := by
  induction hd with
  | pure x N =>
    intro b s _
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont N _ ih =>
    intro b s hs
    cases q with
    | inl r =>
      have hq' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change CloseTo
        ((ProbOracleComp.runWith h1 (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) s).map
          (Prod.map id repr))
        (ProbOracleComp.runWith h2 (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) (repr s))
        _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
        PMF.map_bind]
      exact CloseTo.bind_right _ fun ans _ => ih ans (hq' ans) b s hs
    | inr req =>
      obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change CloseTo
        ((ProbOracleComp.runWith h1 (ProbOracleComp.query req >>= cont) s).map (Prod.map id repr))
        (ProbOracleComp.runWith h2 (ProbOracleComp.query req >>= cont) (repr s)) _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      have hs1 := hstep req s b hs hreq
      have hcont : ∀ p ∈ (h1 req s).support,
          CloseTo ((ProbOracleComp.runWith h1 (cont p.1) p.2).map (Prod.map id repr))
            (ProbOracleComp.runWith h2 (cont p.1) (repr p.2))
            ((((N : ℕ) : ℝ≥0) * err ((b + stepMax) + N * stepMax) : ℝ≥0) : ℝ≥0∞) := fun p hp =>
        ih p.1 (hcontQ p.1) (b + stepMax) p.2 (hpres req s b p.1 p.2 hs hreq hp)
      have h2bind := hs1.bind_left fun y => ProbOracleComp.runWith h2 (cont y.1) y.2
      rw [PMF.bind_map] at h2bind
      have hrest := (CloseTo.bind_right (h1 req s) hcont).trans h2bind
      refine hrest.mono ?_
      have hsum : b + stepMax + N * stepMax = b + (N + 1) * stepMax := by ring
      have hle : b ≤ b + (N + 1) * stepMax := Nat.le_add_right _ _
      have herr := hmono b (b + (N + 1) * stepMax) hle
      rw [hsum]
      calc ((((N : ℕ) : ℝ≥0) * err (b + (N + 1) * stepMax) : ℝ≥0) : ℝ≥0∞) + err b
          = ((((N : ℕ) : ℝ≥0) * err (b + (N + 1) * stepMax) + err b : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.coe_add]
        _ ≤ ((((N + 1 : ℕ) : ℝ≥0) * err (b + (N + 1) * stepMax) : ℝ≥0) : ℝ≥0∞) := by
            refine ENNReal.coe_le_coe.mpr ?_
            calc ((N : ℕ) : ℝ≥0) * err _ + err b
                ≤ ((N : ℕ) : ℝ≥0) * err _ + err _ := add_le_add_right herr _
              _ = ((N + 1 : ℕ) : ℝ≥0) * err _ := by push_cast; ring

private theorem closeTo_runWith_lsagWordROHandler_ideal (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {n m ringMax L : ℕ} (d : F.Desc) (beta : ZMod (F.order d))
    (sks : Fin L → ZMod (F.order d)) (prog : FunctionOracleComp Bool α)
    {Q : ℕ} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ∀ {b : ℕ} (st : LSAGOracleState), IsBoundedCache b (fun y => st.table.lookup y) →
      let hWord := F.encode d (beta • F.generator d)
      let keyPairs := List.ofFn fun i : Fin L =>
        (F.encode d (sks i • F.generator d), (sks i).val.bits)
      let pkList := keyPairs.map Prod.fst
      let stepMax := max 1 ringMax
      let err : ℝ≥0 := ((Q : ℕ) : ℝ≥0) *
        ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
          ((ringMax * (b + Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d)
      CloseTo
        ((ProbOracleComp.runWith (F.lsagWordROHandler n d m hWord keyPairs) prog st).map
          (Prod.map id lsagStateToFunc))
        (ProbOracleComp.runWith (lsagIdealFuncROHandler F d m hWord pkList beta) prog
          (lsagStateToFunc st))
        (err : ℝ≥0∞) := by
  intro b st hc hWord keyPairs pkList stepMax err
  exact closeTo_runWith_boundedCache (F.lsagWordROHandler n d m hWord keyPairs)
    (lsagIdealFuncROHandler F d m hWord pkList beta) lsagStateToFunc
    (fun b' s => IsBoundedCache b' (fun y => s.table.lookup y))
    (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    stepMax
    (fun b' => ((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((ringMax * (b' + ringMax) : ℕ) : ℝ≥0) / F.order d)
    (fun _ _ h => by gcongr)
    (fun q s b' hb hq => F.closeTo_lsagWordROHandler_step (n := n) (m := m) d beta sks q s hb hq)
    (fun q s b' a s' hb hq hmem => F.isBoundedCache_lsagWordROHandler hb hq hmem)
    prog hd hq b st hc

private theorem isBoundedCache_of_table_length_le (table : List (List Bool × List Bool)) :
    IsBoundedCache table.length (fun y => table.lookup y) :=
  ⟨table.map Prod.fst, by simp, fun _ hx => List.lookup_eq_none_iff.mpr fun p hp =>
    bne_iff_ne.mpr fun h => hx (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-- Replace word-level LSAG signing (`lsagSignWord`) by ideal key-less simulation
(`lsagSignIdeal`) inside any continuation `cont` that depends on the random-oracle table only
through `table.lookup`. -/
theorem closeTo_bind_lsagSignWord_lsagSignIdeal {β : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m : ℕ} {d : F.Desc}
    (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (hpre : F.lsagSignPrecheck d (F.encode d h) ring π.val = true)
    (table : List (List Bool × List Bool))
    (cont : WordLSAGSig → List (List Bool × List Bool) → PMF β)
    (hinv : ∀ sig t₁ t₂, (fun y => t₁.lookup y) = (fun y => t₂.lookup y) →
      cont sig t₁ = cont sig t₂) :
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m (F.encode d h) ring msg π.val sk.val.bits) table).bind
          fun p => cont p.1 p.2)
      ((F.lsagSignIdeal d m (F.encode d h) (F.encode d (sk • h)) ring msg table).bind
          fun p => cont p.1 p.2)
      (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ring.length * (table.length + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  classical
  have : NeZero ring.length := ⟨π.pos.ne'⟩
  let repr : (List Bool → Option (List Bool)) → List (List Bool × List Bool) :=
    Function.extend (fun t : List (List Bool × List Bool) => fun y => t.lookup y) id (fun _ => [])
  have hrepr : ∀ sig (t : List (List Bool × List Bool)),
      cont sig t = cont sig (repr (fun y => t.lookup y)) := by
    intro sig t
    have hEx : ∃ t' : List (List Bool × List Bool), (fun y => t'.lookup y) = fun y => t.lookup y :=
      ⟨t, rfl⟩
    refine hinv sig t (repr (fun y => t.lookup y)) ?_
    simp only [repr, Function.extend, dite_eq_left hEx]
    exact hEx.choose_spec.symm
  let contF : WordLSAGSig × (List Bool → Option (List Bool)) → PMF β :=
    fun p => cont p.1 (repr p.2)
  have hsign := F.closeTo_lsagSignWord_lsagSignIdealFunc (n := n) (m := m) h sk ring msg π
    hpk hpre table (isBoundedCache_of_table_length_le table)
  have hbind := hsign.bind_left contF
  rw [PMF.bind_map, ← F.lsagSignIdeal_toFunc, PMF.bind_map] at hbind
  simpa only [Function.comp_def, Prod.map, id_eq, contF, ← hrepr] using hbind

private theorem table_length_runWith_lsagHashStep_le {α : Type} {m k : ℕ}
    {p : FunctionOracleComp Bool α} (hp : ProbOracleComp.IsQueryBounded p k)
    {table : List (List Bool × List Bool)} {a : α} {table' : List (List Bool × List Bool)}
    (hmem : (a, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s) p table).support) :
    table'.length ≤ table.length + k :=
  runWith_lsagHashStep_invariant
    (Inv := fun b t => t.length ≤ b)
    (fun hle ht => ht.trans hle)
    (fun {b tbl x ans tbl'} hlen hstep => by
      dsimp only [lsagHashStep] at hstep
      split at hstep
      · rw [PMF.support_pure] at hstep
        obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        omega
      · rw [PMF.mem_support_map_iff] at hstep
        rcases hstep with ⟨_, _, heq⟩
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        simp [hlen])
    hp le_rfl hmem

/-- Running `lsagSignWord` under `lsagHashStep` grows the random-oracle table by at most
`max 1 ring.length`. -/
theorem table_length_runWith_lsagSignWord_le (F : DecodablePrimeOrderGroupFamily)
    {n m : ℕ} {d : F.Desc} {hWord : List Bool} {ring : List (List Bool)} {msg : List Bool}
    {idx : ℕ} {skWord : List Bool} {table : List (List Bool × List Bool)}
    {sig : WordLSAGSig} {table' : List (List Bool × List Bool)}
    (hmem : (sig, table') ∈ (ProbOracleComp.runWith
      (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagSignWord n d m hWord ring msg idx skWord) table).support) :
    table'.length ≤ table.length + max 1 ring.length :=
  table_length_runWith_lsagHashStep_le
    (F.isQueryBounded_lsagSignWord n d m hWord ring msg idx skWord) hmem

/-- Single-step `table.length` growth under `lsagRestrictedWordROHandler`. -/
private theorem table_length_lsagRestrictedWordROHandler_step
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax : ℕ} {d : F.Desc}
    {hWord : List Bool} {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {req : Bool × List Bool}
    (hreq : req.1 = false → (decoderWordLSAGSignReq.decode req.2).ring.length ≤ ringMax)
    {st : LSAGOracleState} {ans : List Bool} {st₁ : LSAGOracleState}
    (hstep : (ans, st₁) ∈
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid req st).support) :
    st₁.table.length ≤ st.table.length + max 1 ringMax := by
  rcases req with ⟨_ | _, word⟩
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler] at hstep
    split_ifs at hstep
    · rw [PMF.support_pure] at hstep; obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact Nat.le_add_right _ _
    · split at hstep
      · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hstep
        rcases hstep with ⟨⟨sig, tbl'⟩, hrun, hpure⟩
        obtain ⟨_, hst₁⟩ := Prod.mk.inj hpure
        have hs := F.table_length_runWith_lsagSignWord_le hrun
        have hl := hreq rfl
        rw [hst₁]
        dsimp only at hs hl ⊢
        omega
      · rw [PMF.support_pure] at hstep; obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
        exact Nat.le_add_right _ _
    · rw [PMF.support_pure] at hstep; obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
      exact Nat.le_add_right _ _
  · dsimp only [lsagRestrictedWordROHandler, lsagWordROHandler, lsagHashStep] at hstep
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hstep
    rcases hstep with ⟨⟨_, tbl'⟩, hrun, hpure⟩
    obtain ⟨_, hst₁⟩ := Prod.mk.inj hpure
    rw [hst₁]
    dsimp only
    split at hrun
    · rw [PMF.support_pure] at hrun; obtain ⟨_, htb⟩ := Prod.mk.inj hrun
      rw [htb]; exact Nat.le_add_right _ _
    · rw [PMF.mem_support_map_iff] at hrun
      rcases hrun with ⟨_, _, heq⟩; obtain ⟨_, htb⟩ := Prod.mk.inj heq
      rw [← htb]; simp

/-- Running a query-bounded program with `lsagRestrictedWordROHandler` grows `table.length` by at
most `Q * max 1 ringMax`. -/
theorem table_length_runWith_lsagRestrictedWordROHandler_le {α : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax Q : ℕ} {d : F.Desc}
    {hWord : List Bool} {keyPairs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {prog : FunctionOracleComp Bool α} (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    {st : LSAGOracleState} {a : α} {st' : LSAGOracleState}
    (hmem : (a, st') ∈ (ProbOracleComp.runWith
      (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid) prog st).support) :
    st'.table.length ≤ st.table.length + Q * max 1 ringMax := by
  induction hd generalizing st with
  | pure x N =>
    rw [ProbOracleComp.runWith_pure, PMF.support_pure] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact Nat.le_add_right _ _
  | liftBind q cont N _ ih =>
    cases q with
    | inl r =>
      have hq' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change (a, st') ∈ (ProbOracleComp.runWith _
        (ProbOracleComp.sample (ProbComp.unifFin r) >>= cont) st).support at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        PMF.bind_map, PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨ans, _, hmem⟩
      simpa only [Sum.elim_inl, Nat.zero_mul, Nat.add_zero] using ih ans (hq' ans) hmem
    | inr req =>
      obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change (a, st') ∈ (ProbOracleComp.runWith _
        (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)
        st).support at hmem
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨ans, st₁⟩, hstep, hrest⟩
      have h1 := F.table_length_lsagRestrictedWordROHandler_step hreq hstep
      have h2 := ih ans (hcontQ ans) hrest
      have htot : st'.table.length ≤
          st.table.length + (N * max 1 ringMax + max 1 ringMax) := by
        dsimp only at h1 h2; omega
      simpa only [Sum.elim_inr, add_mul, one_mul, Nat.add_assoc] using htot

/-- Replace `lsagRestrictedWordROHandler` by `lsagRestrictedIdealROHandler` inside any continuation
`cont` that depends on `LSAGOracleState` only through `table.lookup`, `signedPairs`, and
`signedHonestKeys`. -/
theorem closeTo_bind_lsagRestrictedWordROHandler_ideal {α β : Type}
    (F : DecodablePrimeOrderGroupFamily) {n m ringMax L Q b : ℕ}
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin L → ZMod (F.order d))
    (forbid : List Bool → Bool) (prog : FunctionOracleComp Bool α)
    (hd : prog.IsQueryBounded Q)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (st : LSAGOracleState) (htbl : st.table.length ≤ b)
    (cont : α × LSAGOracleState → PMF β)
    (hinv : ∀ a s₁ s₂, (fun y => s₁.table.lookup y) = (fun y => s₂.table.lookup y) →
      s₁.signedPairs = s₂.signedPairs → s₁.signedHonestKeys = s₂.signedHonestKeys →
      cont (a, s₁) = cont (a, s₂)) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((Q : ℕ) : ℝ≥0) *
      ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (b + Q * stepMax + ringMax) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      ((ProbOracleComp.runWith (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid)
        prog st).bind cont)
      ((ProbOracleComp.runWith (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid)
        prog st).bind cont)
      (err : ℝ≥0∞) := by
  classical
  intro hWord keyPairs pkList stepMax err
  have hc : IsBoundedCache b (fun y => st.table.lookup y) :=
    isBoundedCache_mono htbl (isBoundedCache_of_table_length_le st.table)
  have hrun := closeTo_runWith_boundedCache
    (F.lsagRestrictedWordROHandler n d m hWord keyPairs forbid)
    (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) lsagStateToFunc
    (fun b' s => IsBoundedCache b' (fun y => s.table.lookup y))
    (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    stepMax (fun b' => ((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((ringMax * (b' + ringMax) : ℕ) : ℝ≥0) / F.order d)
    (fun _ _ h => by gcongr)
    (fun q s b' hb hq' => by
      rcases q with ⟨_ | _, word⟩
      · dsimp only [lsagRestrictedWordROHandler, lsagRestrictedIdealFuncROHandler]
        split_ifs
        · rw [PMF.pure_map]; exact (CloseTo.refl _).mono zero_le
        · exact F.closeTo_lsagWordROHandler_step (n := n) (m := m) d beta sks
            (false, word) s hb hq'
      · exact F.closeTo_lsagWordROHandler_step (n := n) (m := m) d beta sks
          (true, word) s hb hq')
    (fun q s b' a s' hb hq' hmem => by
      rcases q with ⟨_ | _, word⟩
      · dsimp only [lsagRestrictedWordROHandler] at hmem
        split_ifs at hmem
        · rw [PMF.support_pure] at hmem; obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
          exact isBoundedCache_mono (Nat.le_add_right b' _) hb
        · exact F.isBoundedCache_lsagWordROHandler hb hq' hmem
      · exact F.isBoundedCache_lsagWordROHandler (n := n) (d := d) (hWord := hWord)
          (keyPairs := keyPairs) hb hq' hmem)
    prog hd hq b st hc
  let repr : LSAGFuncState → LSAGOracleState :=
    Function.extend lsagStateToFunc id (fun _ => {})
  have hrepr : ∀ a (s : LSAGOracleState), cont (a, s) = cont (a, repr (lsagStateToFunc s)) := by
    intro a s
    have hEx : ∃ s' : LSAGOracleState, lsagStateToFunc s' = lsagStateToFunc s := ⟨s, rfl⟩
    have hsp := hEx.choose_spec
    refine hinv a s (repr (lsagStateToFunc s)) ?_ ?_ ?_
    · simp only [repr, Function.extend, dite_eq_left hEx]
      exact (congrArg LSAGFuncState.cache hsp).symm
    · simp only [repr, Function.extend, dite_eq_left hEx]
      exact (congrArg LSAGFuncState.signedPairs hsp).symm
    · simp only [repr, Function.extend, dite_eq_left hEx]
      exact (congrArg LSAGFuncState.signedHonestKeys hsp).symm
  let contF : α × LSAGFuncState → PMF β := fun p => cont (p.1, repr p.2)
  have hbind := hrun.bind_left contF
  have htoFunc : (ProbOracleComp.runWith
      (F.lsagRestrictedIdealROHandler d m hWord pkList beta forbid) prog st).map
        (Prod.map id lsagStateToFunc) =
      ProbOracleComp.runWith
        (lsagRestrictedIdealFuncROHandler F d m hWord pkList beta forbid) prog
        (lsagStateToFunc st) :=
    ProbOracleComp.runWith_map_state _ _ lsagStateToFunc
      (fun q s => F.lsagRestrictedIdealROHandler_toFunc d m hWord pkList beta forbid q s) prog st
  rw [PMF.bind_map, ← htoFunc, PMF.bind_map] at hbind
  simpa only [Function.comp_def, Prod.map, id_eq, contF, ← hrepr] using hbind

end IdealSignSimulation

/-- Replace `lsagKeysGen k n d` by `k` ideal uniform `ZMod (F.order d)` keypairs within
`k / 2 ^ n`. -/
theorem closeTo_lsagKeysGen_ideal (F : DecodablePrimeOrderGroupFamily)
    (k n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sks =>
        List.ofFn fun i : Fin k => (F.encode d (sks i • F.generator d), (sks i).val.bits))
      (ProbComp.eval (F.lsagKeysGen k n d))
      (((k : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hrep := CloseTo.iid_replicate (F.closeTo_schnorrSigKeyGen n d) k
  rw [lsagKeysGen]
  have hid : (PMF.iid (F.schnorrIdealKeyGen d) k).map List.ofFn =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sks =>
        List.ofFn fun i : Fin k => (F.encode d (sks i • F.generator d), (sks i).val.bits) := by
    rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.iid_map, PMF.map_comp]
    rfl
  rw [← hid]
  refine hrep.mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]

private noncomputable def lsagPostVerifyFunc {Out Ver : Type} (m : ℕ)
    (verifyProg : Out → FunctionOracleComp Bool Ver)
    (accept : Out → LSAGFuncState → Ver → Bool)
    (res : Out × LSAGFuncState) : Game :=
  (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStepFunc m q.2 s)
    (verifyProg res.1) res.2.cache).map fun ver => accept res.1 res.2 ver.1

private noncomputable def lsagGenericGameReal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

private noncomputable def lsagGenericGameIdeal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (n : ℕ) : Game := do
  let d ← setup n
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let hWord := F.encode d (beta • F.generator d)
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  let res ← ProbOracleComp.runWith
    (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (verifyProg res.1 (chalBits n) d hWord) res.2.table
  return accept d pkList res.1 res.2 ver.1

private theorem lsagPostVerify_toFunc {Out Ver : Type} (F : DecodablePrimeOrderGroupFamily)
    (m : ℕ) (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool))
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ out st ver, accept d pkList out st ver =
      acceptFunc d pkList out (lsagStateToFunc st) ver)
    (res : Out × LSAGOracleState) :
    ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (verifyProg res.1 m d hWord) res.2.table).bind fun ver =>
        PMF.pure (accept d pkList res.1 res.2 ver.1)) =
      lsagPostVerifyFunc m (fun o => verifyProg o m d hWord) (acceptFunc d pkList)
        (res.1, lsagStateToFunc res.2) := by
  have hfun := runWith_lsagHashStep_toFunc m (verifyProg res.1 m d hWord) res.2.table
  have hfst :
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg res.1 m d hWord) res.2.table).map
          (fun ver => accept d pkList res.1 res.2 ver.1)) =
        ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          (verifyProg res.1 m d hWord) res.2.table).map
            (Prod.map id fun tbl y => tbl.lookup y)).map
          (fun ver => acceptFunc d pkList res.1 (lsagStateToFunc res.2) ver.1) := by
    rw [PMF.map_comp]
    congr 1 with ver
    simp only [Function.comp_def, Prod.map, id_eq, haccept]
  rw [← PMF.bind_pure_comp, Function.comp_def] at hfst
  simpa only [lsagPostVerifyFunc, lsagStateToFunc, hfun] using hfst

private theorem lsagGenericReal_inner_eq (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (n : ℕ) (d : F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver) :
    ((ProbComp.eval (F.lsagTagBaseGen n d)).bind fun hWord =>
      (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind fun keyPairs =>
        let pkList := keyPairs.map Prod.fst
        (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
          (ProbOracleComp.runWith
            (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
            (verifyProg res.1 (chalBits n) d hWord) res.2.table).bind fun ver =>
            PMF.pure (accept d pkList res.1 res.2 ver.1)) =
      (((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind
        fun beta =>
        (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind fun keyPairs =>
          let hWord := F.encode d (beta • F.generator d)
          let pkList := keyPairs.map Prod.fst
          (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
            (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
            lsagPostVerifyFunc (chalBits n) (fun o => verifyProg o (chalBits n) d hWord)
              (acceptFunc d pkList) (res.1, lsagStateToFunc res.2)) := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.bind_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun β => ?_)
  simp only [ProbComp.eval_pure, PMF.pure_bind, Function.comp_def, F.smul_encode]
  refine congrArg (PMF.bind _) (funext fun keyPairs => ?_)
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  exact lsagPostVerify_toFunc F (chalBits n) _ _ _ verifyProg acceptFunc accept
    (haccept _) res

private theorem lsagGenericIdeal_inner_eq (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (n : ℕ) (d : F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      let hWord := F.encode d (beta • F.generator d)
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
        let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
        (ProbOracleComp.runWith (F.lsagIdealROHandler d (chalBits n) hWord pkList beta)
          (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
          (ProbOracleComp.runWith
            (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
            (verifyProg res.1 (chalBits n) d hWord) res.2.table).bind fun ver =>
            PMF.pure (accept d pkList res.1 res.2 ver.1)) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        let hWord := F.encode d (beta • F.generator d)
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
          let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
          (ProbOracleComp.runWith (lsagIdealFuncROHandler F d (chalBits n) hWord pkList beta)
            (program (n, ⟨d, hWord, pkList⟩)) (lsagStateToFunc {})).bind
            (lsagPostVerifyFunc (chalBits n) (fun o => verifyProg o (chalBits n) d hWord)
              (acceptFunc d pkList))) := by
  refine congrArg (PMF.bind _) (funext fun beta => ?_)
  refine congrArg (PMF.bind _) (funext fun sks => ?_)
  have hr := F.runWith_lsagIdealROHandler_toFunc d (chalBits n)
    (F.encode d (beta • F.generator d))
    (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) beta
    (program (n, ⟨d, F.encode d (beta • F.generator d),
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)) {}
  dsimp only
  rw [← hr, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  exact lsagPostVerify_toFunc F (chalBits n) _ _ _ verifyProg acceptFunc accept
    (haccept _) res

private theorem closeTo_lsagGenericGame_ideal_oracle (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (n : ℕ) (Q ringMax : ℕ) (d : F.Desc)
    (hQ : ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    let contPost (hWord : List Bool) (pkList : List (List Bool)) (res : Out × LSAGFuncState) :
        Game :=
      lsagPostVerifyFunc (chalBits n) (fun o => verifyProg o (chalBits n) d hWord)
        (acceptFunc d pkList) res
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
          let hWord := F.encode d (beta • F.generator d)
          let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
            (F.encode d (sks i • F.generator d), (sks i).val.bits)
          let pkList := keyPairs.map Prod.fst
          (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
            (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
            contPost hWord pkList (res.1, lsagStateToFunc res.2))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
          let hWord := F.encode d (beta • F.generator d)
          let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
          (ProbOracleComp.runWith (lsagIdealFuncROHandler F d (chalBits n) hWord pkList beta)
            (program (n, ⟨d, hWord, pkList⟩)) (lsagStateToFunc {})).bind fun res =>
            contPost hWord pkList res)
      ((((Q : ℕ) : ℝ≥0) * ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (Q * max 1 ringMax + ringMax) : ℕ) : ℝ≥0) / F.order d) : ℝ≥0) : ℝ≥0∞) := by
  intro contPost
  refine CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    CloseTo.bind_right (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n))
      fun sks _ => ?_
  let hWord := F.encode d (beta • F.generator d)
  let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
  have hqb := hQ hWord pkList
  have hrun := (closeTo_runWith_lsagWordROHandler_ideal F (n := n) (m := chalBits n)
    (ringMax := ringMax) d beta sks (program (n, ⟨d, hWord, pkList⟩)) hqb.1 hqb.2 {}
    isBoundedCache_empty).bind_left (contPost hWord pkList)
  have hpkMap : (List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)).map Prod.fst =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp [Function.comp_def]
  rw [PMF.bind_map] at hrun
  dsimp only at hrun ⊢
  simp only [Function.comp_def, Prod.map, id_eq, zero_add, hpkMap] at hrun ⊢
  exact hrun.mono (ENNReal.coe_le_coe.mpr (by gcongr))

private theorem closeTo_lsagGenericGame_ideal (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (haccept : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver)
    (n : ℕ) (Q ringMax : ℕ)
    (hQ : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded Q ∧
        (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax))
    (qMin : ℕ) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ F.order d) (hqPos : 0 < qMin) :
    let stepMax := max 1 ringMax
    let err : ℝ≥0 := ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n +
      ((Q : ℕ) : ℝ≥0) * ((((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((ringMax * (Q * stepMax + ringMax) : ℕ) : ℝ≥0) / qMin)
    CloseTo
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n)
      (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n)
      (err : ℝ≥0∞) := by
  intro stepMax err
  refine CloseTo.bind_right (setup n) fun d hd => ?_
  have hord : (qMin : ℝ≥0) ≤ F.order d := Nat.cast_le.mpr (hqMin d hd)
  let contPost (hWord : List Bool) (pkList : List (List Bool)) (res : Out × LSAGFuncState) :
      Game :=
    lsagPostVerifyFunc (chalBits n) (fun o => verifyProg o (chalBits n) d hWord)
      (acceptFunc d pkList) res
  have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun beta : ZMod (F.order d) =>
    (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind fun keyPairs =>
      let hWord := F.encode d (beta • F.generator d)
      let pkList := keyPairs.map Prod.fst
      (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
        (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
        contPost hWord pkList (res.1, lsagStateToFunc res.2)
  have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun beta _ =>
    (((F.closeTo_lsagKeysGen_ideal (ringSize n) n d).symm).bind_left fun keyPairs =>
      let hWord := F.encode d (beta • F.generator d)
      let pkList := keyPairs.map Prod.fst
      (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
        (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
        contPost hWord pkList (res.1, lsagStateToFunc res.2))
  simp only [PMF.bind_map, Function.comp_def] at h2
  have hpkSimp : ∀ sks : Fin (ringSize n) → ZMod (F.order d),
      (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (sks i • F.generator d), (sks i).val.bits)).map Prod.fst =
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) :=
    fun sks => by simp [Function.comp_def]
  have h3 := F.closeTo_lsagGenericGame_ideal_oracle ringSize chalBits program verifyProg acceptFunc
    n Q ringMax d (hQ d hd)
  dsimp only at h2 h3
  simp only [hpkSimp] at h2 h3
  dsimp only [lsagGenericGameReal, lsagGenericGameIdeal, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  rw [lsagGenericReal_inner_eq F n d ringSize chalBits program verifyProg acceptFunc accept
    (haccept d), lsagGenericIdeal_inner_eq F n d ringSize chalBits program verifyProg acceptFunc
    accept (haccept d)]
  refine ((h1.trans h2).trans h3).mono ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  have herr :
      (1 / (2 ^ n : ℝ≥0) + (ringSize n : ℝ≥0) / 2 ^ n) +
        (Q : ℝ≥0) * (((ringMax + 1 : ℕ) : ℝ≥0) / 2 ^ n +
          ((ringMax * (Q * max 1 ringMax + ringMax) : ℕ) : ℝ≥0) / F.order d) ≤ err := by
    have hdiv : ((ringMax * (Q * max 1 ringMax + ringMax) : ℕ) : ℝ≥0) / F.order d ≤
        ((ringMax * (Q * max 1 ringMax + ringMax) : ℕ) : ℝ≥0) / qMin :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hqPos) hord
    dsimp only [err, stepMax]
    rw [show ((1 + ringSize n : ℕ) : ℝ≥0) / 2 ^ n = 1 / 2 ^ n + (ringSize n : ℝ≥0) / 2 ^ n by
      rw [Nat.cast_add, Nat.cast_one, add_div]]
    gcongr
  exact ENNReal.coe_le_coe.mpr herr

private def lsagEufCmaAcceptFunc (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGFuncState) (verifyOk : Bool) : Bool :=
  verifyOk && fg.ring.all (fun pk => pkList.contains pk) &&
    !st.signedPairs.contains (fg.ring, fg.msg)

private theorem lsagEufCmaGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge) (n : ℕ) :
    F.lsagEufCmaGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        (fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok) n := by
  unfold lsagEufCmaGame lsagGenericGameReal
  rfl

private def lsagLinkabilityAcceptOk (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

private def lsagLinkabilityAcceptFunc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGFuncState) (ok : Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  F.lsagValidCorruptPairs d out.corruptKeys && ok &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length)

private noncomputable def lsagVerifyListProg (F : DecodablePrimeOrderGroupFamily)
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  out.sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig

private theorem lsagVerifyListProg_length {Store : Type}
    (oracle : Bool × List Bool → StateT Store PMF (List Bool))
    (out : WordLSAGLinkOut) (m : ℕ) (d : F.Desc) (hWord : List Bool) (st : Store)
    {res : List Bool × Store}
    (hmem : res ∈ (ProbOracleComp.runWith oracle
      (F.lsagVerifyListProg out m d hWord) st).support) :
    res.1.length = out.sigs.length := by
  have hgen : ∀ (l : List WordLSAGForge) (st0 : Store) (r : List Bool × Store),
      r ∈ (ProbOracleComp.runWith oracle
        (l.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) st0).support →
        r.1.length = l.length := by
    intro l
    induction l with
    | nil =>
      intro st0 r hr
      simp only [List.mapM_nil, ProbOracleComp.runWith_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      rw [hr]
      rfl
    | cons hd tl ih =>
      intro st0 r hr
      simp only [List.mapM_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨r1, _, ⟨r2, hr2, hrEq⟩⟩
      rw [hrEq]
      simp [ih r1.2 r2 hr2]
  exact hgen out.sigs st res hmem

private theorem lsagLinkabilityGame_eq_genericReal (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut) (n : ℕ) :
    F.lsagLinkabilityGame setup ringSize chalBits program n =
      F.lsagGenericGameReal setup ringSize chalBits program
        F.lsagVerifyListProg (fun d pkList out st ver =>
          F.lsagLinkabilityAcceptOk d pkList out st (ver.all id)) n := by
  unfold lsagLinkabilityGame lsagGenericGameReal
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun _ _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun res _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ver hver => ?_
  have hlen := F.lsagVerifyListProg_length _ res.1 (chalBits n) d _ res.2.table hver
  simp only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, hlen, beq_self_eq_true, Bool.and_true]

private theorem lsagLinkabilityAcceptOk_eq_func (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (pkList : List (List Bool)) (out : WordLSAGLinkOut)
    (st : LSAGOracleState) (ok : Bool) :
    F.lsagLinkabilityAcceptOk d pkList out st ok =
      F.lsagLinkabilityAcceptFunc d pkList out (lsagStateToFunc st) ok := by
  unfold lsagLinkabilityAcceptOk lsagLinkabilityAcceptFunc lsagStateToFunc
  rfl

/-! ### Native two-pass forking reduction under DiscreteLog -/

private def lsagInsertForkEntry (tbl : List WordLSAGForkEntry)
    (kv : List Bool × List Bool) : List WordLSAGForkEntry :=
  if (tbl.find? (fun e => e.point == kv.1)).isSome then tbl
  else ⟨kv.1, kv.2, 0⟩ :: tbl

private def lsagInsertForkTable (entries : List (List Bool × List Bool))
    (table : List WordLSAGForkEntry) : List WordLSAGForkEntry :=
  entries.foldl lsagInsertForkEntry table

private theorem lsagInsertForkTable_len_le (entries : List (List Bool × List Bool))
    (table : List WordLSAGForkEntry) :
    (encList encWordLSAGForkEntry (lsagInsertForkTable entries table)).length ≤
      (encList encWordLSAGForkEntry table).length +
        (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum := by
  induction entries generalizing table with
  | nil => simp [lsagInsertForkTable]
  | cons kv rest ih =>
    simp only [lsagInsertForkTable, List.foldl_cons, List.map_cons, List.sum_cons]
    refine (ih (lsagInsertForkEntry table kv)).trans ?_
    unfold lsagInsertForkEntry
    split_ifs
    · omega
    · simp only [encList_cons, length_delimit, List.length_append]
      omega

private theorem computableInPolyTime_lsagInsertForkEntry :
    ComputableInPolyTime
      (fun p : List WordLSAGForkEntry × (List Bool × List Bool) =>
        lsagInsertForkEntry p.1 p.2)
      (encProd (encList encWordLSAGForkEntry) (encProd encBits encBits))
      (encList encWordLSAGForkEntry) := by
  unfold lsagInsertForkEntry
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List WordLSAGForkEntry × (List Bool × List Bool))
        (e : WordLSAGForkEntry) => e.point == p.2.1)
    (show ComputableInPolyTime
      (fun p : List WordLSAGForkEntry × (List Bool × List Bool) => p.1)
      (encProd (encList encWordLSAGForkEntry) (encProd encBits encBits))
      (encList encWordLSAGForkEntry) by fun_prop)
    (by fun_prop)
  fun_prop

private theorem computableInPolyTime_lsagInsertForkTable :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × List WordLSAGForkEntry =>
        lsagInsertForkTable p.1 p.2)
      (encProd (encList (encProd encBits encBits)) (encList encWordLSAGForkEntry))
      (encList encWordLSAGForkEntry) := by
  unfold lsagInsertForkTable
  let E := encProd (encList (encProd encBits encBits)) (encList encWordLSAGForkEntry)
  let inv : List (List Bool × List Bool) × List WordLSAGForkEntry →
      List (List Bool × List Bool) → List WordLSAGForkEntry → Prop := fun x consumed acc =>
    acc.length ≤ x.2.length + consumed.length ∧
      ∀ e ∈ acc, e ∈ x.2 ∨ ∃ kv ∈ x.1, e = ⟨kv.1, kv.2, 0⟩
  have hbase : ∀ x, inv x [] x.2 := fun x => ⟨Nat.le_add_right _ _, fun _ he => Or.inl he⟩
  have hinv : ∀ x consumed acc kv, consumed ++ [kv] <+: x.1 → inv x consumed acc →
      inv x (consumed ++ [kv]) (lsagInsertForkEntry acc kv) := by
    intro x consumed acc kv hpre ⟨hlen, hmem⟩
    have hkv : kv ∈ x.1 := hpre.subset (by simp)
    unfold lsagInsertForkEntry
    split_ifs
    · exact ⟨hlen.trans (by simp), hmem⟩
    · refine ⟨by simp; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨kv, hkv, rfl⟩
      · exact hmem e he
  let size : List (List Bool × List Bool) × List WordLSAGForkEntry → ℕ := fun x =>
    ((E x).length + 1) * (2 * (4 * ((E x).length + 1)) + 1)
  have hsize : PolyBounded (fun x => (E x).length) size := by
    have hcomp : ComputableInPolyTime size E encUnary := by dsimp only [size]; fun_prop
    simpa only [encUnary_apply, List.length_replicate] using hcomp.polyBounded_length
  refine (ComputableInPolyTime.foldl_spec (by fun_prop) (by fun_prop)
    computableInPolyTime_lsagInsertForkEntry inv hbase hinv hsize
    fun x consumed acc hpre ⟨hlen, hmem⟩ => ?_).1
  have hL : acc.length ≤ (E x).length + 1 := by
    have h1 := length_le_length_encList encWordLSAGForkEntry x.2
    have h2 := length_le_length_encList (encProd encBits encBits) x.1
    have h3 := hpre.length_le
    enc_len [E] at hlen ⊢
  refine length_encList_le_mul encWordLSAGForkEntry hL fun e he => ?_
  rcases hmem e he with he2 | ⟨kv, hkv, rfl⟩
  · have := length_le_encList_of_mem encWordLSAGForkEntry he2
    enc_len [E]
  · have hkvL := length_le_encList_of_mem (encProd encBits encBits) hkv
    have hE : (encList (encProd encBits encBits) x.1).length ≤ (E x).length := by enc_len [E]
    have hkvd : (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length =
        2 * kv.1.length + 2 * kv.2.length + 2 := by enc_len [encWordLSAGForkEntry_apply]
    enc_len [encBits_apply] at hkvL

@[ext]
private structure LSAGEntriesIn (F : DecodablePrimeOrderGroupFamily) where
  desc : F.Desc
  tagBase : List Bool
  keyImage : List Bool
  ring : List (List Bool)
  msg : List Bool
  sWords : List (List Bool)
  cWords : List (List Bool)

private enc_structure encLSAGEntriesIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGEntriesIn F where
  desc : F.encDesc, tagBase : encBits, keyImage : encBits, ring : (encList encBits),
  msg : encBits, sWords : (encList encBits), cWords : (encList encBits)

private theorem computableInPolyTime_lsagIdealEntries (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGEntriesIn F =>
        F.lsagIdealEntries x.desc x.tagBase x.keyImage x.ring x.msg x.sWords x.cWords)
      (encLSAGEntriesIn F) (encList (encProd encBits encBits)) := by
  unfold lsagIdealEntries
  have hrange : ComputableInPolyTime (fun x : LSAGEntriesIn F => List.range x.ring.length)
      (encLSAGEntriesIn F) (encList encUnary) := by fun_prop
  refine ComputableInPolyTime.mapWithInput hrange ?_
  have hpk : ComputableInPolyTime
      (fun p : LSAGEntriesIn F × ℕ => p.1.ring.getD p.2 [])
      (encProd (encLSAGEntriesIn F) encUnary) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hs : ComputableInPolyTime
      (fun p : LSAGEntriesIn F × ℕ => p.1.sWords.getD p.2 [])
      (encProd (encLSAGEntriesIn F) encUnary) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hc : ComputableInPolyTime
      (fun p : LSAGEntriesIn F × ℕ => p.1.cWords.getD p.2 [])
      (encProd (encLSAGEntriesIn F) encUnary) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hstepIn : ComputableInPolyTime
      (fun p : LSAGEntriesIn F × ℕ =>
        (⟨p.1.desc, p.1.tagBase, p.1.keyImage, p.1.ring.getD p.2 [],
          p.1.sWords.getD p.2 [], p.1.cWords.getD p.2 []⟩ : WordLSAGStepInput F))
      (encProd (encLSAGEntriesIn F) encUnary) (encWordLSAGStepInput F) := by fun_prop
  have hcommit := F.computableInPolyTime_lsagStepCommitWord.comp hstepIn
  have hans : ComputableInPolyTime
      (fun p : LSAGEntriesIn F × ℕ =>
        p.1.cWords.getD ((p.2 + 1) % p.1.ring.length) [])
      (encProd (encLSAGEntriesIn F) encUnary) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hptIn : ComputableInPolyTime
      (fun p : LSAGEntriesIn F × ℕ =>
        let commit := F.lsagStepCommitWord p.1.desc p.1.tagBase p.1.keyImage
          (p.1.ring.getD p.2 []) (p.1.sWords.getD p.2 []) (p.1.cWords.getD p.2 [])
        (⟨p.1.ring, p.1.keyImage, p.1.msg, commit.1, commit.2⟩ : WordLSAGHashQuery))
      (encProd (encLSAGEntriesIn F) encUnary) encWordLSAGHashQuery := by fun_prop
  have hx := computableInPolyTime_lsagHashPointWord.comp hptIn
  exact hx.prod hans

private def lsagForkStep (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (request : Bool × List Bool) (state : WordLSAGForkState) :
    List Bool × WordLSAGForkState :=
  if request.1 then
    match state.table.find? (fun e => e.point == request.2) with
    | some e => (e.ans, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.hashCount]? with
      | some ans =>
        (ans, ⟨⟨request.2, ans, state.hashCount + 1⟩ :: state.table,
          state.signedPairs, state.signedHonestKeys, state.simIdx,
          state.hashCount + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    let req := decoderWordLSAGSignReq.decode request.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if ctx.pkList.contains pk then
        let bank := banks.simBanks.getD state.used ⟨[], []⟩
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          req.ring req.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
        (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries state.table,
            (req.ring, req.msg) :: state.signedPairs,
            pk :: state.signedHonestKeys,
            state.simIdx + 1, state.hashCount, state.used + 1⟩)
      else ([], { state with used := state.used + 1 })
    else ([], { state with used := state.used + 1 })

private abbrev LSAGForkStepInput (F : DecodablePrimeOrderGroupFamily) :=
  WordLSAGForkContext F × WordLSAGForkBanks × (Bool × List Bool) × WordLSAGForkState

private abbrev encLSAGForkStepInput (F : DecodablePrimeOrderGroupFamily) :
    LSAGForkStepInput F ↪ List Bool :=
  encProd (encWordLSAGForkContext F)
    (encProd encWordLSAGForkBanks (encProd (encProd encBool encBits) encWordLSAGForkState))

private def lsagForkFresh {F : DecodablePrimeOrderGroupFamily}
    (p : LSAGForkStepInput F × List Bool) : List Bool × WordLSAGForkState :=
  let payload := p.1.2.2.1.2
  let state := p.1.2.2.2
  let index := state.hashCount + 1
  (p.2, { state with
    table := ⟨payload, p.2, index⟩ :: state.table
    hashCount := index
    used := state.used + 1 })

private def lsagForkSkip {F : DecodablePrimeOrderGroupFamily}
    (p : LSAGForkStepInput F × List Bool) : List Bool × WordLSAGForkState :=
  let state := p.1.2.2.2
  (p.2, { state with used := state.used + 1 })

private def lsagForkSignDo (F : DecodablePrimeOrderGroupFamily)
    (p : LSAGForkStepInput F × WordLSAGSignBank) :
    List Bool × WordLSAGForkState :=
  let ctx := p.1.1
  let payload := p.1.2.2.1.2
  let state := p.1.2.2.2
  let bank := p.2
  let req := decoderWordLSAGSignReq.decode payload
  let pk := req.ring.getD req.signerIdx []
  let keyImage := F.smul (ctx.desc, ctx.beta, pk)
  let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
    req.ring req.msg bank.sWords bank.cWords
  let outSig : WordLSAGSig :=
    ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
  (encWordLSAGSig outSig, { state with
    table := lsagInsertForkTable entries state.table
    signedPairs := (req.ring, req.msg) :: state.signedPairs
    signedHonestKeys := pk :: state.signedHonestKeys
    simIdx := state.simIdx + 1
    used := state.used + 1 })

private def lsagForkStepProj (F : DecodablePrimeOrderGroupFamily) (x : LSAGForkStepInput F) :
    List Bool × WordLSAGForkState :=
  if x.2.2.1.1 then
    (x.2.2.2.table.find? (fun e => e.point == x.2.2.1.2)).elim
      ((x.2.1.answers[x.2.2.2.hashCount]?).elim (lsagForkSkip (x, []))
        fun ans => lsagForkFresh (x, ans))
      fun e => lsagForkSkip (x, e.ans)
  else
    let req := decoderWordLSAGSignReq.decode x.2.2.1.2
    if F.lsagSignPrecheck x.1.desc x.1.tagBase req.ring req.signerIdx &&
        x.1.pkList.contains (req.ring.getD req.signerIdx []) then
      lsagForkSignDo F (x, x.2.1.simBanks.getD x.2.2.2.used ⟨[], []⟩)
    else lsagForkSkip (x, [])

private theorem lsagForkStep_eq_proj (F : DecodablePrimeOrderGroupFamily)
    (x : LSAGForkStepInput F) :
    F.lsagForkStep x.1 x.2.1 x.2.2.1 x.2.2.2 = F.lsagForkStepProj x := by
  rcases x with ⟨ctx, banks, ⟨_ | _, word⟩, st⟩
  · dsimp only [lsagForkStep, lsagForkStepProj, lsagForkSignDo, lsagForkSkip]
    cases F.lsagSignPrecheck ctx.desc ctx.tagBase _ _ <;> simp
  · dsimp only [lsagForkStep, lsagForkStepProj, lsagForkFresh, lsagForkSkip]
    cases st.table.find? (fun e => e.point == word) with
    | some _ => rfl
    | none => cases banks.answers[st.hashCount]? <;> rfl

private theorem computableInPolyTime_lsagForkSignDo (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (lsagForkSignDo F)
      (encProd (encLSAGForkStepInput F) encWordLSAGSignBank)
      (encProd encBits encWordLSAGForkState) := by
  let E := encProd (encLSAGForkStepInput F) encWordLSAGSignBank
  have hdec : ComputableInPolyTime (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
      decoderWordLSAGSignReq.decode p.1.2.2.1.2) E encWordLSAGSignReq :=
    decoderWordLSAGSignReq.computableInPolyTime.comp (by fun_prop)
  have hpk : ComputableInPolyTime (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
      (decoderWordLSAGSignReq.decode p.1.2.2.1.2).ring.getD
        (decoderWordLSAGSignReq.decode p.1.2.2.1.2).signerIdx []) E encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hc0 : ComputableInPolyTime (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
      p.2.cWords.getD 0 []) E encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  have htake : ComputableInPolyTime (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
      p.2.sWords.take (decoderWordLSAGSignReq.decode p.1.2.2.1.2).ring.length)
      E (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
  have hki : ComputableInPolyTime (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
      F.smul (p.1.1.desc, p.1.1.beta,
        (decoderWordLSAGSignReq.decode p.1.2.2.1.2).ring.getD
          (decoderWordLSAGSignReq.decode p.1.2.2.1.2).signerIdx [])) E encBits := by fun_prop
  have hent := (F.computableInPolyTime_lsagIdealEntries).comp (show ComputableInPolyTime
      (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
        let req := decoderWordLSAGSignReq.decode p.1.2.2.1.2
        let pk := req.ring.getD req.signerIdx []
        (⟨p.1.1.desc, p.1.1.tagBase, F.smul (p.1.1.desc, p.1.1.beta, pk),
          req.ring, req.msg, p.2.sWords, p.2.cWords⟩ : LSAGEntriesIn F)) E (encLSAGEntriesIn F) by
    fun_prop)
  have htbl := computableInPolyTime_lsagInsertForkTable.comp
    (hent.prod (show ComputableInPolyTime
      (fun p : LSAGForkStepInput F × WordLSAGSignBank => p.1.2.2.2.table)
      E (encList encWordLSAGForkEntry) by fun_prop))
  have hsig : ComputableInPolyTime (fun p : LSAGForkStepInput F × WordLSAGSignBank =>
      encWordLSAGSig ⟨F.smul (p.1.1.desc, p.1.1.beta,
        (decoderWordLSAGSignReq.decode p.1.2.2.1.2).ring.getD
          (decoderWordLSAGSignReq.decode p.1.2.2.1.2).signerIdx []),
        p.2.cWords.getD 0 [],
        p.2.sWords.take (decoderWordLSAGSignReq.decode p.1.2.2.1.2).ring.length⟩)
      E encBits :=
    ComputableInPolyTime.encoding_comp (by fun_prop)
  unfold lsagForkSignDo
  dsimp only
  fun_prop

private theorem computableInPolyTime_lsagForkStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGForkStepInput F => F.lsagForkStep x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encLSAGForkStepInput F) (encProd encBits encWordLSAGForkState) := by
  have h : (fun x : LSAGForkStepInput F => F.lsagForkStep x.1 x.2.1 x.2.2.1 x.2.2.2) =
      F.lsagForkStepProj := funext (F.lsagForkStep_eq_proj)
  rw [h]
  unfold lsagForkStepProj
  have hid : ComputableInPolyTime (fun x : LSAGForkStepInput F => x)
      (encLSAGForkStepInput F) (encLSAGForkStepInput F) := by fun_prop
  have hfresh : ComputableInPolyTime (lsagForkFresh (F := F))
      (encProd (encLSAGForkStepInput F) encBits) (encProd encBits encWordLSAGForkState) := by
    unfold lsagForkFresh; dsimp only; fun_prop
  have hskip : ComputableInPolyTime (lsagForkSkip (F := F))
      (encProd (encLSAGForkStepInput F) encBits) (encProd encBits encWordLSAGForkState) := by
    unfold lsagForkSkip; dsimp only; fun_prop
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (x : LSAGForkStepInput F) (e : WordLSAGForkEntry) => e.point == x.2.2.1.2)
    (show ComputableInPolyTime (fun x : LSAGForkStepInput F => x.2.2.2.table)
      (encLSAGForkStepInput F) (encList encWordLSAGForkEntry) by fun_prop)
    (by fun_prop)
  have hans := ComputableInPolyTime.getElem? (encA := encBits)
    (show ComputableInPolyTime (fun x : LSAGForkStepInput F => x.2.1.answers)
      (encLSAGForkStepInput F) (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGForkStepInput F => x.2.2.2.hashCount)
      (encLSAGForkStepInput F) encUnary by fun_prop)
  have hmiss := ComputableInPolyTime.optionElimWithInput hans
    (hskip.comp (hid.prod (ComputableInPolyTime.const [])))
    (body := fun (x : LSAGForkStepInput F) (ans : List Bool) => lsagForkFresh (x, ans))
    hfresh
  have hhash := ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun (x : LSAGForkStepInput F) (e : WordLSAGForkEntry) => lsagForkSkip (x, e.ans))
    (hskip.comp (by fun_prop))
  have hdec : ComputableInPolyTime (fun x : LSAGForkStepInput F =>
      decoderWordLSAGSignReq.decode x.2.2.1.2)
      (encLSAGForkStepInput F) encWordLSAGSignReq :=
    decoderWordLSAGSignReq.computableInPolyTime.comp (by fun_prop)
  have hpk : ComputableInPolyTime (fun x : LSAGForkStepInput F =>
      (decoderWordLSAGSignReq.decode x.2.2.1.2).ring.getD
        (decoderWordLSAGSignReq.decode x.2.2.1.2).signerIdx [])
      (encLSAGForkStepInput F) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hcond : ComputableInPolyTime (fun x : LSAGForkStepInput F =>
      let req := decoderWordLSAGSignReq.decode x.2.2.1.2
      F.lsagSignPrecheck x.1.desc x.1.tagBase req.ring req.signerIdx &&
        x.1.pkList.contains (req.ring.getD req.signerIdx []))
      (encLSAGForkStepInput F) encBool := by fun_prop
  have hbank := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : LSAGForkStepInput F => x.2.1.simBanks)
      (encLSAGForkStepInput F) (encList encWordLSAGSignBank) by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGForkStepInput F => x.2.2.2.used)
      (encLSAGForkStepInput F) encUnary by fun_prop) ⟨[], []⟩
  have hsign := (F.computableInPolyTime_lsagForkSignDo).comp (hid.prod hbank)
  exact ComputableInPolyTime.ite' (by fun_prop) hhash
    (ComputableInPolyTime.ite' hcond hsign
      (hskip.comp (hid.prod (ComputableInPolyTime.const []))))

private def lsagForkInvariant (banks : WordLSAGForkBanks) (state : WordLSAGForkState) : Prop :=
  state.hashCount ≤ banks.answers.length ∧
    ∀ e ∈ state.table, e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧
      e.tag ≤ banks.answers.length

private abbrev LSAGPolyBoundIn (F : DecodablePrimeOrderGroupFamily) :=
  WordLSAGForkContext F × WordLSAGForkBanks × List Bool × WordLSAGSignBank

private abbrev encLSAGPolyBoundIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGPolyBoundIn F ↪ List Bool :=
  encProd (encWordLSAGForkContext F)
    (encProd encWordLSAGForkBanks (encProd encBits encWordLSAGSignBank))

private theorem computableInPolyTime_lsagIdealEntries_parts (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
        (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx [])
      (encLSAGPolyBoundIn F) encBits ∧
    ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (⟨F.smul (x.1.desc, x.1.beta,
          (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
            (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx []),
        x.2.2.2.cWords.getD 0 [],
        x.2.2.2.sWords.take (decoderWordLSAGSignReq.decode x.2.2.1).ring.length⟩ :
        WordLSAGSig)) (encLSAGPolyBoundIn F) encWordLSAGSig ∧
    ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (F.lsagIdealEntries x.1.desc x.1.tagBase
        (F.smul (x.1.desc, x.1.beta,
          (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
            (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx []))
        (decoderWordLSAGSignReq.decode x.2.2.1).ring
        (decoderWordLSAGSignReq.decode x.2.2.1).msg
        x.2.2.2.sWords x.2.2.2.cWords).map fun kv =>
          (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
      (encLSAGPolyBoundIn F) (encList encWordLSAGForkEntry) ∧
    ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      ((decoderWordLSAGSignReq.decode x.2.2.1).ring,
        (decoderWordLSAGSignReq.decode x.2.2.1).msg))
      (encLSAGPolyBoundIn F) (encProd (encList encBits) encBits) := by
  have hdec : ComputableInPolyTime
      (fun x : LSAGPolyBoundIn F => decoderWordLSAGSignReq.decode x.2.2.1)
      (encLSAGPolyBoundIn F) encWordLSAGSignReq :=
    decoderWordLSAGSignReq.computableInPolyTime.comp (by fun_prop)
  have hpk : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
        (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx [])
      (encLSAGPolyBoundIn F) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []
  have hc0 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F => x.2.2.2.cWords.getD 0 [])
      (encLSAGPolyBoundIn F) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  have htake : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      x.2.2.2.sWords.take (decoderWordLSAGSignReq.decode x.2.2.1).ring.length)
      (encLSAGPolyBoundIn F) (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
  have hki : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      F.smul (x.1.desc, x.1.beta,
        (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
          (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx []))
      (encLSAGPolyBoundIn F) encBits :=
    F.computableInPolyTime_smul_comp (by fun_prop) (by fun_prop) hpk
  have h1 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (⟨F.smul (x.1.desc, x.1.beta,
        (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
          (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx []),
        x.2.2.2.cWords.getD 0 [],
        x.2.2.2.sWords.take (decoderWordLSAGSignReq.decode x.2.2.1).ring.length⟩ :
        WordLSAGSig)) (encLSAGPolyBoundIn F) encWordLSAGSig := by fun_prop
  have hent := (F.computableInPolyTime_lsagIdealEntries).comp (show ComputableInPolyTime
    (fun x : LSAGPolyBoundIn F =>
      (⟨x.1.desc, x.1.tagBase,
        F.smul (x.1.desc, x.1.beta,
          (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
            (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx []),
        (decoderWordLSAGSignReq.decode x.2.2.1).ring,
        (decoderWordLSAGSignReq.decode x.2.2.1).msg,
        x.2.2.2.sWords, x.2.2.2.cWords⟩ : LSAGEntriesIn F))
    (encLSAGPolyBoundIn F) (encLSAGEntriesIn F) by
    fun_prop)
  have hmap : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (F.lsagIdealEntries x.1.desc x.1.tagBase
        (F.smul (x.1.desc, x.1.beta,
          (decoderWordLSAGSignReq.decode x.2.2.1).ring.getD
            (decoderWordLSAGSignReq.decode x.2.2.1).signerIdx []))
        (decoderWordLSAGSignReq.decode x.2.2.1).ring
        (decoderWordLSAGSignReq.decode x.2.2.1).msg
        x.2.2.2.sWords x.2.2.2.cWords).map fun kv =>
          (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
      (encLSAGPolyBoundIn F) (encList encWordLSAGForkEntry) :=
    ComputableInPolyTime.mapWithInput hent (by fun_prop)
  exact ⟨hpk, h1, hmap, by fun_prop⟩

private theorem lsagIdealEntries_polyBounded (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (reqWord : List Bool) (used : ℕ),
      let req := decoderWordLSAGSignReq.decode reqWord
      let pk := req.ring.getD req.signerIdx []
      let bank := banks.simBanks.getD used ⟨[], []⟩
      let keyImage := F.smul (ctx.desc, ctx.beta, pk)
      let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
        req.ring req.msg bank.sWords bank.cWords
      let outSig : WordLSAGSig :=
        ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
      (encWordLSAGSig outSig).length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D ∧
      (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum +
        (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D := by
  obtain ⟨hpk, h1, hmap, hpair⟩ := F.computableInPolyTime_lsagIdealEntries_parts
  obtain ⟨c1, d1, h1len⟩ := h1.polyBounded_length.exists_le
  obtain ⟨c2, d2, h2len⟩ := hmap.polyBounded_length.exists_le
  obtain ⟨c3, d3, h3len⟩ := hpair.polyBounded_length.exists_le
  obtain ⟨c4, d4, h4len⟩ := hpk.polyBounded_length.exists_le
  refine ⟨12 ^ (max (max d1 d2) (max d3 d4)) * (c1 + c2 + c3 + c4 + 1),
    max (max d1 d2) (max d3 d4), fun ctx banks reqWord used => ?_⟩
  let bank := banks.simBanks.getD used ⟨[], []⟩
  have hbankLen : (encWordLSAGSignBank bank).length ≤
      (encWordLSAGForkBanks banks).length + 2 := by
    dsimp only [bank]; rw [List.getD_eq_getElem?_getD]
    cases hget : banks.simBanks[used]? with
    | none => simp
    | some b =>
      have := length_le_encList_of_mem encWordLSAGSignBank (List.mem_of_getElem? hget)
      simp only [Option.getD_some]; enc_len [encWordLSAGForkBanks_apply]
  have hIn : (encLSAGPolyBoundIn F (ctx, banks, reqWord, bank)).length + 1 ≤
      12 * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
        reqWord.length + 1) := by
    enc_len [encBits_apply] at hbankLen ⊢
  let D := max (max d1 d2) (max d3 d4)
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    reqWord.length + 1
  have hpow (di : ℕ) (hdi : di ≤ D) :
      ((encLSAGPolyBoundIn F (ctx, banks, reqWord, bank)).length + 1) ^ di ≤
        12 ^ D * W ^ D :=
    calc _ ≤ ((encLSAGPolyBoundIn F (ctx, banks, reqWord, bank)).length + 1) ^ D :=
          Nat.pow_le_pow_right (by omega) hdi
      _ ≤ (12 * W) ^ D := Nat.pow_le_pow_left hIn D
      _ = 12 ^ D * W ^ D := Nat.mul_pow 12 W D
  have p1 := (h1len (ctx, banks, reqWord, bank)).trans (Nat.mul_le_mul_left c1 (hpow d1 (by omega)))
  have p2 := (h2len (ctx, banks, reqWord, bank)).trans (Nat.mul_le_mul_left c2 (hpow d2 (by omega)))
  have p3 := (h3len (ctx, banks, reqWord, bank)).trans (Nat.mul_le_mul_left c3 (hpow d3 (by omega)))
  have p4 := (h4len (ctx, banks, reqWord, bank)).trans (Nat.mul_le_mul_left c4 (hpow d4 (by omega)))
  rw [length_encList, List.map_map] at p2
  dsimp only [Function.comp_def, encBits_apply] at p2 p3 p4
  refine ⟨?_, ?_⟩
  · calc _ ≤ c1 * (12 ^ D * W ^ D) := p1
      _ ≤ (c1 + c2 + c3 + c4 + 1) * (12 ^ D * W ^ D) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 ^ D * (c1 + c2 + c3 + c4 + 1) * W ^ D := by ring
  · calc _ ≤ (c2 + c3 + c4) * (12 ^ D * W ^ D) := by linarith
      _ ≤ (c1 + c2 + c3 + c4 + 1) * (12 ^ D * W ^ D) := Nat.mul_le_mul_right _ (by omega)
      _ = 12 ^ D * (c1 + c2 + c3 + c4 + 1) * W ^ D := by ring

private theorem lsagForkStep_insert_inv (banks : WordLSAGForkBanks)
    (es : List (List Bool × List Bool)) (tb : List WordLSAGForkEntry)
    (hes : ∀ kv ∈ es, kv.2.length ≤ (encWordLSAGForkBanks banks).length)
    (htb : ∀ e ∈ tb, e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧
      e.tag ≤ banks.answers.length) :
    ∀ e ∈ lsagInsertForkTable es tb,
      e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧ e.tag ≤ banks.answers.length := by
  induction es generalizing tb with
  | nil => exact htb
  | cons kv rest ih =>
    refine ih _ (fun k hk => hes k (List.mem_cons_of_mem _ hk)) fun z hz => ?_
    unfold lsagInsertForkEntry at hz
    split_ifs at hz
    · exact htb z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hes kv (List.mem_cons_self ..), Nat.zero_le _⟩
      · exact htb z hz

private theorem lsagForkStep_sign_mem_ans (banks : WordLSAGForkBanks)
    (d : F.Desc) (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    (used : ℕ) :
    let bank := banks.simBanks.getD used ⟨[], []⟩
    ∀ kv ∈ F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords,
      kv.2.length ≤ (encWordLSAGForkBanks banks).length := by
  intro bank kv hkv
  simp only [lsagIdealEntries, List.mem_map] at hkv
  rcases hkv with ⟨t, _, rfl⟩
  rw [List.getD_eq_getElem?_getD]
  cases hgc : bank.cWords[(t + 1) % ring.length]? with
  | none =>
    dsimp only
    rw [List.getD_eq_getElem?_getD, hgc]
    simp only [Option.getD_none, List.length_nil, Nat.zero_le]
  | some cw =>
    have hcw := length_le_encList_of_mem encBits (List.mem_of_getElem? hgc)
    have hbl : (encWordLSAGSignBank bank).length ≤ (encWordLSAGForkBanks banks).length := by
      dsimp only [bank]; rw [List.getD_eq_getElem?_getD]
      cases hgb : banks.simBanks[used]? with
      | none =>
        have hnil : bank.cWords = [] := by simp [bank, hgb]
        simp [hnil] at hgc
      | some b =>
        have := length_le_encList_of_mem encWordLSAGSignBank (List.mem_of_getElem? hgb)
        simp only [Option.getD_some]; enc_len [encWordLSAGForkBanks_apply]
    dsimp only
    rw [List.getD_eq_getElem?_getD, hgc]
    simp only [Option.getD_some]
    simp only [encBits_apply] at hcw
    enc_len [encWordLSAGSignBank_apply] at hbl

private theorem lsagForkStep_sign_growth
    (state : WordLSAGForkState) (tbl' : List WordLSAGForkEntry)
    (pair : List (List Bool) × List Bool) (pk : List Bool) (B : ℕ)
    (htl : (encList encWordLSAGForkEntry tbl').length ≤
      (encList encWordLSAGForkEntry state.table).length + B)
    (hp : (encProd (encList encBits) encBits pair).length + pk.length ≤ B) :
    (encWordLSAGForkState ⟨tbl', pair :: state.signedPairs, pk :: state.signedHonestKeys,
      state.simIdx + 1, state.hashCount, state.used + 1⟩).length ≤
      (encWordLSAGForkState state).length + 10 * B + 20 := by
  simp only [encWordLSAGForkState_apply, length_encProd, encList_cons, List.length_append,
    length_delimit, encUnary_apply, List.length_replicate, encBits_apply]
  enc_len [encBits_apply] at hp

private theorem lsagForkState_used_len_le (ctxLen banksLen wordLen : ℕ)
    (state : WordLSAGForkState) :
    (encWordLSAGForkState { state with used := state.used + 1 }).length ≤
      (encWordLSAGForkState state).length + 20 * (ctxLen + banksLen + wordLen + 1) := by
  enc_len [encWordLSAGForkState_apply]

private theorem forkInvariant_lsagForkStep_sign (F : DecodablePrimeOrderGroupFamily)
    {C D : ℕ}
    (hpoly : ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (reqWord : List Bool) (used : ℕ),
      let req := decoderWordLSAGSignReq.decode reqWord
      let pk := req.ring.getD req.signerIdx []
      let bank := banks.simBanks.getD used ⟨[], []⟩
      let keyImage := F.smul (ctx.desc, ctx.beta, pk)
      let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
        req.ring req.msg bank.sWords bank.cWords
      let outSig : WordLSAGSig :=
        ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
      (encWordLSAGSig outSig).length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D ∧
      (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum +
        (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) (word : List Bool)
    (state : WordLSAGForkState) (hinv : lsagForkInvariant banks state) :
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    let res := F.lsagForkStep ctx banks (false, word) state
    lsagForkInvariant banks res.2 ∧ res.1.length ≤ C * W ^ D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        max 20 (10 * C + 20) * W ^ max 1 D := by
  rcases hinv with ⟨hc, htbl⟩
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    word.length + 1
  have hWpos : 1 ≤ W := by dsimp only [W]; omega
  have hW1 : 20 * W ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_left 1 D)
    rw [pow_one] at hD
    exact (Nat.mul_le_mul_left 20 hD).trans (Nat.mul_le_mul_right _ (by omega))
  have h10 : 10 * (C * W ^ D) + 20 ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_right 1 D)
    have hWP : 1 ≤ W ^ max 1 D := Nat.one_le_pow (max 1 D) W hWpos
    nlinarith [le_max_right 20 (10 * C + 20)]
  simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
  let req := decoderWordLSAGSignReq.decode word
  split_ifs with hpre hpk
  · let pk := req.ring.getD req.signerIdx []
    let bank := banks.simBanks.getD state.used ⟨[], []⟩
    let keyImage := F.smul (ctx.desc, ctx.beta, pk)
    let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
      req.ring req.msg bank.sWords bank.cWords
    obtain ⟨hsig, hent⟩ := hpoly ctx banks word state.used
    have hmem := F.lsagForkStep_sign_mem_ans banks ctx.desc ctx.tagBase keyImage
      req.ring req.msg state.used
    have htl := lsagInsertForkTable_len_le entries state.table
    have htb1 : (encList encWordLSAGForkEntry (lsagInsertForkTable entries state.table)).length ≤
        (encList encWordLSAGForkEntry state.table).length + C * W ^ D := by
      dsimp only [W, entries, keyImage, pk, bank, req] at htl hent ⊢; omega
    have htb2 : (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * W ^ D := by
      dsimp only [W, pk, req] at hent ⊢; omega
    have hgr := lsagForkStep_sign_growth state (lsagInsertForkTable entries state.table)
      (req.ring, req.msg) pk (C * W ^ D) htb1 htb2
    exact ⟨⟨hc, lsagForkStep_insert_inv banks entries state.table hmem htbl⟩,
      hsig, hgr.trans (Nat.add_le_add_left h10 _)⟩
  · have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
      (encWordLSAGForkBanks banks).length word.length state
    exact ⟨⟨hc, htbl⟩, by simp, hst.trans (Nat.add_le_add_left hW1 _)⟩
  · have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
      (encWordLSAGForkBanks banks).length word.length state
    exact ⟨⟨hc, htbl⟩, by simp, hst.trans (Nat.add_le_add_left hW1 _)⟩

private theorem forkInvariant_lsagForkStep_hash (F : DecodablePrimeOrderGroupFamily)
    (C D : ℕ) (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) (word : List Bool)
    (state : WordLSAGForkState) (hinv : lsagForkInvariant banks state) :
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    let res := F.lsagForkStep ctx banks (true, word) state
    lsagForkInvariant banks res.2 ∧ res.1.length ≤ max 20 (10 * C + 20) * W ^ max 1 D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        max 20 (10 * C + 20) * W ^ max 1 D := by
  rcases hinv with ⟨hc, htbl⟩
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    word.length + 1
  have hWpos : 1 ≤ W := by dsimp only [W]; omega
  have hW1 : 20 * W ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_left 1 D)
    rw [pow_one] at hD
    exact (Nat.mul_le_mul_left 20 hD).trans (Nat.mul_le_mul_right _ (by omega))
  simp only [lsagForkStep, ↓reduceIte]
  cases hfind : state.table.find? (fun e => e.point == word) with
  | some e =>
    have ⟨he1, _⟩ := htbl e (List.mem_of_find?_eq_some hfind)
    have hrep : (encWordLSAGForkBanks banks).length ≤ 20 * W := by dsimp only [W]; omega
    have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
      (encWordLSAGForkBanks banks).length word.length state
    exact ⟨⟨hc, htbl⟩, he1.trans (hrep.trans hW1), hst.trans (Nat.add_le_add_left hW1 _)⟩
  | none =>
    cases hget : banks.answers[state.hashCount]? with
    | none =>
      have hst := lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
        (encWordLSAGForkBanks banks).length word.length state
      exact ⟨⟨hc, htbl⟩, by simp, hst.trans (Nat.add_le_add_left hW1 _)⟩
    | some ans =>
      have hlt : state.hashCount < banks.answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hans := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hans
      have hbl : (encList encBits banks.answers).length ≤ (encWordLSAGForkBanks banks).length := by
        enc_len [encWordLSAGForkBanks_apply]
      have hbl2 : banks.answers.length ≤ (encWordLSAGForkBanks banks).length :=
        (length_le_length_encList encBits banks.answers).trans hbl
      have hst : (encWordLSAGForkState ⟨⟨word, ans, state.hashCount + 1⟩ :: state.table,
          state.signedPairs, state.signedHonestKeys, state.simIdx, state.hashCount + 1,
          state.used + 1⟩).length ≤ (encWordLSAGForkState state).length + 20 * W := by
        dsimp only [W]
        enc_len [encWordLSAGForkState_apply, encWordLSAGForkEntry_apply] at hans hbl hbl2 ⊢
      refine ⟨⟨hlt, fun e he => ?_⟩, ?_, hst.trans (Nat.add_le_add_left hW1 _)⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hans.trans hbl, hlt⟩
        · exact htbl e he
      · have : ans.length ≤ 20 * W := by dsimp only [W]; omega
        exact this.trans hW1

private theorem forkInvariant_lsagForkStep (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (request : Bool × List Bool) (state : WordLSAGForkState),
      lsagForkInvariant banks state →
      let res := F.lsagForkStep ctx banks request state
      lsagForkInvariant banks res.2 ∧
      res.1.length ≤ C * ((encWordLSAGForkContext F ctx).length +
        (encWordLSAGForkBanks banks).length + request.2.length + 1) ^ D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          request.2.length + 1) ^ D := by
  obtain ⟨C, D, hpoly⟩ := F.lsagIdealEntries_polyBounded
  refine ⟨max 20 (10 * C + 20), max 1 D, fun ctx banks request state hinv => ?_⟩
  rcases request with ⟨_ | _, word⟩
  · obtain ⟨h1, h2, h3⟩ := F.forkInvariant_lsagForkStep_sign hpoly ctx banks word state hinv
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    have hWC : C * W ^ D ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
      have hD : W ^ D ≤ W ^ max 1 D :=
        Nat.pow_le_pow_right (by dsimp only [W]; exact Nat.add_pos_right _ one_pos)
          (Nat.le_max_right 1 D)
      exact (Nat.mul_le_mul_left C hD).trans (Nat.mul_le_mul_right _ (by omega))
    exact ⟨h1, h2.trans hWC, h3⟩
  · exact F.forkInvariant_lsagForkStep_hash C D ctx banks word state hinv

private def lsagSavedReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkContext F × List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  let pub : WordLSAGPublicInput F := ⟨input.1.desc, input.1.tagBase, input.1.pkList⟩
  let fullIn := encProd encUnary (encWordLSAGPublicInput F) (input.1.secParam, pub)
  if fullIn.length ≤ pubC * (input.1.secParam + 1) ^ pubD then
    _root_.Turing.MultiTapePTM.runCoins machine
      (fun op word => ProbOracleComp.query (op, word))
      (input.2.take (c * (fullIn.length + 1) ^ d)) fullIn
  else pure []

private theorem isOraclePPTOn_lsagSavedReplay {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsOraclePPTOn (encProd (encWordLSAGForkContext F) encBits) encBits
      (F.lsagSavedReplay machine c d pubC pubD) := by
  unfold lsagSavedReplay
  let E := encProd (encWordLSAGForkContext F) encBits
  have hfull : ComputableInPolyTime (fun x : WordLSAGForkContext F × List Bool =>
      encProd encUnary (encWordLSAGPublicInput F)
        (x.1.secParam, ⟨x.1.desc, x.1.tagBase, x.1.pkList⟩)) E encBits :=
    ComputableInPolyTime.encoding_comp (by fun_prop)
  have hcond : ComputableInPolyTime (fun x : WordLSAGForkContext F × List Bool =>
      decide ((encProd encUnary (encWordLSAGPublicInput F)
        (x.1.secParam, ⟨x.1.desc, x.1.tagBase, x.1.pkList⟩)).length ≤
        pubC * (x.1.secParam + 1) ^ pubD)) E encBool := by fun_prop
  refine IsOraclePPTOn.ite hcond ?_ (by fun_prop)
  refine (_root_.Turing.MultiTapePTM.isOraclePPTOn_runCoins machine).preprocess
    (prepare := fun x : WordLSAGForkContext F × List Bool =>
      (x.2.take (c * ((encProd encUnary (encWordLSAGPublicInput F)
        (x.1.secParam, ⟨x.1.desc, x.1.tagBase, x.1.pkList⟩)).length + 1) ^ d),
        encProd encUnary (encWordLSAGPublicInput F)
          (x.1.secParam, ⟨x.1.desc, x.1.tagBase, x.1.pkList⟩))) ?_
  have hlen : ComputableInPolyTime (fun x : WordLSAGForkContext F × List Bool =>
      c * ((encProd encUnary (encWordLSAGPublicInput F)
        (x.1.secParam, ⟨x.1.desc, x.1.tagBase, x.1.pkList⟩)).length + 1) ^ d) E encUnary := by
    fun_prop
  exact (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) hlen).prod hfull

private noncomputable def lsagForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkPassInput F) :
    ProbComp (List Bool × WordLSAGForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req st => pure (F.lsagForkStep input.ctx input.banks req st)))
    (F.lsagSavedReplay machine c d pubC pubD (input.ctx, input.coins))).run ⟨[], [], [], 0, 0, 0⟩

private theorem isPPTOn_lsagForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsPPTOn (encWordLSAGForkPassInput F) (encProd encBits encWordLSAGForkState)
      (F.lsagForkRun machine c d pubC pubD) := by
  obtain ⟨C, D, hstep⟩ := F.forkInvariant_lsagForkStep
  have hhandler : IsPPTOn
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      (encProd encBits encWordLSAGForkState)
      (fun (caller, req, st) => pure (F.lsagForkStep caller.ctx caller.banks req st)) :=
    ((F.computableInPolyTime_lsagForkStep).comp
      (show ComputableInPolyTime
        (fun x : WordLSAGForkPassInput F × (Bool × List Bool) × WordLSAGForkState =>
          (x.1.ctx, x.1.banks, x.2.1, x.2.2)) _ (encLSAGForkStepInput F) by fun_prop)).isPPTOn
  refine (F.isOraclePPTOn_lsagSavedReplay machine c d pubC pubD).run_interpret_preprocess
    (input := encWordLSAGForkPassInput F) (operationEncoding := encBool)
    (stateEncoding := encWordLSAGForkState)
    (handler := fun caller req st => pure (F.lsagForkStep caller.ctx caller.banks req st))
    (prepare := fun caller => (caller.ctx, caller.coins))
    (initial := fun _ => (⟨[], [], [], 0, 0, 0⟩ : WordLSAGForkState))
    (resources := fun caller word =>
      C * ((encWordLSAGForkPassInput F caller).length + word.length + 1) ^ D)
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller st => lsagForkInvariant caller.banks st) (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (by fun_prop) ?_
  intro caller req st hst res hres
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
  subst hres
  obtain ⟨hinv, hrep, hgro⟩ := hstep caller.ctx caller.banks req st hst
  have hle : (encWordLSAGForkContext F caller.ctx).length +
      (encWordLSAGForkBanks caller.banks).length + req.2.length + 1 ≤
      (encWordLSAGForkPassInput F caller).length + req.2.length + 1 := by
    enc_len [encWordLSAGForkPassInput_apply]
  have hpow : ((encWordLSAGForkContext F caller.ctx).length +
      (encWordLSAGForkBanks caller.banks).length + req.2.length + 1) ^ D ≤
      ((encWordLSAGForkPassInput F caller).length + req.2.length + 1) ^ D :=
    Nat.pow_le_pow_left hle D
  exact ⟨hinv, hrep.trans (Nat.mul_le_mul_left C hpow),
    hgro.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C hpow) _)⟩

@[ext]
private structure LSAGVerifyAcc where
  curC : List Bool
  tbl : List WordLSAGForkEntry
  count : ℕ
  deriving DecidableEq

private enc_structure encLSAGVerifyAcc : LSAGVerifyAcc where
  curC : encBits, tbl : (encList encWordLSAGForkEntry), count : encUnary

private def lsagStepPt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool) (t : ℕ) : List Bool :=
  let commit := F.lsagStepCommitWord d hWord fg.sig.keyImage
    (fg.ring.getD t []) (fg.sig.resp.getD t []) curC
  lsagHashPointWord fg.ring fg.sig.keyImage fg.msg commit.1 commit.2

private abbrev LSAGStepPtIn (F : DecodablePrimeOrderGroupFamily) :=
  (F.Desc × List Bool × WordLSAGForge) × List Bool × ℕ

private abbrev encLSAGStepPtIn (F : DecodablePrimeOrderGroupFamily) : LSAGStepPtIn F ↪ List Bool :=
  encProd (encProd F.encDesc (encProd encBits encWordLSAGForge)) (encProd encBits encUnary)

private theorem computableInPolyTime_lsagStepPt (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : LSAGStepPtIn F =>
      F.lsagStepPt x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) (encLSAGStepPtIn F) encBits := by
  have hmkStep : ComputableInPolyTime (fun x : LSAGStepPtIn F =>
      (⟨x.1.1, x.1.2.1, x.1.2.2.sig.keyImage,
        x.1.2.2.ring.getD x.2.2 [], x.1.2.2.sig.resp.getD x.2.2 [], x.2.1⟩ :
        WordLSAGStepInput F)) (encLSAGStepPtIn F) (encWordLSAGStepInput F) := by fun_prop
  have hcommit := F.computableInPolyTime_lsagStepCommitWord.comp hmkStep
  have hmkHash : ComputableInPolyTime (fun x : LSAGStepPtIn F =>
      let commit := F.lsagStepCommitWord x.1.1 x.1.2.1 x.1.2.2.sig.keyImage
        (x.1.2.2.ring.getD x.2.2 []) (x.1.2.2.sig.resp.getD x.2.2 []) x.2.1
      (⟨x.1.2.2.ring, x.1.2.2.sig.keyImage, x.1.2.2.msg, commit.1, commit.2⟩ :
        WordLSAGHashQuery)) (encLSAGStepPtIn F) encWordLSAGHashQuery := by fun_prop
  exact computableInPolyTime_lsagHashPointWord.comp hmkHash

private theorem ringSum_le_encList_forge (l : List WordLSAGForge) :
    (l.map fun fg => fg.ring.length).sum ≤ (encList encWordLSAGForge l).length := by
  induction l with
  | nil => simp
  | cons fg rest ih =>
    have hring := length_le_length_encList encBits fg.ring
    have hfg : fg.ring.length ≤ (encWordLSAGForge fg).length := by
      enc_len [encWordLSAGForge_apply]
    simp only [encList_cons, List.length_append, length_delimit, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

private theorem lsagStepPt_polyBounded (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool)
      (m t : ℕ), t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D := by
  obtain ⟨c, D, hlen⟩ := (F.computableInPolyTime_lsagStepPt).polyBounded_length.exists_le
  refine ⟨8 ^ D * (c + 1), D, fun d hWord fg curC m t ht hcur => ?_⟩
  have hring := length_le_length_encList encBits fg.ring
  have ht2 : t ≤ (encWordLSAGForge fg).length := by enc_len [encWordLSAGForge_apply]
  have hc0 : fg.sig.c0.length ≤ (encWordLSAGForge fg).length := by
    enc_len [encWordLSAGForge_apply, encWordLSAGSig_apply]
  have hcur2 : curC.length ≤ m + (encWordLSAGForge fg).length := by omega
  have hIn : (encLSAGStepPtIn F ((d, hWord, fg), curC, t)).length + 1 ≤
      8 * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
        (d, m, hWord, fg)).length + 1) := by
    dsimp only [encLSAGStepPtIn]
    enc_len [encBits_apply]
  have hp := (hlen ((d, hWord, fg), curC, t)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hIn D))
  rw [Nat.mul_pow] at hp
  simpa only [encBits_apply] using hp.trans (by
    calc c * (8 ^ D * _) ≤ (c + 1) * (8 ^ D * _) := Nat.mul_le_mul_right _ (by omega)
      _ = 8 ^ D * (c + 1) * _ := by ring)

private def lsagVerifyStepDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (answers : List (List Bool)) (acc : LSAGVerifyAcc) (t : ℕ) : LSAGVerifyAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  (acc.tbl.find? (fun e => e.point == x)).elim
    ((answers[acc.count]?).elim
      { acc with curC := ([] : List Bool).take m }
      fun ans => ⟨ans.take m, ⟨x, ans, acc.count + 1⟩ :: acc.tbl, acc.count + 1⟩)
    fun e => { acc with curC := e.ans.take m }

private abbrev LSAGVerStepPar (F : DecodablePrimeOrderGroupFamily) :=
  F.Desc × ℕ × List Bool × WordLSAGForge × List (List Bool)

private abbrev encLSAGVerStepPar (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerStepPar F ↪ List Bool :=
  encProd F.encDesc (encProd encUnary (encProd encBits
    (encProd encWordLSAGForge (encList encBits))))

private abbrev LSAGVerStepIn (F : DecodablePrimeOrderGroupFamily) :=
  LSAGVerStepPar F × LSAGVerifyAcc × ℕ

private abbrev encLSAGVerStepIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerStepIn F ↪ List Bool :=
  encProd (encLSAGVerStepPar F) (encProd encLSAGVerifyAcc encUnary)

private theorem computableInPolyTime_lsagForkFind {X : Type} {encX : X ↪ List Bool}
    {tbl : X → List WordLSAGForkEntry} {pt : X → List Bool}
    (htbl : ComputableInPolyTime tbl encX (encList encWordLSAGForkEntry))
    (hpt : ComputableInPolyTime pt encX encBits) :
    ComputableInPolyTime (fun x : X => (tbl x).find? (fun e => e.point == pt x)) encX
      (encOption encWordLSAGForkEntry) := by
  have hfst : ComputableInPolyTime (fun p : X × WordLSAGForkEntry => p.1)
      (encProd encX encWordLSAGForkEntry) encX := by fun_prop
  have htest : ComputableInPolyTime (fun p : X × WordLSAGForkEntry => p.2.point == pt p.1)
      (encProd encX encWordLSAGForkEntry) encBool :=
    (by fun_prop : ComputableInPolyTime (fun p : X × WordLSAGForkEntry => p.2.point)
      (encProd encX encWordLSAGForkEntry) encBits).beq (hpt.comp hfst)
  exact ComputableInPolyTime.findWithInput htbl htest

private theorem computableInPolyTime_lsagVerifyStepDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGVerStepIn F =>
        F.lsagVerifyStepDet x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
      (encLSAGVerStepIn F) encLSAGVerifyAcc := by
  have hmkPt : ComputableInPolyTime
      (fun x : LSAGVerStepIn F => ((x.1.1, x.1.2.2.1, x.1.2.2.2.1), x.2.1.curC, x.2.2))
      (encLSAGVerStepIn F) (encLSAGStepPtIn F) := by fun_prop
  have hpt : ComputableInPolyTime
      (fun x : LSAGVerStepIn F =>
        F.lsagStepPt x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.2.1.curC x.2.2)
      (encLSAGVerStepIn F) encBits :=
    (F.computableInPolyTime_lsagStepPt).comp hmkPt
  have hfind := computableInPolyTime_lsagForkFind
    (show ComputableInPolyTime (fun x : LSAGVerStepIn F => x.2.1.tbl)
      (encLSAGVerStepIn F) (encList encWordLSAGForkEntry) by fun_prop) hpt
  have hans := ComputableInPolyTime.getElem? (encA := encBits)
    (show ComputableInPolyTime (fun x : LSAGVerStepIn F => x.1.2.2.2.2)
      (encLSAGVerStepIn F) (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGVerStepIn F => x.2.1.count)
      (encLSAGVerStepIn F) encUnary by fun_prop)
  have hfstB : ComputableInPolyTime
      (fun p : LSAGVerStepIn F × List Bool => p.1)
      (encProd (encLSAGVerStepIn F) encBits) (encLSAGVerStepIn F) := by fun_prop
  have hptB := hpt.comp hfstB
  have hmissBody : ComputableInPolyTime
      (fun p : LSAGVerStepIn F × List Bool =>
        (⟨p.2.take p.1.1.2.1,
          ⟨F.lsagStepPt p.1.1.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.2.1.curC p.1.2.2,
            p.2, p.1.2.1.count + 1⟩ :: p.1.2.1.tbl, p.1.2.1.count + 1⟩ : LSAGVerifyAcc))
      (encProd (encLSAGVerStepIn F) encBits) encLSAGVerifyAcc := by fun_prop
  have hmiss := ComputableInPolyTime.optionElimWithInput hans
    (show ComputableInPolyTime (fun x : LSAGVerStepIn F =>
      ({ x.2.1 with curC := ([] : List Bool).take x.1.2.1 } : LSAGVerifyAcc))
      (encLSAGVerStepIn F) encLSAGVerifyAcc by fun_prop)
    (body := fun (x : LSAGVerStepIn F) (ans : List Bool) =>
      (⟨ans.take x.1.2.1, ⟨F.lsagStepPt x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.2.1.curC x.2.2,
        ans, x.2.1.count + 1⟩ :: x.2.1.tbl, x.2.1.count + 1⟩ : LSAGVerifyAcc))
    hmissBody
  exact ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun (x : LSAGVerStepIn F) (e : WordLSAGForkEntry) =>
      ({ x.2.1 with curC := e.ans.take x.1.2.1 } : LSAGVerifyAcc))
    (by fun_prop)

private def lsagVerifyTableInv (answers : List (List Bool)) (stTbl : List WordLSAGForkEntry)
    (stCount B addedCap : ℕ) (tbl : List WordLSAGForkEntry) (count : ℕ) : Prop :=
  count ≤ stCount + addedCap ∧ tbl.length ≤ stTbl.length + addedCap ∧
    ∀ e ∈ tbl, e ∈ stTbl ∨ (e.ans ∈ answers ∧ e.tag ≤ stCount + addedCap ∧ e.point.length ≤ B)

private theorem lsagVerifyTableInv_mono {answers : List (List Bool)}
    {stTbl : List WordLSAGForkEntry} {stCount B a₁ a₂ : ℕ} {tbl : List WordLSAGForkEntry}
    {count : ℕ} (ha : a₁ ≤ a₂)
    (hinv : lsagVerifyTableInv answers stTbl stCount B a₁ tbl count) :
    lsagVerifyTableInv answers stTbl stCount B a₂ tbl count :=
  ⟨hinv.1.trans (Nat.add_le_add_left ha _), hinv.2.1.trans (Nat.add_le_add_left ha _),
    fun e he => (hinv.2.2 e he).imp id fun ⟨ha1, ht, hp⟩ =>
      ⟨ha1, ht.trans (Nat.add_le_add_left ha _), hp⟩⟩

private theorem lsagVerifyTableInv_len {answers : List (List Bool)}
    {stTbl : List WordLSAGForkEntry} {stCount B cap : ℕ} {tbl : List WordLSAGForkEntry}
    {count : ℕ} (hinv : lsagVerifyTableInv answers stTbl stCount B cap tbl count) :
    (encList encWordLSAGForkEntry tbl).length ≤ (stTbl.length + cap) *
      (2 * ((encList encWordLSAGForkEntry stTbl).length +
        2 * (B + (encList encBits answers).length + (stCount + cap) + 4)) + 1) := by
  refine length_encList_le_mul encWordLSAGForkEntry hinv.2.1 fun e he => ?_
  rcases hinv.2.2 e he with hmem | ⟨hans, htag, hpt⟩
  · exact (length_le_encList_of_mem encWordLSAGForkEntry hmem).trans (by omega)
  · have hansLen : e.ans.length ≤ (encList encBits answers).length := by
      simpa only [encBits_apply] using length_le_encList_of_mem encBits hans
    have heLen : (encWordLSAGForkEntry e).length ≤
        2 * (B + (encList encBits answers).length + (stCount + cap) + 4) := by
      enc_len [encWordLSAGForkEntry_apply, encBits_apply]
    omega

private theorem lsagVerifyStepDet_preserves_inv (F : DecodablePrimeOrderGroupFamily)
    {d : F.Desc} {m : ℕ} {hWord : List Bool} {fg : WordLSAGForge}
    {answers : List (List Bool)} {stTbl : List WordLSAGForkEntry} {stCount B cap t : ℕ}
    {acc : LSAGVerifyAcc}
    (hpt : (F.lsagStepPt d hWord fg acc.curC t).length ≤ B)
    (_hcur : acc.curC.length ≤ m + fg.sig.c0.length)
    (hinv : lsagVerifyTableInv answers stTbl stCount B cap acc.tbl acc.count) :
    let next := F.lsagVerifyStepDet d m hWord fg answers acc t
    next.curC.length ≤ m + fg.sig.c0.length ∧
      lsagVerifyTableInv answers stTbl stCount B (cap + 1) next.tbl next.count := by
  dsimp only [lsagVerifyStepDet]
  have hinv1 := lsagVerifyTableInv_mono (Nat.le_succ cap) hinv
  cases hfind : acc.tbl.find? (fun e => e.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some e =>
    exact ⟨by simp only [Option.elim_some, List.length_take]; omega,
      by simpa only [Option.elim_some] using hinv1⟩
  | none =>
    cases hans : answers[acc.count]? with
    | none =>
      exact ⟨by simp only [Option.elim_none, List.length_take]; omega,
        by simpa only [Option.elim_none] using hinv1⟩
    | some ans =>
      simp only [Option.elim_none, Option.elim_some]
      refine ⟨by simp only [List.length_take]; omega,
        by have := hinv.1; omega, by have := hinv.2.1; simp only [List.length_cons]; omega,
        fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨List.mem_of_getElem? hans, by have := hinv.1; dsimp only; omega, hpt⟩
      · exact hinv1.2.2 e he

private def lsagVerifyOneAcc (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : Bool × List WordLSAGForkEntry × ℕ) (fg : WordLSAGForge) : LSAGVerifyAcc :=
  (List.range fg.ring.length).foldl
    (F.lsagVerifyStepDet d m hWord fg answers) ⟨fg.sig.c0, st.2.1, st.2.2⟩

private def lsagVerifyOneDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : Bool × List WordLSAGForkEntry × ℕ) (fg : WordLSAGForge) :
    Bool × List WordLSAGForkEntry × ℕ :=
  if F.lsagVerifyFormat d m hWord fg.ring fg.sig then
    let acc := F.lsagVerifyOneAcc d m hWord answers st fg
    (st.1 && (acc.curC == fg.sig.c0), acc.tbl, acc.count)
  else
    (false, st.2.1, st.2.2)

private abbrev LSAGVerOnePar (F : DecodablePrimeOrderGroupFamily) :=
  F.Desc × ℕ × List Bool × List (List Bool)

private abbrev encLSAGVerOnePar (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerOnePar F ↪ List Bool :=
  encProd F.encDesc (encProd encUnary (encProd encBits (encList encBits)))

private abbrev LSAGVerOneIn (F : DecodablePrimeOrderGroupFamily) :=
  LSAGVerOnePar F × (Bool × List WordLSAGForkEntry × ℕ) × WordLSAGForge

private abbrev encLSAGVerOneIn (F : DecodablePrimeOrderGroupFamily) : LSAGVerOneIn F ↪ List Bool :=
  encProd (encLSAGVerOnePar F)
    (encProd (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary)) encWordLSAGForge)

private theorem lsagVerifyOneDet_foldl_inv (F : DecodablePrimeOrderGroupFamily)
    {C D : ℕ}
    (hstep : ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool)
      (m t : ℕ), t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (stTbl : List WordLSAGForkEntry) (stCount B : ℕ) (fg : WordLSAGForge)
    (hB : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (d, m, hWord, fg)).length + 1) ^ D ≤ B) :
    ∀ pref, pref <+: List.range fg.ring.length →
      let acc := pref.foldl (F.lsagVerifyStepDet d m hWord fg answers) ⟨fg.sig.c0, stTbl, stCount⟩
      acc.curC.length ≤ m + fg.sig.c0.length ∧
        lsagVerifyTableInv answers stTbl stCount B pref.length acc.tbl acc.count := by
  intro pref hpre
  induction pref using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil]
    exact ⟨by omega, le_rfl, le_rfl, fun _ h => Or.inl h⟩
  | append_singleton p t ih =>
    have hpt : t < fg.ring.length := List.mem_range.mp (hpre.subset (by simp))
    obtain ⟨hcur, hinv⟩ := ih (List.IsPrefix.trans ⟨[t], rfl⟩ hpre)
    have hstepPt := (hstep d hWord fg _ m t hpt hcur).trans hB
    simpa only [List.foldl_concat, List.length_append, List.length_singleton] using
      F.lsagVerifyStepDet_preserves_inv hstepPt hcur hinv

private theorem lsagVerifyTableInv_step_sz_le {B k : ℕ}
    {answers : List (List Bool)} {tbl0 : List WordLSAGForkEntry} {cnt0 : ℕ}
    {tbl : List WordLSAGForkEntry} {cnt L : ℕ}
    (hinv : lsagVerifyTableInv answers tbl0 cnt0 B k tbl cnt)
    (hk : k ≤ L) (htblLen : tbl0.length ≤ L)
    (htblEnc : (encList encWordLSAGForkEntry tbl0).length ≤ L)
    (hanswers : (encList encBits answers).length ≤ L) (hcnt0 : cnt0 ≤ L) :
    2 * (encList encWordLSAGForkEntry tbl).length + cnt ≤
      2 * (2 * L * (2 * (L + 2 * (B + 5 * L + 4)) + 1)) + L + k := by
  have h1 : tbl0.length + k ≤ 2 * L := by omega
  have h2 : (encList encWordLSAGForkEntry tbl0).length +
      2 * (B + (encList encBits answers).length + (cnt0 + k) + 4) ≤ L + 2 * (B + 5 * L + 4) := by
    omega
  have hmul := (lsagVerifyTableInv_len hinv).trans
    (Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1))
  have hc := hinv.1
  omega

private theorem polyBounded_lsagVerifySz {α : Type} (L : α → ℕ) (hL : PolyBounded L L)
    (C D curMul extra : ℕ) :
    PolyBounded L fun x =>
      2 * (2 * L x * (2 * (L x + 2 * (C * (2 * L x + 3) ^ D + 5 * L x + 4)) + 1)) +
        curMul * L x + extra := by
  have hB : PolyBounded L (fun x => C * (2 * L x + 3) ^ D) :=
    (PolyBounded.const C).mul (((PolyBounded.const 2).mul hL |>.add (.const 3)).pow D)
  exact ((((PolyBounded.const 2).mul (((PolyBounded.const 2).mul hL).mul (((PolyBounded.const 2).mul
    (hL.add ((PolyBounded.const 2).mul
      (hB.add (((PolyBounded.const 5).mul hL).add (.const 4)))))).add (.const 1)))).add
    ((PolyBounded.const curMul).mul hL)).add (.const extra))

private theorem computableInPolyTime_lsagVerifyOneAcc (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGVerOneIn F =>
        F.lsagVerifyOneAcc x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
      (encLSAGVerOneIn F) encLSAGVerifyAcc := by
  have hpar : ComputableInPolyTime
      (fun x : LSAGVerOneIn F => (x.1.1, x.1.2.1, x.1.2.2.1, x.2.2, x.1.2.2.2))
      (encLSAGVerOneIn F) (encLSAGVerStepPar F) := by fun_prop
  have hlist : ComputableInPolyTime (fun x : LSAGVerOneIn F => List.range x.2.2.ring.length)
      (encLSAGVerOneIn F) (encList encUnary) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun x : LSAGVerOneIn F => (⟨x.2.2.sig.c0, x.2.1.2.1, x.2.1.2.2⟩ : LSAGVerifyAcc))
      (encLSAGVerOneIn F) encLSAGVerifyAcc := by fun_prop
  have hstepArg : ComputableInPolyTime
      (fun p : (LSAGVerStepPar F × LSAGVerifyAcc) × ℕ => (p.1.1, p.1.2, p.2))
      (encProd (encProd (encLSAGVerStepPar F) encLSAGVerifyAcc) encUnary)
      (encLSAGVerStepIn F) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun p : (LSAGVerStepPar F × LSAGVerifyAcc) × ℕ =>
        F.lsagVerifyStepDet p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2
          p.1.2 p.2)
      (encProd (encProd (encLSAGVerStepPar F) encLSAGVerifyAcc) encUnary) encLSAGVerifyAcc :=
    (F.computableInPolyTime_lsagVerifyStepDet.comp' hstepArg).of_enc_eq fun p =>
      congrArg encLSAGVerifyAcc (by dsimp only)
  obtain ⟨C, D, hpt⟩ := F.lsagStepPt_polyBounded
  let L := fun x : LSAGVerOneIn F => (encLSAGVerOneIn F x).length
  let B := fun x : LSAGVerOneIn F => C * (2 * L x + 3) ^ D
  have hsz := polyBounded_lsagVerifySz L PolyBounded.self C D 6 4
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGVerStepPar F) (encL := encList encUnary)
    (encB := encLSAGVerifyAcc) (encA := encUnary)
    (par := fun x : LSAGVerOneIn F => (x.1.1, x.1.2.1, x.1.2.2.1, x.2.2, x.1.2.2.2))
    (list := fun x : LSAGVerOneIn F => List.range x.2.2.ring.length)
    (init := fun x : LSAGVerOneIn F => (⟨x.2.2.sig.c0, x.2.1.2.1, x.2.1.2.2⟩ : LSAGVerifyAcc))
    (step := fun p acc t => F.lsagVerifyStepDet p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 acc t)
    hpar hlist hinit hstep
    (fun x pref acc => acc.curC.length ≤ x.1.2.1 + x.2.2.sig.c0.length ∧
      lsagVerifyTableInv x.1.2.2.2 x.2.1.2.1 x.2.1.2.2 (B x) pref.length acc.tbl acc.count)
    (fun x => ⟨Nat.le_add_left _ _, le_rfl, le_rfl, fun _ he => Or.inl he⟩)
    (fun x pref acc t hpre ⟨hcur, hinv⟩ => by
      have ht : t < x.2.2.ring.length := List.mem_range.mp (hpre.subset (by simp))
      have hB : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (x.1.1, x.1.2.1, x.1.2.2.1, x.2.2)).length + 1) ^ D ≤ B x :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by dsimp only [L, encLSAGVerOneIn]; enc_len) D)
      have hs := F.lsagVerifyStepDet_preserves_inv ((hpt _ _ _ _ _ t ht hcur).trans hB) hcur hinv
      simpa only [List.length_append, List.length_singleton] using hs)
    hsz (fun x pref acc hpre ⟨hcur, hinv⟩ => by
      have hp : pref.length ≤ x.2.2.ring.length := by
        simpa only [List.length_range] using hpre.length_le
      have hrl := length_le_length_encList encBits x.2.2.ring
      have hstTbl := length_le_length_encList encWordLSAGForkEntry x.2.1.2.1
      have hLen : x.2.2.ring.length ≤ L x ∧ x.2.2.sig.c0.length ≤ L x ∧
          (encList encWordLSAGForkEntry x.2.1.2.1).length ≤ L x ∧
          (encList encBits x.1.2.2.2).length ≤ L x ∧ x.2.1.2.2 ≤ L x ∧ x.1.2.1 ≤ L x := by
        dsimp only [L, encLSAGVerOneIn]; enc_len [encWordLSAGForge_apply, encWordLSAGSig_apply]
      have hszTbl := lsagVerifyTableInv_step_sz_le hinv (hp.trans hLen.1) (hstTbl.trans hLen.2.2.1)
        hLen.2.2.1 hLen.2.2.2.1 hLen.2.2.2.2.1
      simp only [encLSAGVerifyAcc_apply, length_encProd, encBits_apply, encUnary_apply,
        List.length_replicate]
      dsimp only [B] at hszTbl
      omega)).1
  unfold lsagVerifyOneAcc
  exact hfold

private theorem computableInPolyTime_lsagVerifyOneDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGVerOneIn F =>
        F.lsagVerifyOneDet x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
      (encLSAGVerOneIn F) (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary)) := by
  have hacc := F.computableInPolyTime_lsagVerifyOneAcc
  have hfmtIn : ComputableInPolyTime (fun x : LSAGVerOneIn F =>
      (⟨x.1.1, x.1.2.1, x.1.2.2.1, x.2.2.ring, x.2.2.msg, x.2.2.sig⟩ : WordLSAGVerifyInput F))
      (encLSAGVerOneIn F) (encWordLSAGVerifyInput F) := by fun_prop
  have hfmt := F.computableInPolyTime_lsagVerifyFormat.comp hfmtIn
  have htbl : ComputableInPolyTime (fun x : LSAGVerOneIn F =>
      (F.lsagVerifyOneAcc x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2).tbl)
      (encLSAGVerOneIn F) (encList encWordLSAGForkEntry) := by fun_prop
  have hcnt : ComputableInPolyTime (fun x : LSAGVerOneIn F =>
      (F.lsagVerifyOneAcc x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2).count)
      (encLSAGVerOneIn F) encUnary := by fun_prop
  have hcur : ComputableInPolyTime (fun x : LSAGVerOneIn F =>
      (F.lsagVerifyOneAcc x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2).curC)
      (encLSAGVerOneIn F) encBits := by fun_prop
  have hok : ComputableInPolyTime (fun x : LSAGVerOneIn F =>
      x.2.1.1 && ((F.lsagVerifyOneAcc x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2).curC ==
        x.2.2.sig.c0)) (encLSAGVerOneIn F) encBool :=
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)).comp
      ((by fun_prop : ComputableInPolyTime (fun x : LSAGVerOneIn F => x.2.1.1)
        (encLSAGVerOneIn F) encBool).prod
        (hcur.beq (by fun_prop : ComputableInPolyTime (fun x : LSAGVerOneIn F => x.2.2.sig.c0)
          (encLSAGVerOneIn F) encBits)))
  unfold lsagVerifyOneDet
  exact ComputableInPolyTime.ite hfmt (hok.prod (htbl.prod hcnt)) (by fun_prop)

private def lsagVerifyListDet (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    Bool × List WordLSAGForkEntry × ℕ :=
  sigs.foldl (F.lsagVerifyOneDet d m hWord answers) (true, tbl, count)

private abbrev LSAGVerListIn (F : DecodablePrimeOrderGroupFamily) :=
  LSAGVerOnePar F × List WordLSAGForkEntry × ℕ × List WordLSAGForge

private abbrev encLSAGVerListIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGVerListIn F ↪ List Bool :=
  encProd (encLSAGVerOnePar F)
    (encProd (encList encWordLSAGForkEntry) (encProd encUnary (encList encWordLSAGForge)))

private theorem lsagVerifyListDet_step_inv (F : DecodablePrimeOrderGroupFamily) {C D : ℕ}
    (hpt : ∀ (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge) (curC : List Bool) (m t : ℕ),
      t < fg.ring.length → curC.length ≤ m + fg.sig.c0.length →
      (F.lsagStepPt d hWord fg curC t).length ≤
        C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
          (d, m, hWord, fg)).length + 1) ^ D)
    (x : LSAGVerListIn F) (pref : List WordLSAGForge) (st : Bool × List WordLSAGForkEntry × ℕ)
    (fg : WordLSAGForge) (hpre : pref ++ [fg] <+: x.2.2.2)
    (hinv : lsagVerifyTableInv x.1.2.2.2 x.2.1 x.2.2.1
      (C * (2 * (encLSAGVerListIn F x).length + 3) ^ D)
      (pref.map fun fg => fg.ring.length).sum st.2.1 st.2.2) :
    let st' := F.lsagVerifyOneDet x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 st fg
    lsagVerifyTableInv x.1.2.2.2 x.2.1 x.2.2.1
      (C * (2 * (encLSAGVerListIn F x).length + 3) ^ D)
      ((pref ++ [fg]).map fun fg => fg.ring.length).sum st'.2.1 st'.2.2 := by
  let L := (encLSAGVerListIn F x).length
  let B := C * (2 * L + 3) ^ D
  have hfg_le : (encWordLSAGForge fg).length ≤ (encList encWordLSAGForge x.2.2.2).length :=
    length_le_encList_of_mem encWordLSAGForge (hpre.subset (by simp))
  have hIn1 : (encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (x.1.1, x.1.2.1, x.1.2.2.1, fg)).length ≤ 2 * L := by
    dsimp only [L, encLSAGVerListIn]; enc_len
  have hB_fg : C * ((encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge))
      (x.1.1, x.1.2.1, x.1.2.2.1, fg)).length + 1) ^ D ≤ B :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
  dsimp only [lsagVerifyOneDet]; split_ifs
  · have hsub := (F.lsagVerifyOneDet_foldl_inv hpt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
      st.2.1 st.2.2 B fg hB_fg _ List.prefix_rfl).2
    simp only [lsagVerifyOneAcc, List.length_range, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton] at hsub ⊢
    refine ⟨hsub.1.trans (by have := hinv.1; omega),
      hsub.2.1.trans (by have := hinv.2.1; omega), fun e he => ?_⟩
    rcases hsub.2.2 e he with hst | ⟨ha, ht, hp⟩
    · exact (hinv.2.2 e hst).imp id fun ⟨ha0, ht0, hp0⟩ => ⟨ha0, by omega, hp0⟩
    · exact Or.inr ⟨ha, ht.trans (by have := hinv.1; omega), hp⟩
  · exact lsagVerifyTableInv_mono (by simp) hinv

private theorem computableInPolyTime_lsagVerifyListDet (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGVerListIn F =>
        F.lsagVerifyListDet x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2)
      (encLSAGVerListIn F) (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary)) := by
  obtain ⟨C, D, hpt⟩ := F.lsagStepPt_polyBounded
  let L := fun x : LSAGVerListIn F => (encLSAGVerListIn F x).length
  let B := fun x : LSAGVerListIn F => C * (2 * L x + 3) ^ D
  have hsz := polyBounded_lsagVerifySz L PolyBounded.self C D 2 6
  have hstep1 : ComputableInPolyTime
      (fun p : (LSAGVerOnePar F × Bool × List WordLSAGForkEntry × ℕ) × WordLSAGForge =>
        F.lsagVerifyOneDet p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2)
      (encProd (encProd (encLSAGVerOnePar F)
        (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary))) encWordLSAGForge)
      (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary)) :=
    F.computableInPolyTime_lsagVerifyOneDet.comp
      (show ComputableInPolyTime
        (fun p : (LSAGVerOnePar F × Bool × List WordLSAGForkEntry × ℕ) × WordLSAGForge =>
          (p.1.1, p.1.2, p.2))
        (encProd (encProd (encLSAGVerOnePar F)
          (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary))) encWordLSAGForge)
        (encLSAGVerOneIn F) by fun_prop)
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGVerOnePar F) (encL := encList encWordLSAGForge)
    (encB := encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary))
    (encA := encWordLSAGForge)
    (par := fun x : LSAGVerListIn F => x.1) (list := fun x : LSAGVerListIn F => x.2.2.2)
    (init := fun x : LSAGVerListIn F => (true, x.2.1, x.2.2.1))
    (step := fun p st fg => F.lsagVerifyOneDet p.1 p.2.1 p.2.2.1 p.2.2.2 st fg)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep1
    (fun x pref st => lsagVerifyTableInv x.1.2.2.2 x.2.1 x.2.2.1 (B x)
      (pref.map fun fg => fg.ring.length).sum st.2.1 st.2.2)
    (fun x => ⟨le_rfl, le_rfl, fun _ he => Or.inl he⟩)
    (fun x pref st fg hpre hinv => F.lsagVerifyListDet_step_inv hpt x pref st fg hpre hinv)
    hsz (fun x pref st hpre hinv => by
      have hsum := (List.Sublist.sum_le_sum (hpre.sublist.map _) (fun _ _ => Nat.zero_le _)).trans
        (ringSum_le_encList_forge x.2.2.2)
      have hstTbl := length_le_length_encList encWordLSAGForkEntry x.2.1
      have hIn : (encList encWordLSAGForge x.2.2.2).length ≤ L x ∧
          (encList encWordLSAGForkEntry x.2.1).length ≤ L x ∧
          (encList encBits x.1.2.2.2).length ≤ L x ∧ x.2.2.1 ≤ L x := by
        dsimp only [L, encLSAGVerListIn]; enc_len
      have hszTbl := lsagVerifyTableInv_step_sz_le hinv (hsum.trans hIn.1) (hstTbl.trans hIn.2.1)
        hIn.2.1 hIn.2.2.1 hIn.2.2.2
      simp only [length_encProd, encBool_apply, encUnary_apply, List.length_replicate,
        List.length_singleton]
      dsimp only [B] at hszTbl
      omega)).1

@[ext]
private structure LSAGWalkAcc where
  curC : List Bool
  tagsRev : List ℕ
  csRev : List (List Bool)
  deriving DecidableEq

private enc_structure encLSAGWalkAcc : LSAGWalkAcc where
  curC : encBits, tagsRev : (encList encUnary), csRev : (encList encBits)

private def lsagWalkStep (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGWalkAcc) (t : ℕ) : LSAGWalkAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  (tbl.find? (fun e => e.point == x)).elim
    ⟨([] : List Bool).take m, 0 :: acc.tagsRev, acc.curC :: acc.csRev⟩
    fun e => ⟨e.ans.take m, e.tag :: acc.tagsRev, acc.curC :: acc.csRev⟩

private abbrev LSAGWalkIn (F : DecodablePrimeOrderGroupFamily) :=
  List WordLSAGForkEntry × F.Desc × ℕ × List Bool × WordLSAGForge

private abbrev encLSAGWalkIn (F : DecodablePrimeOrderGroupFamily) : LSAGWalkIn F ↪ List Bool :=
  encProd (encList encWordLSAGForkEntry)
    (encProd F.encDesc (encProd encUnary (encProd encBits encWordLSAGForge)))

private abbrev LSAGWalkStepIn (F : DecodablePrimeOrderGroupFamily) :=
  LSAGWalkIn F × LSAGWalkAcc × ℕ

private abbrev encLSAGWalkStepIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGWalkStepIn F ↪ List Bool :=
  encProd (encLSAGWalkIn F) (encProd encLSAGWalkAcc encUnary)

private theorem computableInPolyTime_lsagWalkStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGWalkStepIn F =>
        F.lsagWalkStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2)
      (encLSAGWalkStepIn F) encLSAGWalkAcc := by
  have hmkPt : ComputableInPolyTime
      (fun x : LSAGWalkStepIn F => ((x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2), x.2.1.curC, x.2.2))
      (encLSAGWalkStepIn F) (encLSAGStepPtIn F) := by fun_prop
  have hpt : ComputableInPolyTime
      (fun x : LSAGWalkStepIn F =>
        F.lsagStepPt x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1.curC x.2.2)
      (encLSAGWalkStepIn F) encBits :=
    (F.computableInPolyTime_lsagStepPt).comp hmkPt
  have hfind := computableInPolyTime_lsagForkFind
    (show ComputableInPolyTime (fun x : LSAGWalkStepIn F => x.1.1)
      (encLSAGWalkStepIn F) (encList encWordLSAGForkEntry) by fun_prop) hpt
  exact ComputableInPolyTime.optionElimWithInput hfind (by fun_prop)
    (body := fun (x : LSAGWalkStepIn F) (e : WordLSAGForkEntry) =>
      (⟨e.ans.take x.1.2.2.1, e.tag :: x.2.1.tagsRev, x.2.1.curC :: x.2.1.csRev⟩ : LSAGWalkAcc))
    (by fun_prop)

private def lsagWalkFold (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    LSAGWalkAcc :=
  (List.range fg.ring.length).foldl
    (F.lsagWalkStep tbl d m hWord fg) ⟨fg.sig.c0, [], []⟩

private def lsagWalkTags (F : DecodablePrimeOrderGroupFamily)
    (tbl : List WordLSAGForkEntry) (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    List ℕ × List (List Bool) :=
  let acc := F.lsagWalkFold tbl d m hWord fg
  (acc.tagsRev.reverse, acc.csRev.reverse)

private theorem lsagWalkStep_fold_inv (F : DecodablePrimeOrderGroupFamily)
    (x : LSAGWalkIn F) (pref : List ℕ) (acc : LSAGWalkAcc) (t : ℕ)
    (h : acc.curC.length ≤ x.2.2.1 + x.2.2.2.2.sig.c0.length ∧
      acc.tagsRev.length ≤ pref.length ∧ acc.csRev.length ≤ pref.length ∧
      (∀ tg ∈ acc.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.1).length) ∧
      (∀ c ∈ acc.csRev, c.length ≤ x.2.2.1 + x.2.2.2.2.sig.c0.length)) :
    let acc' := F.lsagWalkStep x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 acc t
    acc'.curC.length ≤ x.2.2.1 + x.2.2.2.2.sig.c0.length ∧
      acc'.tagsRev.length ≤ (pref ++ [t]).length ∧ acc'.csRev.length ≤ (pref ++ [t]).length ∧
      (∀ tg ∈ acc'.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.1).length) ∧
      (∀ c ∈ acc'.csRev, c.length ≤ x.2.2.1 + x.2.2.2.2.sig.c0.length) := by
  rcases h with ⟨hcur, htl, hcl, htg, hcs⟩
  dsimp only [lsagWalkStep]
  let pt := F.lsagStepPt x.2.1 x.2.2.2.1 x.2.2.2.2 acc.curC t
  have htag : (x.1.find? (fun e => e.point == pt)).elim 0 (·.tag) ≤
      (encList encWordLSAGForkEntry x.1).length := by
    cases hf : x.1.find? (fun e => e.point == pt) with
    | none => simp
    | some e =>
      have := length_le_encList_of_mem encWordLSAGForkEntry (List.mem_of_find?_eq_some hf)
      simp only [Option.elim_some]
      enc_len [encWordLSAGForkEntry_apply] at this
  dsimp only [pt] at htag
  cases hf : x.1.find? (fun e => e.point == F.lsagStepPt x.2.1 x.2.2.2.1 x.2.2.2.2 acc.curC t)
    <;> simp only [Option.elim_none, Option.elim_some]
  · exact ⟨by simp only [List.length_take]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      fun tg ht => (List.mem_cons.mp ht).elim (by rintro rfl; exact Nat.zero_le _) (htg tg),
      fun c hc => (List.mem_cons.mp hc).elim (by rintro rfl; exact hcur) (hcs c)⟩
  · exact ⟨by simp only [List.length_take]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      by simp only [List.length_cons, List.length_append]; omega,
      fun tg ht => (List.mem_cons.mp ht).elim
        (by rintro rfl; simpa only [hf, Option.elim_some] using htag) (htg tg),
      fun c hc => (List.mem_cons.mp hc).elim (by rintro rfl; exact hcur) (hcs c)⟩

private theorem computableInPolyTime_lsagWalkFold (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGWalkIn F => F.lsagWalkFold x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encLSAGWalkIn F) encLSAGWalkAcc := by
  have hstepArg : ComputableInPolyTime
      (fun p : (LSAGWalkIn F × LSAGWalkAcc) × ℕ => (p.1.1, p.1.2, p.2))
      (encProd (encProd (encLSAGWalkIn F) encLSAGWalkAcc) encUnary) (encLSAGWalkStepIn F) := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun p : (LSAGWalkIn F × LSAGWalkAcc) × ℕ =>
        F.lsagWalkStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2 p.1.2 p.2)
      (encProd (encProd (encLSAGWalkIn F) encLSAGWalkAcc) encUnary) encLSAGWalkAcc :=
    (F.computableInPolyTime_lsagWalkStep.comp' hstepArg).of_enc_eq fun p =>
      congrArg encLSAGWalkAcc (by dsimp only)
  let L := fun x : LSAGWalkIn F => (encLSAGWalkIn F x).length
  have hL : PolyBounded L L := PolyBounded.self
  have hsz : PolyBounded L fun x =>
      4 * (2 * L x) + 1 + 2 * (L x * (2 * L x + 1)) + 1 + L x * (2 * (2 * L x) + 1) + 4 :=
    (((((PolyBounded.const 4).mul ((PolyBounded.const 2).mul hL)).add (.const 1)).add
      (((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul hL).add (.const 1)))).add
        (.const 1))).add
      ((hL.mul (((PolyBounded.const 2).mul ((PolyBounded.const 2).mul hL)).add (.const 1))).add
        (.const 4)))
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encP := encLSAGWalkIn F) (encL := encList encUnary)
    (encB := encLSAGWalkAcc) (encA := encUnary)
    (par := fun x : LSAGWalkIn F => x)
    (list := fun x : LSAGWalkIn F => List.range x.2.2.2.2.ring.length)
    (init := fun x : LSAGWalkIn F => (⟨x.2.2.2.2.sig.c0, [], []⟩ : LSAGWalkAcc))
    (step := fun p acc t => F.lsagWalkStep p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 acc t)
    ComputableInPolyTime.id' (by fun_prop) (by fun_prop) hstep
    (fun x pref acc => acc.curC.length ≤ x.2.2.1 + x.2.2.2.2.sig.c0.length ∧
      acc.tagsRev.length ≤ pref.length ∧ acc.csRev.length ≤ pref.length ∧
      (∀ tg ∈ acc.tagsRev, tg ≤ (encList encWordLSAGForkEntry x.1).length) ∧
      (∀ c ∈ acc.csRev, c.length ≤ x.2.2.1 + x.2.2.2.2.sig.c0.length))
    (fun x => ⟨Nat.le_add_left _ _, le_rfl, le_rfl,
      fun _ h => by simp at h, fun _ h => by simp at h⟩)
    (fun x pref acc t _ h => F.lsagWalkStep_fold_inv x pref acc t h)
    hsz (fun x pref acc hpre ⟨hcur, htl, hcl, htg, hcs⟩ => by
      have hp : pref.length ≤ x.2.2.2.2.ring.length := by
        simpa only [List.length_range] using hpre.length_le
      have hring := length_le_length_encList encBits x.2.2.2.2.ring
      have hLen : x.2.2.2.2.ring.length ≤ L x ∧ x.2.2.2.2.sig.c0.length ≤ L x ∧
          x.2.2.1 ≤ L x ∧ (encList encWordLSAGForkEntry x.1).length ≤ L x := by
        dsimp only [L, encLSAGWalkIn]; enc_len [encWordLSAGForge_apply, encWordLSAGSig_apply]
      have htags := length_encList_unary_le (htl.trans (hp.trans hLen.1))
        fun tg h => (htg tg h).trans hLen.2.2.2
      have hcsL := length_encList_le_mul encBits (b := 2 * L x)
        (hcl.trans (hp.trans hLen.1))
        fun c hc => by simp only [encBits_apply]; exact (hcs c hc).trans (by omega)
      simp only [encLSAGWalkAcc_apply, length_encProd, encBits_apply]; omega)).1
  unfold lsagWalkFold
  exact hfold

private theorem computableInPolyTime_lsagWalkTags (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGWalkIn F => F.lsagWalkTags x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encLSAGWalkIn F) (encProd (encList encUnary) (encList encBits)) := by
  have hfold := F.computableInPolyTime_lsagWalkFold
  have h1 : ComputableInPolyTime
      (fun x : LSAGWalkIn F =>
        (F.lsagWalkFold x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).tagsRev.reverse)
      (encLSAGWalkIn F) (encList encUnary) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun x : LSAGWalkIn F => (F.lsagWalkFold x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).csRev.reverse)
      (encLSAGWalkIn F) (encList encBits) := by fun_prop
  exact h1.prod h2

private def lsagArgmaxTag (tags : List ℕ) : ℕ :=
  ((List.range tags.length).foldl
    (fun (best : ℕ × ℕ) (t : ℕ) =>
      let v := tags.getD t 0
      if best.2 < v then (t, v) else best)
    (0, 0)).1

private theorem computableInPolyTime_lsagArgmaxTag :
    ComputableInPolyTime lsagArgmaxTag (encList encUnary) encUnary := by
  let L := fun tags : List ℕ => (encList encUnary tags).length
  let sz := fun tags : List ℕ => 2 * L tags + 1 + L tags
  have hL : PolyBounded L L := PolyBounded.self
  have hsz : PolyBounded L sz := (((PolyBounded.const 2).mul hL).add (.const 1)).add hL
  have hinit : ComputableInPolyTime (fun _ : List ℕ => (0, 0))
      (encList encUnary) (encProd encUnary encUnary) :=
    ComputableInPolyTime.const (0, 0)
  have hget : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ) × ℕ => p.1.1.getD p.2 0)
      (encProd (encProd (encList encUnary) (encProd encUnary encUnary)) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encP := encList encUnary) (encL := encList encUnary)
    (encB := encProd encUnary encUnary) (encA := encUnary)
    (par := fun tags : List ℕ => tags) (list := fun tags : List ℕ => List.range tags.length)
    (init := fun _ : List ℕ => (0, 0))
    (step := fun tags (best : ℕ × ℕ) t =>
      let v := tags.getD t 0
      if best.2 < v then (t, v) else best)
    (by fun_prop) (by fun_prop) hinit (by fun_prop)
    (fun tags _ best => best.1 ≤ L tags ∧ best.2 ≤ L tags)
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun tags pref best t hpre ⟨hb1, hb2⟩ => by
      have ht : t < tags.length := List.mem_range.mp (hpre.subset (by simp))
      have htl : tags.length ≤ L tags := length_le_length_encList encUnary tags
      have hv : tags.getD t 0 ≤ L tags := by
        cases hg : tags[t]? with
        | none => simp only [List.getD, hg, Option.getD_none]; exact Nat.zero_le _
        | some v =>
          simp only [List.getD, hg, Option.getD_some]
          simpa only [encUnary_apply, List.length_replicate] using
            length_le_encList_of_mem encUnary (List.mem_of_getElem? hg)
      by_cases hc : best.2 < tags.getD t 0
      · simp only [hc, ↓reduceIte]; exact ⟨by omega, hv⟩
      · simp only [hc, ↓reduceIte]; exact ⟨hb1, hb2⟩)
    hsz (fun tags _ best _ ⟨hb1, hb2⟩ => by
      dsimp only [sz, L] at hb1 hb2 ⊢; enc_len)).1
  exact hfold.fst'

private def lsagTotalVerifyLen (sigs : List WordLSAGForge) : ℕ :=
  sigs.foldl (fun acc fg => acc + fg.ring.length) 0

private theorem lsagTotalVerifyLen_eq_sum (sigs : List WordLSAGForge) :
    lsagTotalVerifyLen sigs = (sigs.map fun fg => fg.ring.length).sum := by
  have hgen : ∀ init, sigs.foldl (fun acc fg => acc + fg.ring.length) init =
      init + (sigs.map fun fg => fg.ring.length).sum := by
    induction sigs with
    | nil => intro init; simp
    | cons fg rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  exact (hgen 0).trans (Nat.zero_add _)

private theorem computableInPolyTime_lsagTotalVerifyLen :
    ComputableInPolyTime lsagTotalVerifyLen (encList encWordLSAGForge) encUnary := by
  let sz := fun sigs : List WordLSAGForge => (encList encWordLSAGForge sigs).length
  have hsz : PolyBounded sz sz := PolyBounded.self
  have hinit : ComputableInPolyTime (fun _ : List WordLSAGForge => 0)
      (encList encWordLSAGForge) encUnary := ComputableInPolyTime.const 0
  exact (ComputableInPolyTime.foldlWith_spec
    (encP := encUnit) (encL := encList encWordLSAGForge) (encB := encUnary)
    (encA := encWordLSAGForge)
    (par := fun _ : List WordLSAGForge => ()) (list := fun sigs : List WordLSAGForge => sigs)
    (init := fun _ : List WordLSAGForge => 0) (step := fun _ acc fg => acc + fg.ring.length)
    (ComputableInPolyTime.const ()) (by fun_prop) hinit (by fun_prop)
    (fun sigs pref acc => acc ≤ (pref.map fun fg => fg.ring.length).sum)
    (fun _ => Nat.zero_le _)
    (fun _ pref acc fg _ hacc => by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]; omega)
    hsz (fun sigs pref acc hpre hacc => by
      simpa only [encUnary_apply, List.length_replicate] using
        hacc.trans ((List.Sublist.sum_le_sum (hpre.sublist.map _)
          (fun _ _ => Nat.zero_le _)).trans (ringSum_le_encList_forge sigs)))).1

private def lsagSelectTarget (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (ctx : WordLSAGForkContext F) (rawOut : List Bool) (st : WordLSAGForkState) :
    Bool × List WordLSAGForge × WordLSAGForge :=
  if isLink then
    let out := decoderWordLSAGLinkOut.decode rawOut
    let corruptPks := out.corruptKeys.map Prod.fst
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    let tOpt := out.sigs.find? fun fg => !knownKI.contains fg.sig.keyImage
    let preOk := (rawOut == encWordLSAGLinkOut out) &&
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys &&
      out.sigs.all (fun fg => fg.ring.all fun pk =>
        ctx.pkList.contains pk || corruptPks.contains pk) &&
      tOpt.elim false (fun _ => true)
    (preOk, out.sigs, tOpt.elim ⟨[], [], ⟨[], [], []⟩⟩ id)
  else
    let fg := decoderWordLSAGForge.decode rawOut
    let preOk := (rawOut == encWordLSAGForge fg) &&
      fg.ring.all (fun pk => ctx.pkList.contains pk) &&
      !st.signedPairs.contains (fg.ring, fg.msg)
    (preOk, [fg], fg)

private abbrev LSAGSelIn (F : DecodablePrimeOrderGroupFamily) :=
  WordLSAGForkContext F × List Bool × WordLSAGForkState

private abbrev encLSAGSelIn (F : DecodablePrimeOrderGroupFamily) : LSAGSelIn F ↪ List Bool :=
  encProd (encWordLSAGForkContext F) (encProd encBits encWordLSAGForkState)

private abbrev LSAGCorruptPairIn (F : DecodablePrimeOrderGroupFamily) :=
  F.Desc × (List Bool × List Bool)

private abbrev encLSAGCorruptPairIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGCorruptPairIn F ↪ List Bool :=
  encProd F.encDesc (encProd encBits encBits)

private theorem computableInPolyTime_lsagValidCorruptPairs (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × List (List Bool × List Bool) => F.lsagValidCorruptPairs p.1 p.2)
      (encProd F.encDesc (encList (encProd encBits encBits))) encBool := by
  have h1 : ComputableInPolyTime (fun p : LSAGCorruptPairIn F => F.lsagIsScalarWord p.1 p.2.2)
      (encLSAGCorruptPairIn F) encBool :=
    F.computableInPolyTime_lsagIsScalarWord.comp
      (show ComputableInPolyTime (fun p : LSAGCorruptPairIn F => (p.1, p.2.2))
        (encLSAGCorruptPairIn F) (encProd F.encDesc encBits) by fun_prop)
  have h2 : ComputableInPolyTime (fun p : LSAGCorruptPairIn F => ofBits p.2.2)
      (encLSAGCorruptPairIn F) encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hgen : ComputableInPolyTime (fun p : LSAGCorruptPairIn F => F.encode p.1 (F.generator p.1))
      (encLSAGCorruptPairIn F) encBits := by fun_prop
  have hsmul : ComputableInPolyTime
      (fun p : LSAGCorruptPairIn F => F.smul (p.1, ofBits p.2.2, F.encode p.1 (F.generator p.1)))
      (encLSAGCorruptPairIn F) encBits :=
    F.computableInPolyTime_smul_comp (by fun_prop) h2 hgen
  have htest : ComputableInPolyTime
      (fun p : LSAGCorruptPairIn F => F.lsagIsScalarWord p.1 p.2.2 &&
        (p.2.1 == F.smul (p.1, ofBits p.2.2, F.encode p.1 (F.generator p.1))))
      (encLSAGCorruptPairIn F) encBool :=
    (ComputableInPolyTime.of_finite (fun b : Bool × Bool => b.1 && b.2)).comp
      (h1.prod ((by fun_prop : ComputableInPolyTime (fun p : LSAGCorruptPairIn F => p.2.1)
        (encLSAGCorruptPairIn F) encBits).beq hsmul))
  unfold lsagValidCorruptPairs
  exact ComputableInPolyTime.allWith htest (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_lsagUsedKeyImages (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : LSAGSelIn F =>
      ((decoderWordLSAGLinkOut.decode x.2.1).corruptKeys.map fun p =>
        F.smul (x.1.desc, ofBits p.2, x.1.tagBase)) ++
      (x.2.2.signedHonestKeys.map fun pk => F.smul (x.1.desc, x.1.beta, pk)))
      (encLSAGSelIn F) (encList encBits) := by
  let KIn := (F.Desc × List Bool) × (List Bool × List Bool)
  let encK : KIn ↪ List Bool := encProd (encProd F.encDesc encBits) (encProd encBits encBits)
  have hnat : ComputableInPolyTime (fun q : KIn => ofBits q.2.2) encK encNat :=
    ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hsmul1 : ComputableInPolyTime (fun q : KIn => F.smul (q.1.1, ofBits q.2.2, q.1.2))
      encK encBits :=
    F.computableInPolyTime_smul.comp
      ((by fun_prop : ComputableInPolyTime (fun q : KIn => q.1.1) encK F.encDesc).prod
        (hnat.prod (by fun_prop)))
  have hki1 := ComputableInPolyTime.mapWith hsmul1
    (show ComputableInPolyTime (fun x : LSAGSelIn F => (x.1.desc, x.1.tagBase))
      (encLSAGSelIn F) (encProd F.encDesc encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGSelIn F =>
        (decoderWordLSAGLinkOut.decode x.2.1).corruptKeys)
      (encLSAGSelIn F) (encList (encProd encBits encBits)) by fun_prop)
  have hki2 := ComputableInPolyTime.mapWith
    (f := fun q : (F.Desc × ℕ) × List Bool => F.smul (q.1.1, q.1.2, q.2))
    (by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGSelIn F => (x.1.desc, x.1.beta))
      (encLSAGSelIn F) (encProd F.encDesc encNat) by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGSelIn F => x.2.2.signedHonestKeys)
      (encLSAGSelIn F) (encList encBits) by fun_prop)
  fun_prop

private theorem computableInPolyTime_lsagSelectTarget_link (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : LSAGSelIn F => F.lsagSelectTarget true x.1 x.2.1 x.2.2)
      (encLSAGSelIn F) (encProd encBool (encProd (encList encWordLSAGForge) encWordLSAGForge)) := by
  unfold lsagSelectTarget
  simp only [↓reduceIte]
  have hdec := decoderWordLSAGLinkOut.computableInPolyTime.comp
    (show ComputableInPolyTime (fun x : LSAGSelIn F => x.2.1) (encLSAGSelIn F) encBits by fun_prop)
  have hre := ComputableInPolyTime.encoding_comp hdec
  have hval := F.computableInPolyTime_lsagValidCorruptPairs.comp
    (show ComputableInPolyTime (fun x : LSAGSelIn F =>
      (x.1.desc, (decoderWordLSAGLinkOut.decode x.2.1).corruptKeys))
      (encLSAGSelIn F) (encProd F.encDesc (encList (encProd encBits encBits))) by fun_prop)
  have hki := F.computableInPolyTime_lsagUsedKeyImages
  have hfindTest : ComputableInPolyTime
      (fun p : LSAGSelIn F × WordLSAGForge =>
        !((((decoderWordLSAGLinkOut.decode p.1.2.1).corruptKeys.map fun q =>
            F.smul (p.1.1.desc, ofBits q.2, p.1.1.tagBase)) ++
          (p.1.2.2.signedHonestKeys.map fun pk => F.smul (p.1.1.desc, p.1.1.beta, pk))).contains
            p.2.sig.keyImage))
      (encProd (encLSAGSelIn F) encWordLSAGForge) encBool := by
    have hki' := hki.comp (by fun_prop : ComputableInPolyTime
      (fun p : LSAGSelIn F × WordLSAGForge => p.1) (encProd (encLSAGSelIn F) encWordLSAGForge)
      (encLSAGSelIn F))
    fun_prop
  have htOpt := ComputableInPolyTime.findWithInput
    (test := fun (x : LSAGSelIn F) (fg : WordLSAGForge) =>
      !((((decoderWordLSAGLinkOut.decode x.2.1).corruptKeys.map fun p =>
          F.smul (x.1.desc, ofBits p.2, x.1.tagBase)) ++
        (x.2.2.signedHonestKeys.map fun pk => F.smul (x.1.desc, x.1.beta, pk))).contains
          fg.sig.keyImage))
    (by fun_prop : ComputableInPolyTime
      (fun x : LSAGSelIn F => (decoderWordLSAGLinkOut.decode x.2.1).sigs)
      (encLSAGSelIn F) (encList encWordLSAGForge)) hfindTest
  have hisSome := ComputableInPolyTime.optionElimWithInput (encC := encBool) htOpt
    (ComputableInPolyTime.const false) (body := fun _ _ => true) (ComputableInPolyTime.const true)
  have hgetD := ComputableInPolyTime.optionElimWithInput (encC := encWordLSAGForge) htOpt
    (ComputableInPolyTime.const (⟨[], [], ⟨[], [], []⟩⟩ : WordLSAGForge))
    (body := fun _ fg => fg) (ComputableInPolyTime.snd (encLSAGSelIn F) encWordLSAGForge)
  have hmemPk : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool =>
        p.1.1.contains p.2 || p.1.2.contains p.2)
      (encProd (encProd (encList encBits) (encList encBits)) encBits) encBool := by fun_prop
  have hallRing := ComputableInPolyTime.allWith hmemPk
    (by fun_prop : ComputableInPolyTime
      (fun q : (List (List Bool) × List (List Bool)) × WordLSAGForge => q.1)
      (encProd (encProd (encList encBits) (encList encBits)) encWordLSAGForge)
      (encProd (encList encBits) (encList encBits)))
    (by fun_prop : ComputableInPolyTime
      (fun q : (List (List Bool) × List (List Bool)) × WordLSAGForge => q.2.ring)
      (encProd (encProd (encList encBits) (encList encBits)) encWordLSAGForge) (encList encBits))
  have hall := ComputableInPolyTime.allWith hallRing
    (by fun_prop : ComputableInPolyTime (fun x : LSAGSelIn F =>
        (x.1.pkList, (decoderWordLSAGLinkOut.decode x.2.1).corruptKeys.map Prod.fst))
      (encLSAGSelIn F) (encProd (encList encBits) (encList encBits)))
    (by fun_prop : ComputableInPolyTime
      (fun x : LSAGSelIn F => (decoderWordLSAGLinkOut.decode x.2.1).sigs)
      (encLSAGSelIn F) (encList encWordLSAGForge))
  fun_prop

private theorem computableInPolyTime_lsagSelectTarget (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime
      (fun x : LSAGSelIn F => F.lsagSelectTarget isLink x.1 x.2.1 x.2.2)
      (encLSAGSelIn F) (encProd encBool (encProd (encList encWordLSAGForge) encWordLSAGForge)) := by
  cases isLink
  · unfold lsagSelectTarget
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdec := decoderWordLSAGForge.computableInPolyTime.comp (by fun_prop : ComputableInPolyTime
      (fun x : LSAGSelIn F => x.2.1) (encLSAGSelIn F) encBits)
    have hre := ComputableInPolyTime.encoding_comp hdec
    have hmem : ComputableInPolyTime (fun q : List (List Bool) × List Bool => q.1.contains q.2)
        (encProd (encList encBits) encBits) encBool :=
      ComputableInPolyTime.contains (by fun_prop) (by fun_prop)
    have hall := ComputableInPolyTime.allWith hmem
      (by fun_prop : ComputableInPolyTime (fun x : LSAGSelIn F => x.1.pkList)
        (encLSAGSelIn F) (encList encBits))
      (by fun_prop : ComputableInPolyTime
        (fun x : LSAGSelIn F => (decoderWordLSAGForge.decode x.2.1).ring)
        (encLSAGSelIn F) (encList encBits))
    fun_prop
  · exact F.computableInPolyTime_lsagSelectTarget_link

private abbrev LSAGFinIn (F : DecodablePrimeOrderGroupFamily) :=
  WordLSAGForkPassInput F × (List Bool × WordLSAGForkState)

private abbrev encLSAGFinIn (F : DecodablePrimeOrderGroupFamily) : LSAGFinIn F ↪ List Bool :=
  encProd (encWordLSAGForkPassInput F) (encProd encBits encWordLSAGForkState)

private abbrev LSAGFinWalkOut :=
  (Bool × List WordLSAGForge × WordLSAGForge) × (Bool × List WordLSAGForkEntry × ℕ) ×
    (List ℕ × List (List Bool))

private abbrev encLSAGFinWalkOut : LSAGFinWalkOut ↪ List Bool :=
  encProd (encProd encBool (encProd (encList encWordLSAGForge) encWordLSAGForge))
    (encProd (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary))
      (encProd (encList encUnary) (encList encBits)))

private def lsagFinWalk (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (input : WordLSAGForkPassInput F) (runOut : List Bool × WordLSAGForkState) : LSAGFinWalkOut :=
  let (rawOut, st) := runOut
  let sel := F.lsagSelectTarget isLink input.ctx rawOut st
  let ver := F.lsagVerifyListDet input.ctx.desc input.ctx.chalBits
    input.ctx.tagBase input.banks.answers st.table st.hashCount sel.2.1
  let wc := F.lsagWalkTags ver.2.1 input.ctx.desc input.ctx.chalBits input.ctx.tagBase sel.2.2
  (sel, ver, wc)

private theorem computableInPolyTime_lsagFinWalk (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime (fun x : LSAGFinIn F => F.lsagFinWalk isLink x.1 x.2)
      (encLSAGFinIn F) encLSAGFinWalkOut := by
  have hsel : ComputableInPolyTime
      (fun x : LSAGFinIn F => F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2)
      (encLSAGFinIn F) (encProd encBool (encProd (encList encWordLSAGForge) encWordLSAGForge)) :=
    (F.computableInPolyTime_lsagSelectTarget isLink).comp
      (show ComputableInPolyTime (fun x : LSAGFinIn F => (x.1.ctx, x.2.1, x.2.2))
        (encLSAGFinIn F) (encLSAGSelIn F) by fun_prop)
  have hver : ComputableInPolyTime (fun x : LSAGFinIn F =>
      F.lsagVerifyListDet x.1.ctx.desc x.1.ctx.chalBits x.1.ctx.tagBase x.1.banks.answers
        x.2.2.table x.2.2.hashCount
        (F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2).2.1)
      (encLSAGFinIn F) (encProd encBool (encProd (encList encWordLSAGForkEntry) encUnary)) :=
    F.computableInPolyTime_lsagVerifyListDet.comp
      (show ComputableInPolyTime (fun x : LSAGFinIn F =>
          ((x.1.ctx.desc, x.1.ctx.chalBits, x.1.ctx.tagBase, x.1.banks.answers),
            x.2.2.table, x.2.2.hashCount,
            (F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2).2.1))
        (encLSAGFinIn F) (encLSAGVerListIn F) by fun_prop)
  have hwcArg : ComputableInPolyTime (fun x : LSAGFinIn F =>
      ((F.lsagVerifyListDet x.1.ctx.desc x.1.ctx.chalBits x.1.ctx.tagBase x.1.banks.answers
          x.2.2.table x.2.2.hashCount
          (F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2).2.1).2.1,
        x.1.ctx.desc, x.1.ctx.chalBits, x.1.ctx.tagBase,
        (F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2).2.2))
      (encLSAGFinIn F) (encLSAGWalkIn F) :=
    hver.snd'.fst'.prod
      ((by fun_prop : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.ctx.desc)
        (encLSAGFinIn F) F.encDesc).prod
        ((by fun_prop : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.ctx.chalBits)
          (encLSAGFinIn F) encUnary).prod
          ((by fun_prop : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.ctx.tagBase)
            (encLSAGFinIn F) encBits).prod hsel.snd'.snd')))
  have hwc : ComputableInPolyTime (fun x : LSAGFinIn F =>
      F.lsagWalkTags
        (F.lsagVerifyListDet x.1.ctx.desc x.1.ctx.chalBits x.1.ctx.tagBase x.1.banks.answers
          x.2.2.table x.2.2.hashCount
          (F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2).2.1).2.1
        x.1.ctx.desc x.1.ctx.chalBits x.1.ctx.tagBase
        (F.lsagSelectTarget isLink x.1.ctx x.2.1 x.2.2).2.2)
      (encLSAGFinIn F) (encProd (encList encUnary) (encList encBits)) :=
    (F.computableInPolyTime_lsagWalkTags.comp' hwcArg).of_enc_eq fun x =>
      congrArg (encProd (encList encUnary) (encList encBits))
        (by dsimp only [Function.comp_def])
  exact hsel.prod (hver.prod hwc)

private def lsagGenericForkFinish (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    (input : WordLSAGForkPassInput F) (runOut : List Bool × WordLSAGForkState) :
    WordLSAGForkOut :=
  let fw := F.lsagFinWalk isLink input runOut
  let kStar := lsagArgmaxTag fw.2.2.1
  let maxTag := fw.2.2.1.getD kStar 0
  let nextIdx := (kStar + 1) % fw.1.2.2.ring.length
  let qNextTag := fw.2.2.1.getD nextIdx 0
  if fw.1.1 && decide (0 < fw.1.2.2.ring.length) &&
      decide (lsagTotalVerifyLen fw.1.2.1 ≤ input.ctx.maxVerify) && fw.2.1.1 &&
      decide (kStar == input.ctx.kStarGuess) && decide (0 < maxTag) &&
      decide (0 < qNextTag) && decide (qNextTag - 1 == input.ctx.qNextGuess) &&
      decide (maxTag ≤ input.banks.answers.length) then
    ⟨maxTag, fw.1.2.2.ring.getD nextIdx [], fw.1.2.2.sig.keyImage,
      fw.1.2.2.sig.resp.getD nextIdx [], fw.2.2.2.getD nextIdx []⟩
  else
    ⟨0, [], [], [], []⟩

private theorem computableInPolyTime_lsagFinWalk_argmax (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime (fun x : LSAGFinIn F => F.lsagFinWalk isLink x.1 x.2)
      (encLSAGFinIn F) encLSAGFinWalkOut ∧
    ComputableInPolyTime (fun x : LSAGFinIn F =>
      lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1) (encLSAGFinIn F) encUnary ∧
    ComputableInPolyTime (fun x : LSAGFinIn F =>
      (lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1) %
        (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) (encLSAGFinIn F) encUnary ∧
    ComputableInPolyTime (fun x : LSAGFinIn F =>
      (F.lsagFinWalk isLink x.1 x.2).2.2.1.getD
        (lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1) 0) (encLSAGFinIn F) encUnary := by
  have hfw := F.computableInPolyTime_lsagFinWalk isLink
  have hkstar : ComputableInPolyTime (fun x : LSAGFinIn F =>
      lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1) (encLSAGFinIn F) encUnary :=
    computableInPolyTime_lsagArgmaxTag.comp hfw.snd'.snd'.fst'
  have hnext : ComputableInPolyTime (fun x : LSAGFinIn F =>
      (lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1) %
        (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) (encLSAGFinIn F) encUnary :=
    ComputableInPolyTime.unary_mod.comp (by fun_prop : ComputableInPolyTime
      (fun x : LSAGFinIn F => (lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1,
        (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length))
      (encLSAGFinIn F) (encProd encUnary encUnary))
  have hmax : ComputableInPolyTime (fun x : LSAGFinIn F =>
      (F.lsagFinWalk isLink x.1 x.2).2.2.1.getD
        (lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1) 0) (encLSAGFinIn F) encUnary :=
    ComputableInPolyTime.listGetDWithInput hfw.snd'.snd'.fst' hkstar 0
  exact ⟨hfw, hkstar, hnext, hmax⟩

private theorem computableInPolyTime_lsagGenericForkValid (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime (fun x : LSAGFinIn F =>
      let w := F.lsagFinWalk isLink x.1 x.2
      let kStar := lsagArgmaxTag w.2.2.1
      let nextIdx := (kStar + 1) % w.1.2.2.ring.length
      let maxTag := w.2.2.1.getD kStar 0
      let qNextTag := w.2.2.1.getD nextIdx 0
      w.1.1 && decide (0 < w.1.2.2.ring.length) &&
        decide (lsagTotalVerifyLen w.1.2.1 ≤ x.1.ctx.maxVerify) && w.2.1.1 &&
        decide (kStar == x.1.ctx.kStarGuess) && decide (0 < maxTag) && decide (0 < qNextTag) &&
        decide (qNextTag - 1 == x.1.ctx.qNextGuess) && decide (maxTag ≤ x.1.banks.answers.length))
      (encLSAGFinIn F) encBool := by
  obtain ⟨hfw, hkstar, hnext, hmax⟩ := F.computableInPolyTime_lsagFinWalk_argmax isLink
  have hqn : ComputableInPolyTime (fun x : LSAGFinIn F =>
      (F.lsagFinWalk isLink x.1 x.2).2.2.1.getD
        ((lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1) %
          (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) 0) (encLSAGFinIn F) encUnary :=
    ComputableInPolyTime.listGetDWithInput hfw.snd'.snd'.fst' hnext 0
  have htot : ComputableInPolyTime (fun x : LSAGFinIn F =>
      lsagTotalVerifyLen (F.lsagFinWalk isLink x.1 x.2).1.2.1) (encLSAGFinIn F) encUnary :=
    computableInPolyTime_lsagTotalVerifyLen.comp hfw.fst'.snd'.fst'
  have band {a b : LSAGFinIn F → Bool}
      (ha : ComputableInPolyTime a (encLSAGFinIn F) encBool)
      (hb : ComputableInPolyTime b (encLSAGFinIn F) encBool) :
      ComputableInPolyTime (fun x => a x && b x) (encLSAGFinIn F) encBool :=
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)).comp (ha.prod hb)
  have hc0 : ComputableInPolyTime (fun _ : LSAGFinIn F => 0) (encLSAGFinIn F) encUnary :=
    ComputableInPolyTime.const 0
  have hc1 : ComputableInPolyTime (fun _ : LSAGFinIn F => 1) (encLSAGFinIn F) encUnary :=
    ComputableInPolyTime.const 1
  have hrl : ComputableInPolyTime (fun x : LSAGFinIn F =>
      (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) (encLSAGFinIn F) encUnary := by fun_prop
  have hmv : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.ctx.maxVerify)
      (encLSAGFinIn F) encUnary := by fun_prop
  have hkg : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.ctx.kStarGuess)
      (encLSAGFinIn F) encUnary := by fun_prop
  have hqg : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.ctx.qNextGuess)
      (encLSAGFinIn F) encUnary := by fun_prop
  have hbl : ComputableInPolyTime (fun x : LSAGFinIn F => x.1.banks.answers.length)
      (encLSAGFinIn F) encUnary := by fun_prop
  have h1 := band hfw.fst'.fst' (ComputableInPolyTime.unary_lt' hc0 hrl)
  have h2 := band h1 (ComputableInPolyTime.unary_le' htot hmv)
  have h3 := band h2 hfw.snd'.fst'.fst'
  have h4 := band h3 (ComputableInPolyTime.unary_beq hkstar hkg)
  have h5 := band h4 (ComputableInPolyTime.unary_lt' hc0 hmax)
  have h6 := band h5 (ComputableInPolyTime.unary_lt' hc0 hqn)
  have h7 := band h6
    (ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_sub' hqn hc1) hqg)
  exact band h7 (ComputableInPolyTime.unary_le' hmax hbl)

private theorem computableInPolyTime_lsagGenericForkFinish (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) :
    ComputableInPolyTime (fun x : LSAGFinIn F => F.lsagGenericForkFinish isLink x.1 x.2)
      (encLSAGFinIn F) encWordLSAGForkOut := by
  obtain ⟨hfw, hkstar, hnext, hmax⟩ := F.computableInPolyTime_lsagFinWalk_argmax isLink
  have hpk := ComputableInPolyTime.listGetDWithInput
    (by fun_prop : ComputableInPolyTime
      (fun x : LSAGFinIn F => (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring)
      (encLSAGFinIn F) (encList encBits)) hnext []
  have hresp := ComputableInPolyTime.listGetDWithInput
    (by fun_prop : ComputableInPolyTime
      (fun x : LSAGFinIn F => (F.lsagFinWalk isLink x.1 x.2).1.2.2.sig.resp)
      (encLSAGFinIn F) (encList encBits)) hnext []
  have hcNext := ComputableInPolyTime.listGetDWithInput hfw.snd'.snd'.snd' hnext []
  have hpay : ComputableInPolyTime (fun x : LSAGFinIn F =>
      (⟨(F.lsagFinWalk isLink x.1 x.2).2.2.1.getD
          (lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1) 0,
        (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.getD
          ((lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1) %
            (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) [],
        (F.lsagFinWalk isLink x.1 x.2).1.2.2.sig.keyImage,
        (F.lsagFinWalk isLink x.1 x.2).1.2.2.sig.resp.getD
          ((lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1) %
            (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) [],
        (F.lsagFinWalk isLink x.1 x.2).2.2.2.getD
          ((lsagArgmaxTag (F.lsagFinWalk isLink x.1 x.2).2.2.1 + 1) %
            (F.lsagFinWalk isLink x.1 x.2).1.2.2.ring.length) []⟩ : WordLSAGForkOut))
      (encLSAGFinIn F) encWordLSAGForkOut := by fun_prop
  exact ComputableInPolyTime.ite (F.computableInPolyTime_lsagGenericForkValid isLink) hpay
    (ComputableInPolyTime.const (⟨0, [], [], [], []⟩ : WordLSAGForkOut))

private noncomputable def lsagGenericForkPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ)
    (input : WordLSAGForkPassInput F) : ProbComp WordLSAGForkOut :=
  F.lsagGenericForkFinish isLink input <$> F.lsagForkRun machine c d pubC pubD input

private theorem isPPTOn_lsagGenericForkPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsPPTOn (encWordLSAGForkPassInput F) encWordLSAGForkOut
      (F.lsagGenericForkPass isLink machine c d pubC pubD) :=
  (F.isPPTOn_lsagForkRun machine c d pubC pubD).map_with
    (F.computableInPolyTime_lsagGenericForkFinish isLink)

private def lsagForkOutput (d : F.Desc) (first second : WordLSAGForkOut) : List Bool :=
  if 0 < first.forkCode ∧ second.forkCode = first.forkCode ∧ first.cNext ≠ second.cNext then
    (PrimeOrderGroupFamily.extractNat (F.order d) (ofBits first.cNext) (ofBits second.sTarget)
      (ofBits second.cNext) (ofBits first.sTarget)).bits
  else
    []

private theorem computableInPolyTime_lsagForkOutput :
    ComputableInPolyTime
      (fun x : F.Desc × WordLSAGForkOut × WordLSAGForkOut =>
        F.lsagForkOutput x.1 x.2.1 x.2.2)
      (encProd F.encDesc (encProd encWordLSAGForkOut encWordLSAGForkOut)) encBits := by
  let E := encProd F.encDesc (encProd encWordLSAGForkOut encWordLSAGForkOut)
  have hnat {f : F.Desc × WordLSAGForkOut × WordLSAGForkOut → List Bool}
      (hf : ComputableInPolyTime f E encBits) :
      ComputableInPolyTime (fun x => ofBits (f x)) E encNat :=
    ComputableInPolyTime.bitsToNat.comp hf
  have hextract := PrimeOrderGroupFamily.computableInPolyTime_extractNat
    (show ComputableInPolyTime (fun x : F.Desc × WordLSAGForkOut × WordLSAGForkOut => x.1)
      E F.encDesc by fun_prop)
    (hnat (f := fun x => x.2.1.cNext) (by fun_prop))
    (hnat (f := fun x => x.2.2.sTarget) (by fun_prop))
    (hnat (f := fun x => x.2.2.cNext) (by fun_prop))
    (hnat (f := fun x => x.2.1.sTarget) (by fun_prop))
  have hbits := ComputableInPolyTime.natBits.comp hextract
  have hcond : ComputableInPolyTime (fun x : F.Desc × WordLSAGForkOut × WordLSAGForkOut =>
      decide (0 < x.2.1.forkCode) && (x.2.2.forkCode == x.2.1.forkCode) &&
        !(x.2.1.cNext == x.2.2.cNext)) E encBool := by fun_prop
  have hite := ComputableInPolyTime.ite hcond hbits (ComputableInPolyTime.const [])
  have heq : (fun x : F.Desc × WordLSAGForkOut × WordLSAGForkOut =>
      F.lsagForkOutput x.1 x.2.1 x.2.2) =
      (fun x => if decide (0 < x.2.1.forkCode) && (x.2.2.forkCode == x.2.1.forkCode) &&
          !(x.2.1.cNext == x.2.2.cNext) then
        (PrimeOrderGroupFamily.extractNat (F.order x.1) (ofBits x.2.1.cNext)
          (ofBits x.2.2.sTarget) (ofBits x.2.2.cNext) (ofBits x.2.1.sTarget)).bits else []) := by
    funext x; simp [lsagForkOutput, Bool.and_eq_true, and_assoc]
  rw [heq]; exact hite

private noncomputable def lsagSampleBank (n : ℕ) (d : F.Desc) (m ringMax : ℕ) :
    ProbComp WordLSAGSignBank := do
  let sWords ← OracleComp.replicate ringMax
    ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)
  (fun cWords => (⟨sWords, cWords⟩ : WordLSAGSignBank)) <$>
    OracleComp.replicate ringMax (BitString.sampleList m)

private theorem isPPTOn_lsagSampleBank :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary)))
      encWordLSAGSignBank (fun x => F.lsagSampleBank x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
  have hsItem : IsPPTOn E encBits (fun x => (fun s => (s % F.order x.2.1).bits) <$>
      F.sampleExp x.1 x.2.1) := by
    refine (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).map_with ?_
    have hq : ComputableInPolyTime
        (fun p : (ℕ × F.Desc × ℕ × ℕ) × ℕ => F.order p.1.2.1) (encProd E encNat) encNat :=
      F.computableInPolyTime_order.comp
        (show ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ × ℕ) × ℕ => p.1.2.1)
          (encProd E encNat) F.encDesc by fun_prop)
    have hmod := ComputableInPolyTime.binary_mod'
      (show ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ × ℕ) × ℕ => p.2)
        (encProd E encNat) encNat by fun_prop) hq
    fun_prop
  have hs : IsPPTOn E (encList encBits) (fun x =>
      OracleComp.replicate x.2.2.2
        ((fun s => (s % F.order x.2.1).bits) <$> F.sampleExp x.1 x.2.1)) :=
    IsPPTOn.replicate hsItem (by fun_prop)
  refine hs.bind_with ?_
  have hcItem : IsPPTOn (encProd E (encList encBits)) encBits
      (fun p => BitString.sampleList p.1.2.2.1) :=
    ComputableInPolyTime.sampleList
      (show ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ × ℕ) × List (List Bool) => p.1.2.2.1)
        (encProd E (encList encBits)) encUnary by fun_prop)
  have hc : IsPPTOn (encProd E (encList encBits)) (encList encBits)
      (fun p => OracleComp.replicate p.1.2.2.2 (BitString.sampleList p.1.2.2.1)) :=
    IsPPTOn.replicate hcItem
      (show ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ × ℕ) × List (List Bool) => p.1.2.2.2)
        (encProd E (encList encBits)) encUnary by fun_prop)
  exact hc.map_with (f := fun p cWords => (⟨p.2, cWords⟩ : WordLSAGSignBank)) (by fun_prop)

private def lsagBuildForkContext (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (uWord : List Bool)
    (beta iTarget maxVer kStarGuess qNextGuess : ℕ) (sks : List ℕ) :
    WordLSAGForkContext F :=
  let pkList₀ := sks.map fun s => F.smul (d, s, F.encode d (F.generator d))
  let pkList := if iTarget < sks.length then
      pkList₀.take iTarget ++ uWord :: pkList₀.drop (iTarget + 1)
    else pkList₀
  ⟨n, d, m, F.smul (d, beta, F.encode d (F.generator d)), pkList,
    beta, maxVer, kStarGuess, qNextGuess⟩

private abbrev LSAGBuildCtxIn (F : DecodablePrimeOrderGroupFamily) :=
  (ℕ × F.Desc × ℕ × List Bool) × (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ

private abbrev encLSAGBuildCtxIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGBuildCtxIn F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc (encProd encUnary encBits)))
    (encProd (encProd encNat (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
      (encList encNat))

private theorem computableInPolyTime_lsagBuildForkContext (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : LSAGBuildCtxIn F =>
        F.lsagBuildForkContext x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2
          x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1 x.2.1.2.2.2.2 x.2.2)
      (encLSAGBuildCtxIn F) (encWordLSAGForkContext F) := by
  have hsmul : ComputableInPolyTime
      (fun p : F.Desc × ℕ => F.smul (p.1, p.2, F.encode p.1 (F.generator p.1)))
      (encProd F.encDesc encNat) encBits := by
    have hg : ComputableInPolyTime (fun p : F.Desc × ℕ => F.encode p.1 (F.generator p.1))
        (encProd F.encDesc encNat) encBits := by fun_prop
    exact F.computableInPolyTime_smul.comp
      ((by fun_prop : ComputableInPolyTime (fun p : F.Desc × ℕ => p.1) (encProd F.encDesc encNat)
        F.encDesc).prod
        ((by fun_prop : ComputableInPolyTime (fun p : F.Desc × ℕ => p.2) (encProd F.encDesc encNat)
          encNat).prod hg))
  have hpk0 := ComputableInPolyTime.mapWith hsmul
    (show ComputableInPolyTime (fun x : LSAGBuildCtxIn F => x.1.2.1) (encLSAGBuildCtxIn F)
      F.encDesc by fun_prop)
    (show ComputableInPolyTime (fun x : LSAGBuildCtxIn F => x.2.2) (encLSAGBuildCtxIn F)
      (encList encNat) by fun_prop)
  have htake := ComputableInPolyTime.listTakeWithInput hpk0
    (show ComputableInPolyTime (fun x : LSAGBuildCtxIn F => x.2.1.2.1)
      (encLSAGBuildCtxIn F) encUnary by fun_prop)
  have hdrop := ComputableInPolyTime.listDropWithInput hpk0
    (show ComputableInPolyTime (fun x : LSAGBuildCtxIn F => x.2.1.2.1 + 1)
      (encLSAGBuildCtxIn F) encUnary by fun_prop)
  have hbranch : ComputableInPolyTime (fun x : LSAGBuildCtxIn F =>
      (x.2.2.map fun s => F.smul (x.1.2.1, s, F.encode x.1.2.1 (F.generator x.1.2.1))).take
        x.2.1.2.1 ++ x.1.2.2.2 ::
      (x.2.2.map fun s => F.smul (x.1.2.1, s, F.encode x.1.2.1 (F.generator x.1.2.1))).drop
        (x.2.1.2.1 + 1)) (encLSAGBuildCtxIn F) (encList encBits) := by fun_prop
  have hpk := ComputableInPolyTime.ite
    (show ComputableInPolyTime (fun x : LSAGBuildCtxIn F =>
      decide (x.2.1.2.1 < x.2.2.length)) (encLSAGBuildCtxIn F) encBool by fun_prop)
    hbranch hpk0
  have hbeta := hsmul.comp
    (show ComputableInPolyTime (fun x : LSAGBuildCtxIn F => (x.1.2.1, x.2.1.1))
      (encLSAGBuildCtxIn F) (encProd F.encDesc encNat) by fun_prop)
  unfold lsagBuildForkContext
  dsimp only
  fun_prop

private structure LSAGSampledKeys where
  iTarget : ℕ
  beta : ℕ
  sks : List ℕ
  tape : List Bool

private enc_structure encLSAGSampledKeys : LSAGSampledKeys where
  iTarget : encUnary, beta : encNat, sks : (encList encNat), tape : encBits

private noncomputable def lsagSampleKeys (F : DecodablePrimeOrderGroupFamily)
    (ringSize coinBudget : ℕ → ℕ) (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledKeys := do
  let iTarget ← ProbComp.sampleDyadicIndex (ringSize n)
  let beta ← F.sampleExp n d
  let sks ← OracleComp.replicate (ringSize n) (F.sampleExp n d)
  (fun tape => (⟨iTarget, beta, sks, tape⟩ : LSAGSampledKeys)) <$>
    BitString.sampleList (coinBudget n)

private theorem isPPTOn_lsagSampleKeys (F : DecodablePrimeOrderGroupFamily)
    {ringSize coinBudget : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hcoins : ComputableInPolyTime coinBudget encUnary encUnary) :
    IsPPTOn (encProd encUnary F.encDesc) encLSAGSampledKeys
      (fun x => F.lsagSampleKeys ringSize coinBudget x.1 x.2) := by
  unfold lsagSampleKeys
  let E0 := encProd encUnary F.encDesc
  have hr0 : ComputableInPolyTime (fun x : ℕ × F.Desc => ringSize x.1) E0 encUnary :=
    hring.comp (by fun_prop : ComputableInPolyTime (fun x : ℕ × F.Desc => x.1) E0 encUnary)
  refine (Cslib.Probability.isPPTOn_sampleDyadicIndex hr0).bind_with ?_
  let E1 := encProd E0 encUnary
  refine (F.isPPTOn_sampleExp
    (by fun_prop : ComputableInPolyTime (fun x : (ℕ × F.Desc) × ℕ => x.1.1) E1 encUnary)
    (by fun_prop : ComputableInPolyTime (fun x : (ℕ × F.Desc) × ℕ => x.1.2) E1 F.encDesc)).bind_with
      ?_
  let E2 := encProd E1 encNat
  have hrep := IsPPTOn.replicate
    (F.isPPTOn_sampleExp
      (by fun_prop : ComputableInPolyTime (fun x : ((ℕ × F.Desc) × ℕ) × ℕ => x.1.1.1) E2 encUnary)
      (by fun_prop : ComputableInPolyTime (fun x : ((ℕ × F.Desc) × ℕ) × ℕ => x.1.1.2) E2
        F.encDesc))
    (hring.comp (by fun_prop : ComputableInPolyTime (fun x : ((ℕ × F.Desc) × ℕ) × ℕ => x.1.1.1)
      E2 encUnary))
  refine hrep.bind_with ?_
  let E3 := encProd E2 (encList encNat)
  have hc3 : ComputableInPolyTime
      (fun x : (((ℕ × F.Desc) × ℕ) × ℕ) × List ℕ => coinBudget x.1.1.1.1) E3 encUnary :=
    hcoins.comp (by fun_prop :
      ComputableInPolyTime (fun x : (((ℕ × F.Desc) × ℕ) × ℕ) × List ℕ => x.1.1.1.1) E3 encUnary)
  exact (ComputableInPolyTime.sampleList hc3).map_with
    (f := fun x tape => (⟨x.1.1.2, x.1.2, x.2, tape⟩ : LSAGSampledKeys)) (by fun_prop)

private structure LSAGSampledBanks where
  simBanks : List WordLSAGSignBank
  answers : List (List Bool)
  answers' : List (List Bool)
  kStarGuess : ℕ
  qNextGuess : ℕ

private enc_structure encLSAGSampledBanks : LSAGSampledBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits),
  answers' : (encList encBits), kStarGuess : encUnary, qNextGuess : encUnary

private noncomputable def lsagSampleBanks (F : DecodablePrimeOrderGroupFamily)
    (chalBits Q_adv ringMax maxVerify Q_fork : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : ProbComp LSAGSampledBanks := do
  let simBanks ← OracleComp.replicate (Q_adv n)
    (F.lsagSampleBank n d (chalBits n) (ringMax n))
  let answers ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let answers' ← OracleComp.replicate (Q_fork n) (BitString.sampleList (chalBits n))
  let kStarGuess ← ProbComp.sampleDyadicIndex (maxVerify n)
  (fun qNextGuess => (⟨simBanks, answers, answers', kStarGuess, qNextGuess⟩ : LSAGSampledBanks)) <$>
    ProbComp.sampleDyadicIndex (Q_fork n)

private theorem isPPTOn_lsagSampleBanks (F : DecodablePrimeOrderGroupFamily)
    {chalBits Q_adv ringMax maxVerify Q_fork : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hQadv : ComputableInPolyTime Q_adv encUnary encUnary)
    (hrmax : ComputableInPolyTime ringMax encUnary encUnary)
    (hmver : ComputableInPolyTime maxVerify encUnary encUnary)
    (hQfork : ComputableInPolyTime Q_fork encUnary encUnary) :
    IsPPTOn (encProd encUnary F.encDesc) encLSAGSampledBanks
      (fun x => F.lsagSampleBanks chalBits Q_adv ringMax maxVerify Q_fork x.1 x.2) := by
  unfold lsagSampleBanks
  let E0 := encProd encUnary F.encDesc
  have hbankArg : ComputableInPolyTime
      (fun x : ℕ × F.Desc => (x.1, x.2, chalBits x.1, ringMax x.1))
      E0 (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) :=
    (by fun_prop : ComputableInPolyTime (fun x : ℕ × F.Desc => x.1) E0 encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun x : ℕ × F.Desc => x.2) E0 F.encDesc).prod
        ((hchal.comp
            (by fun_prop : ComputableInPolyTime (fun x : ℕ × F.Desc => x.1) E0 encUnary)).prod
          (hrmax.comp
            (by fun_prop : ComputableInPolyTime (fun x : ℕ × F.Desc => x.1) E0 encUnary))))
  have hQ0 : ComputableInPolyTime (fun x : ℕ × F.Desc => Q_adv x.1) E0 encUnary :=
    hQadv.comp (by fun_prop : ComputableInPolyTime (fun x : ℕ × F.Desc => x.1) E0 encUnary)
  refine (IsPPTOn.replicate (F.isPPTOn_lsagSampleBank.preprocess hbankArg) hQ0).bind_with ?_
  let E1 := encProd E0 (encList encWordLSAGSignBank)
  have hch1 : ComputableInPolyTime (fun x : (ℕ × F.Desc) × List WordLSAGSignBank => chalBits x.1.1)
      E1 encUnary :=
    hchal.comp (by fun_prop :
      ComputableInPolyTime (fun x : (ℕ × F.Desc) × List WordLSAGSignBank => x.1.1) E1 encUnary)
  have hQf1 : ComputableInPolyTime (fun x : (ℕ × F.Desc) × List WordLSAGSignBank => Q_fork x.1.1)
      E1 encUnary :=
    hQfork.comp (by fun_prop :
      ComputableInPolyTime (fun x : (ℕ × F.Desc) × List WordLSAGSignBank => x.1.1) E1 encUnary)
  refine (IsPPTOn.replicate (ComputableInPolyTime.sampleList hch1) hQf1).bind_with ?_
  let E2 := encProd E1 (encList encBits)
  have hch2 : ComputableInPolyTime
      (fun x : ((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool) => chalBits x.1.1.1)
      E2 encUnary :=
    hchal.comp (by fun_prop : ComputableInPolyTime
      (fun x : ((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool) => x.1.1.1) E2 encUnary)
  have hQf2 : ComputableInPolyTime
      (fun x : ((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool) => Q_fork x.1.1.1)
      E2 encUnary :=
    hQfork.comp (by fun_prop : ComputableInPolyTime
      (fun x : ((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool) => x.1.1.1) E2 encUnary)
  refine (IsPPTOn.replicate (ComputableInPolyTime.sampleList hch2) hQf2).bind_with ?_
  let E3 := encProd E2 (encList encBits)
  have hmv3 : ComputableInPolyTime
      (fun x : (((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool)) × List (List Bool) =>
        maxVerify x.1.1.1.1) E3 encUnary :=
    hmver.comp (by fun_prop : ComputableInPolyTime
      (fun x : (((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool)) × List (List Bool) =>
        x.1.1.1.1) E3 encUnary)
  refine (Cslib.Probability.isPPTOn_sampleDyadicIndex hmv3).bind_with ?_
  let E4 := encProd E3 encUnary
  have hQf4 : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool)) ×
          List (List Bool)) × ℕ =>
        Q_fork x.1.1.1.1.1) E4 encUnary :=
    hQfork.comp (by fun_prop : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc) × List WordLSAGSignBank) × List (List Bool)) ×
          List (List Bool)) × ℕ =>
        x.1.1.1.1.1) E4 encUnary)
  exact (Cslib.Probability.isPPTOn_sampleDyadicIndex hQf4).map_with
    (f := fun x qn => (⟨x.1.1.1.2, x.1.1.2, x.1.2, x.2, qn⟩ : LSAGSampledBanks)) (by fun_prop)

private noncomputable def lsagTwoForkPasses (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F) (tape : List Bool)
    (simBanks : List WordLSAGSignBank) (answers answers' : List (List Bool)) :
    ProbComp (List Bool) := do
  let pass1 ← F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers⟩⟩
  let answers2 := answers.take (pass1.forkCode - 1) ++ answers'.drop (pass1.forkCode - 1)
  (fun pass2 => F.lsagForkOutput ctx.desc pass1 pass2) <$>
    F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨ctx, tape, ⟨simBanks, answers2⟩⟩

private abbrev LSAGTwoPassIn (F : DecodablePrimeOrderGroupFamily) :=
  WordLSAGForkContext F × List Bool × List WordLSAGSignBank × List (List Bool) × List (List Bool)

private abbrev encLSAGTwoPassIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGTwoPassIn F ↪ List Bool :=
  encProd (encWordLSAGForkContext F) (encProd encBits
    (encProd (encList encWordLSAGSignBank) (encProd (encList encBits) (encList encBits))))

private abbrev LSAGTwoPassStep2 (F : DecodablePrimeOrderGroupFamily) :=
  LSAGTwoPassIn F × WordLSAGForkOut

private abbrev encLSAGTwoPassStep2 (F : DecodablePrimeOrderGroupFamily) :
    LSAGTwoPassStep2 F ↪ List Bool :=
  encProd (encLSAGTwoPassIn F) encWordLSAGForkOut

private theorem computableInPolyTime_lsagTwoPassStep2In (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : LSAGTwoPassStep2 F =>
      (⟨p.1.1, p.1.2.1, ⟨p.1.2.2.1,
        p.1.2.2.2.1.take (p.2.forkCode - 1) ++ p.1.2.2.2.2.drop (p.2.forkCode - 1)⟩⟩ :
        WordLSAGForkPassInput F))
      (encLSAGTwoPassStep2 F) (encWordLSAGForkPassInput F) := by
  have htake := ComputableInPolyTime.listTakeWithInput
    (show ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.1.2.2.2.1)
      (encLSAGTwoPassStep2 F) (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.2.forkCode - 1)
      (encLSAGTwoPassStep2 F) encUnary by fun_prop)
  have hdrop := ComputableInPolyTime.listDropWithInput
    (show ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.1.2.2.2.2)
      (encLSAGTwoPassStep2 F) (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.2.forkCode - 1)
      (encLSAGTwoPassStep2 F) encUnary by fun_prop)
  have hans2 : ComputableInPolyTime (fun p : LSAGTwoPassStep2 F =>
      p.1.2.2.2.1.take (p.2.forkCode - 1) ++ p.1.2.2.2.2.drop (p.2.forkCode - 1))
      (encLSAGTwoPassStep2 F) (encList encBits) :=
    ((ComputableInPolyTime.listAppend encBits).comp' (htake.prod hdrop)).of_enc_eq fun p =>
      congrArg (encList encBits) (by dsimp only)
  have hmkBanks : ComputableInPolyTime
      (fun q : List WordLSAGSignBank × List (List Bool) => (⟨q.1, q.2⟩ : WordLSAGForkBanks))
      (encProd (encList encWordLSAGSignBank) (encList encBits)) encWordLSAGForkBanks := by
    fun_prop
  have hbanks2 : ComputableInPolyTime (fun p : LSAGTwoPassStep2 F =>
      (⟨p.1.2.2.1, p.1.2.2.2.1.take (p.2.forkCode - 1) ++
        p.1.2.2.2.2.drop (p.2.forkCode - 1)⟩ : WordLSAGForkBanks))
      (encLSAGTwoPassStep2 F) encWordLSAGForkBanks :=
    (hmkBanks.comp' ((by fun_prop : ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.1.2.2.1)
      (encLSAGTwoPassStep2 F) (encList encWordLSAGSignBank)).prod hans2)).of_enc_eq fun p =>
      congrArg encWordLSAGForkBanks (by dsimp only)
  have hmkIn : ComputableInPolyTime
      (fun q : WordLSAGForkContext F × List Bool × WordLSAGForkBanks =>
        (⟨q.1, q.2.1, q.2.2⟩ : WordLSAGForkPassInput F))
      (encProd (encWordLSAGForkContext F) (encProd encBits encWordLSAGForkBanks))
      (encWordLSAGForkPassInput F) := by fun_prop
  have hctx : ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.1.1)
      (encLSAGTwoPassStep2 F) (encWordLSAGForkContext F) := by fun_prop
  have htape : ComputableInPolyTime (fun p : LSAGTwoPassStep2 F => p.1.2.1)
      (encLSAGTwoPassStep2 F) encBits := by fun_prop
  exact (hmkIn.comp' (hctx.prod (htape.prod hbanks2))).of_enc_eq fun p =>
    congrArg (encWordLSAGForkPassInput F) (by dsimp only)

private theorem isPPTOn_lsagTwoForkPasses (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ) :
    IsPPTOn (encLSAGTwoPassIn F) encBits
      (fun x => F.lsagTwoForkPasses isLink machine c dm pubC pubD
        x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have hpre1 : ComputableInPolyTime (fun x : LSAGTwoPassIn F =>
      (⟨x.1, x.2.1, ⟨x.2.2.1, x.2.2.2.1⟩⟩ : WordLSAGForkPassInput F))
      (encLSAGTwoPassIn F) (encWordLSAGForkPassInput F) := by fun_prop
  have hp1 : IsPPTOn (encLSAGTwoPassIn F) encWordLSAGForkOut (fun x =>
      F.lsagGenericForkPass isLink machine c dm pubC pubD ⟨x.1, x.2.1, ⟨x.2.2.1, x.2.2.2.1⟩⟩) :=
    (F.isPPTOn_lsagGenericForkPass isLink machine c dm pubC pubD).preprocess hpre1
  have hp2 : IsPPTOn (encLSAGTwoPassStep2 F) encWordLSAGForkOut (fun p =>
      F.lsagGenericForkPass isLink machine c dm pubC pubD
        ⟨p.1.1, p.1.2.1, ⟨p.1.2.2.1,
          p.1.2.2.2.1.take (p.2.forkCode - 1) ++ p.1.2.2.2.2.drop (p.2.forkCode - 1)⟩⟩) :=
    (F.isPPTOn_lsagGenericForkPass isLink machine c dm pubC pubD).preprocess
      F.computableInPolyTime_lsagTwoPassStep2In
  have hpostArg : ComputableInPolyTime
      (fun q : LSAGTwoPassStep2 F × WordLSAGForkOut => (q.1.1.1.desc, q.1.2, q.2))
      (encProd (encLSAGTwoPassStep2 F) encWordLSAGForkOut)
      (encProd F.encDesc (encProd encWordLSAGForkOut encWordLSAGForkOut)) := by fun_prop
  have hf : ComputableInPolyTime
      (fun q : LSAGTwoPassStep2 F × WordLSAGForkOut => F.lsagForkOutput q.1.1.1.desc q.1.2 q.2)
      (encProd (encLSAGTwoPassStep2 F) encWordLSAGForkOut) encBits :=
    (F.computableInPolyTime_lsagForkOutput.comp' hpostArg).of_enc_eq fun q =>
      congrArg encBits (by dsimp only)
  have h12 : IsPPTOn (encLSAGTwoPassIn F) encBits (fun x => do
      let pass1 ← F.lsagGenericForkPass isLink machine c dm pubC pubD
        ⟨x.1, x.2.1, ⟨x.2.2.1, x.2.2.2.1⟩⟩
      (fun pass2 => F.lsagForkOutput x.1.desc pass1 pass2) <$>
        F.lsagGenericForkPass isLink machine c dm pubC pubD
          ⟨x.1, x.2.1, ⟨x.2.2.1, x.2.2.2.1.take (pass1.forkCode - 1) ++
            x.2.2.2.2.drop (pass1.forkCode - 1)⟩⟩) := by
    refine hp1.bind_with ?_
    refine (hp2.map_with (f := fun q pass2 => F.lsagForkOutput q.1.1.desc q.2 pass2) hf).congr
      fun q => congrArg ProbComp.eval ?_
    exact congrArg (Functor.map fun pass2 => F.lsagForkOutput q.1.1.desc q.2 pass2)
      (congrArg (F.lsagGenericForkPass isLink machine c dm pubC pubD) rfl)
  exact h12.congr fun x => congrArg ProbComp.eval (by dsimp only [lsagTwoForkPasses])

private abbrev LSAGDLAdv0 (F : DecodablePrimeOrderGroupFamily) := ℕ × F.Desc × List Bool
private abbrev encLSAGDLAdv0 (F : DecodablePrimeOrderGroupFamily) :
    LSAGDLAdv0 F ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)
private abbrev LSAGDLAdv1 (F : DecodablePrimeOrderGroupFamily) :=
  LSAGDLAdv0 F × LSAGSampledKeys
private abbrev encLSAGDLAdv1 (F : DecodablePrimeOrderGroupFamily) :
    LSAGDLAdv1 F ↪ List Bool :=
  encProd (encLSAGDLAdv0 F) encLSAGSampledKeys
private abbrev LSAGDLAdv2 (F : DecodablePrimeOrderGroupFamily) :=
  LSAGDLAdv1 F × LSAGSampledBanks
private abbrev encLSAGDLAdv2 (F : DecodablePrimeOrderGroupFamily) :
    LSAGDLAdv2 F ↪ List Bool :=
  encProd (encLSAGDLAdv1 F) encLSAGSampledBanks

/-- Generic two-pass forking discrete-logarithm extractor targeting EUF-CMA (`isLink = false`) or
`t`-linkability (`isLink = true`) adversaries over explicit step and query budgets. -/
noncomputable def lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ)
    (n : ℕ) (du : F.Desc × List Bool) : ProbComp (List Bool) := do
  let keys ← F.lsagSampleKeys ringSize coinBudget n du.1
  let banks ← F.lsagSampleBanks chalBits Q_adv ringMax maxVerify Q_fork n du.1
  F.lsagTwoForkPasses isLink machine c dm pubC pubD
    (F.lsagBuildForkContext n du.1 (chalBits n) du.2
      keys.beta keys.iTarget (maxVerify n) banks.kStarGuess banks.qNextGuess keys.sks)
    keys.tape banks.simBanks banks.answers banks.answers'

/-- `lsagGenericDLAdversary` is uniform strict PPT (`IsPPTOn`) on `F.encDiscreteLogInput`
whenever all ring, challenge, query, verification, and coin-budget schedules are polynomial-time
computable. -/
theorem isPPTOn_lsagGenericDLAdversary (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hQadv : ComputableInPolyTime Q_adv encUnary encUnary)
    (hrmax : ComputableInPolyTime ringMax encUnary encUnary)
    (hmver : ComputableInPolyTime maxVerify encUnary encUnary)
    (hQfork : ComputableInPolyTime Q_fork encUnary encUnary)
    (hcoins : ComputableInPolyTime coinBudget encUnary encUnary)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c dm pubC pubD : ℕ) :
    IsPPTOn F.toPrimeOrderGroupFamily.encDiscreteLogInput encBits
      (fun x => F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax maxVerify
        Q_fork coinBudget machine c dm pubC pubD x.1 x.2) := by
  unfold lsagGenericDLAdversary
  have hprep1 : ComputableInPolyTime (fun x : LSAGDLAdv0 F => (x.1, x.2.1))
      (encLSAGDLAdv0 F) (encProd encUnary F.encDesc) := by fun_prop
  refine ((F.isPPTOn_lsagSampleKeys hring hcoins).preprocess hprep1).bind_with ?_
  have hprep2 : ComputableInPolyTime (fun x : LSAGDLAdv1 F => (x.1.1, x.1.2.1))
      (encLSAGDLAdv1 F) (encProd encUnary F.encDesc) := by fun_prop
  refine ((F.isPPTOn_lsagSampleBanks hchal hQadv hrmax hmver hQfork).preprocess
    hprep2).bind_with ?_
  have hn : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.1.1.1)
      (encLSAGDLAdv2 F) encUnary := by fun_prop
  have hm := hchal.comp' hn
  have hmv := hmver.comp' hn
  have hctxIn : ComputableInPolyTime (fun p : LSAGDLAdv2 F =>
      ((p.1.1.1, p.1.1.2.1, chalBits p.1.1.1, p.1.1.2.2),
        (p.1.2.beta, p.1.2.iTarget, maxVerify p.1.1.1, p.2.kStarGuess, p.2.qNextGuess),
        p.1.2.sks)) (encLSAGDLAdv2 F) (encLSAGBuildCtxIn F) := by
    have h1 : ComputableInPolyTime (fun p : LSAGDLAdv2 F =>
        (p.1.1.1, p.1.1.2.1, chalBits p.1.1.1, p.1.1.2.2)) (encLSAGDLAdv2 F)
        (encProd encUnary (encProd F.encDesc (encProd encUnary encBits))) :=
      hn.prod ((by fun_prop : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.1.1.2.1)
        (encLSAGDLAdv2 F) F.encDesc).prod
        (hm.prod (by fun_prop : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.1.1.2.2)
          (encLSAGDLAdv2 F) encBits)))
    have h2 : ComputableInPolyTime (fun p : LSAGDLAdv2 F =>
        (p.1.2.beta, p.1.2.iTarget, maxVerify p.1.1.1, p.2.kStarGuess, p.2.qNextGuess))
        (encLSAGDLAdv2 F)
        (encProd encNat (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) :=
      (by fun_prop : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.1.2.beta)
        (encLSAGDLAdv2 F) encNat).prod
        ((by fun_prop : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.1.2.iTarget)
          (encLSAGDLAdv2 F) encUnary).prod
          (hmv.prod ((by fun_prop : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.2.kStarGuess)
            (encLSAGDLAdv2 F) encUnary).prod
            (by fun_prop : ComputableInPolyTime (fun p : LSAGDLAdv2 F => p.2.qNextGuess)
              (encLSAGDLAdv2 F) encUnary))))
    exact h1.prod (h2.prod (by fun_prop : ComputableInPolyTime
      (fun p : LSAGDLAdv2 F => p.1.2.sks) (encLSAGDLAdv2 F) (encList encNat)))
  have hctx := F.computableInPolyTime_lsagBuildForkContext.comp' hctxIn
  have hpassRest : ComputableInPolyTime (fun p : LSAGDLAdv2 F =>
      (p.1.2.tape, p.2.simBanks, p.2.answers, p.2.answers')) (encLSAGDLAdv2 F)
      (encProd encBits (encProd (encList encWordLSAGSignBank)
        (encProd (encList encBits) (encList encBits)))) := by fun_prop
  exact ((F.isPPTOn_lsagTwoForkPasses isLink machine c dm pubC pubD).preprocess
    (hctx.prod hpassRest)).congr fun p => congrArg ProbComp.eval (by dsimp only [Function.comp_def])

/-! ### Replay query/length bounds and table-query invariants -/

/-- Polynomial upper bound on the decoded signing-request ring length as a function of the query
word length. -/
theorem length_decoderWordLSAGSignReq_ring_le :
    ∃ dc dd : ℕ, ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd := by
  have hcomp : ComputableInPolyTime decoderWordLSAGSignReq.decode encBits encWordLSAGSignReq := by
    fun_prop
  obtain ⟨dc, dd, hle⟩ := (ComputableInPolyTime.isPPTOn hcomp).length_le
  refine ⟨dc, dd, fun w => ?_⟩
  have h1 : (decoderWordLSAGSignReq.decode w).ring.length ≤
      (encList encBits (decoderWordLSAGSignReq.decode w).ring).length :=
    length_le_length_encList encBits _
  have h2 : (encList encBits (decoderWordLSAGSignReq.decode w).ring).length ≤
      (encWordLSAGSignReq (decoderWordLSAGSignReq.decode w)).length := by
    rw [encWordLSAGSignReq_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encUnary)
      ((decoderWordLSAGSignReq.decode w).ring, (decoderWordLSAGSignReq.decode w).msg,
        (decoderWordLSAGSignReq.decode w).signerIdx)
  have h3 := hle w (decoderWordLSAGSignReq.decode w) (by simp)
  exact h1.trans (h2.trans (by simpa only [encBits_apply] using h3))

private theorem lsagTotalVerifyLen_le_encForge (fg : WordLSAGForge) :
    lsagTotalVerifyLen [fg] ≤ (encWordLSAGForge fg).length := by
  have h1 : lsagTotalVerifyLen [fg] = fg.ring.length := by simp [lsagTotalVerifyLen]
  have h2 : fg.ring.length ≤ (encList encBits fg.ring).length :=
    length_le_length_encList encBits fg.ring
  have h3 : (encList encBits fg.ring).length ≤ (encWordLSAGForge fg).length := by
    rw [encWordLSAGForge_apply]
    exact length_le_encProd_left (encList encBits) (encProd encBits encWordLSAGSig)
      (fg.ring, fg.msg, fg.sig)
  exact h1 ▸ h2.trans h3

private theorem lsagTotalVerifyLen_le_encLinkOut (out : WordLSAGLinkOut) :
    lsagTotalVerifyLen out.sigs ≤ (encWordLSAGLinkOut out).length := by
  have h1 : lsagTotalVerifyLen out.sigs ≤ (encList encWordLSAGForge out.sigs).length := by
    rw [lsagTotalVerifyLen_eq_sum]
    have hsum : (out.sigs.map fun fg => fg.ring.length).sum ≤
        (out.sigs.map fun fg => (encWordLSAGForge fg).length).sum := by
      refine List.sum_le_sum fun fg _ => ?_
      simpa [lsagTotalVerifyLen] using lsagTotalVerifyLen_le_encForge fg
    exact hsum.trans (sum_length_le_length_encList encWordLSAGForge out.sigs)
  have h2 : (encList encWordLSAGForge out.sigs).length ≤ (encWordLSAGLinkOut out).length := by
    rw [encWordLSAGLinkOut_apply]
    exact length_le_encProd_right (encList (encProd encBits encBits)) (encList encWordLSAGForge)
      (out.corruptKeys, out.sigs)
  exact h1.trans h2

private theorem lsagArgmaxTag_lt {tags : List ℕ} (ht : 0 < tags.length) :
    lsagArgmaxTag tags < tags.length := by
  have hfold : ∀ (xs : List ℕ) (best : ℕ × ℕ),
      (∀ x ∈ xs, x < tags.length) → best.1 < tags.length →
      (xs.foldl (fun (best : ℕ × ℕ) (t : ℕ) =>
        let v := tags.getD t 0
        if best.2 < v then (t, v) else best) best).1 < tags.length := by
    intro xs
    induction xs with
    | nil => intro best _ hbest; exact hbest
    | cons x rest ih =>
      intro best hxs hbest
      refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ?_
      dsimp only
      split_ifs
      · exact hxs x List.mem_cons_self
      · exact hbest
  exact hfold (List.range tags.length) (0, 0) (fun x hx => List.mem_range.mp hx) ht

private theorem lsagArgmaxFold_mono (tags xs : List ℕ) (b : ℕ × ℕ) :
    b.2 ≤ (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) b).2 := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons z zs ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hz
    · exact (le_of_lt hz).trans (ih (z, tags.getD z 0))
    · exact ih b

private theorem lsagArgmaxFold_spec (tags xs : List ℕ) (best : ℕ × ℕ)
    (hb : best.2 ≤ tags.getD best.1 0) :
    (∀ y ∈ xs, tags.getD y 0 ≤
      (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
        if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).2) ∧
    (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).2 ≤
    tags.getD (xs.foldl (fun (b : ℕ × ℕ) (k : ℕ) =>
      if b.2 < tags.getD k 0 then (k, tags.getD k 0) else b) best).1 0 := by
  induction xs generalizing best with
  | nil => exact ⟨fun _ hy => absurd hy List.not_mem_nil, hb⟩
  | cons z rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hrest, hfin⟩ := ih (z, tags.getD z 0) le_rfl
      refine ⟨fun y hy => ?_, hfin⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact lsagArgmaxFold_mono tags rest (y, tags.getD y 0)
      · exact hrest y hy'
    · obtain ⟨hrest, hfin⟩ := ih best hb
      refine ⟨fun y hy => ?_, hfin⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (not_lt.mp hlt).trans (lsagArgmaxFold_mono tags rest best)
      · exact hrest y hy'

private theorem lsagArgmaxTag_getD_ge {tags : List ℕ} (t : ℕ) (ht : t < tags.length) :
    tags.getD t 0 ≤ tags.getD (lsagArgmaxTag tags) 0 := by
  obtain ⟨hmem, hval⟩ := lsagArgmaxFold_spec tags (List.range tags.length) (0, 0) (Nat.zero_le _)
  have h1 := hmem t (List.mem_range.mpr ht)
  dsimp only [lsagArgmaxTag]
  omega

private theorem lsagVerifyStepDet_find?_preserve (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (answers : List (List Bool)) (acc : LSAGVerifyAcc) (t : ℕ)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : acc.tbl.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyStepDet d m hWord fg answers acc t).tbl.find? (fun y => y.point == x) =
      some e := by
  dsimp only [lsagVerifyStepDet]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun y => y.point == pt) with
  | some _ => simpa only [Option.elim_some] using hfind
  | none =>
    cases hans : answers[acc.count]? with
    | none => simpa only [Option.elim_none] using hfind
    | some ans =>
      have hne : (pt == x) = false := by
        by_cases heq : pt = x
        · subst heq; rw [hlu] at hfind; cases hfind
        · simp [heq]
      simp only [Option.elim_some, Option.elim_none]
      rw [List.find?_cons_of_neg (by simpa [Bool.not_eq_true] using hne)]
      exact hfind

private theorem lsagVerifyOneAcc_find?_preserve (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (st : Bool × List WordLSAGForkEntry × ℕ) (fg : WordLSAGForge)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : st.2.1.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyOneAcc d m hWord answers st fg).tbl.find? (fun y => y.point == x) = some e := by
  dsimp only [lsagVerifyOneAcc]
  have hfold : ∀ (xs : List ℕ) (acc : LSAGVerifyAcc),
      acc.tbl.find? (fun y => y.point == x) = some e →
      (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).tbl.find?
        (fun y => y.point == x) = some e := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons k rest ih =>
      intro acc h
      exact ih _ (F.lsagVerifyStepDet_find?_preserve d m hWord fg answers acc k h)
  exact hfold _ _ hfind

private theorem lsagVerifyListDet_find?_preserve (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : tbl.find? (fun y => y.point == x) = some e) :
    (F.lsagVerifyListDet d m hWord answers tbl count sigs).2.1.find?
      (fun y => y.point == x) = some e := by
  dsimp only [lsagVerifyListDet]
  have hfold : ∀ (xs : List WordLSAGForge) (st : Bool × List WordLSAGForkEntry × ℕ),
      st.2.1.find? (fun y => y.point == x) = some e →
      (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).2.1.find?
        (fun y => y.point == x) = some e := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      dsimp only [List.foldl_cons, lsagVerifyOneDet]
      split_ifs
      · exact ih _ (F.lsagVerifyOneAcc_find?_preserve d m hWord answers st fg h)
      · exact ih _ h
  exact hfold _ _ hfind

private theorem lsagVerifyListDet_fold_ok_iff (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (ok0 : Bool) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hok : (sigs.foldl (F.lsagVerifyOneDet d m hWord answers) (ok0, tbl0, cnt0)).1 = true) :
    ok0 = true := by
  have hfold : ∀ (xs : List WordLSAGForge) (st : Bool × List WordLSAGForkEntry × ℕ),
      (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).1 = true → st.1 = true := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      dsimp only [List.foldl_cons] at h
      have h1 := ih _ h
      dsimp only [lsagVerifyOneDet] at h1
      split_ifs at h1
      · simp only [Bool.and_eq_true] at h1; exact h1.1
  exact hfold sigs (ok0, tbl0, cnt0) hok

private theorem lsagVerifyStepDet_curC_in_tbl (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ)
    (hlen : acc.count < answers.length) :
    let acc' := F.lsagVerifyStepDet d m hWord fg answers acc t
    let pt := F.lsagStepPt d hWord fg acc.curC t
    ∃ e, acc'.tbl.find? (fun y => y.point == pt) = some e ∧ acc'.curC = e.ans.take m := by
  dsimp only [lsagVerifyStepDet]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun y => y.point == pt) with
  | some e =>
    exact ⟨e, by simpa only [Option.elim_some] using hlu, rfl⟩
  | none =>
    cases hans : answers[acc.count]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hans) (not_le.mpr hlen)
    | some ans =>
      refine ⟨⟨pt, ans, acc.count + 1⟩, ?_, rfl⟩
      simp only [Option.elim_some, Option.elim_none, List.find?_cons_of_pos, beq_self_eq_true]

private theorem lsagVerifyStepDet_count_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ) :
    acc.count ≤ (F.lsagVerifyStepDet d m hWord fg answers acc t).count ∧
    (F.lsagVerifyStepDet d m hWord fg answers acc t).count ≤ acc.count + 1 := by
  dsimp only [lsagVerifyStepDet]
  cases acc.tbl.find? (fun y => y.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some _ => simp
  | none =>
    cases answers[acc.count]? with
    | none => simp
    | some _ => simp

private theorem lsagVerifyFold_count_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (xs : List ℕ) (acc : LSAGVerifyAcc) :
    acc.count ≤ (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).count ∧
    (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).count ≤ acc.count + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    have h1 := F.lsagVerifyStepDet_count_le d m hWord answers fg acc k
    have h2 := ih (F.lsagVerifyStepDet d m hWord fg answers acc k)
    simp only [List.foldl_cons, List.length_cons]
    omega

private theorem lsagVerifyFold_find?_preserve (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (xs : List ℕ) (acc : LSAGVerifyAcc)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : acc.tbl.find? (fun y => y.point == x) = some e) :
    (xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc).tbl.find?
      (fun y => y.point == x) = some e := by
  induction xs generalizing acc with
  | nil => exact hfind
  | cons k rest ih =>
    exact ih _ (F.lsagVerifyStepDet_find?_preserve d m hWord fg answers acc k hfind)

private theorem lsagVerifyOneAcc_find?_mono_prefix (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 k : ℕ) (hk : k ≤ fg.ring.length)
    {x : List Bool} {e : WordLSAGForkEntry}
    (hfind : ((List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e) :
    ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e := by
  obtain ⟨r, hr⟩ : ∃ r, fg.ring.length = k + r := ⟨fg.ring.length - k, by omega⟩
  rw [hr, List.range_add, List.foldl_append]
  exact F.lsagVerifyFold_find?_preserve d m hWord answers fg _ _ hfind

private theorem lsagWalkFold_prefix_step (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k + 1 ≤ fg.ring.length) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e)
    (hc : ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg)
        ⟨fg.sig.c0, [], []⟩).curC =
      ((List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).curC) :
    let vPre := (List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩
    let wPre := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    let vNext := F.lsagVerifyStepDet d m hWord fg answers vPre k
    let wNext := F.lsagWalkStep tbl' d m hWord fg wPre k
    let pt := F.lsagStepPt d hWord fg wPre.curC k
    ∃ e, tbl'.find? (fun y => y.point == pt) = some e ∧
      wNext.curC = vNext.curC ∧ vNext.curC = e.ans.take m ∧
      wNext.tagsRev = e.tag :: wPre.tagsRev ∧ wNext.csRev = wPre.curC :: wPre.csRev := by
  intro vPre wPre vNext wNext pt
  have hcnt : vPre.count ≤ cnt0 + k := by
    have h := (F.lsagVerifyFold_count_le d m hWord answers fg (List.range k)
      ⟨fg.sig.c0, tbl0, cnt0⟩).2
    simpa only [List.length_range] using h
  have hlt : vPre.count < answers.length := by omega
  obtain ⟨e, heFind, heCur⟩ := F.lsagVerifyStepDet_curC_in_tbl d m hWord answers fg vPre k hlt
  have heMid : ((List.range (k + 1)).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find?
      (fun y => y.point == F.lsagStepPt d hWord fg vPre.curC k) = some e := by
    rw [List.range_succ, List.foldl_concat]
    exact heFind
  have hptEq : pt = F.lsagStepPt d hWord fg vPre.curC k := by dsimp only [pt]; rw [hc]
  have heTbl : tbl'.find? (fun y => y.point == pt) = some e := by
    rw [hptEq]
    exact hmono (F.lsagVerifyOneAcc_find?_mono_prefix d m hWord answers fg tbl0 cnt0 (k + 1)
      hk heMid)
  refine ⟨e, heTbl, ?_⟩
  dsimp only [wNext, lsagWalkStep]
  rw [heTbl]
  exact ⟨heCur.symm, heCur, rfl, rfl⟩

private theorem lsagWalkFold_prefix_match (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k ≤ fg.ring.length) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e) :
    let vAcc := (List.range k).foldl (F.lsagVerifyStepDet d m hWord fg answers)
      ⟨fg.sig.c0, tbl0, cnt0⟩
    let wAcc := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    wAcc.curC = vAcc.curC ∧ wAcc.tagsRev.length = k ∧ wAcc.csRev.length = k ∧
    ∀ t (_ht : t < k),
      let pt := F.lsagStepPt d hWord fg (wAcc.csRev.reverse.getD t []) t
      ∃ e, tbl'.find? (fun y => y.point == pt) = some e ∧
        wAcc.tagsRev.reverse.getD t 0 = e.tag ∧
        (t + 1 < k → wAcc.csRev.reverse.getD (t + 1) [] = e.ans.take m) ∧
        (t + 1 = k → vAcc.curC = e.ans.take m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hc, htLen, hcLen, hprev⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e, heTbl, hcurEq, hvCur, hwTags, hwCs⟩ :=
      F.lsagWalkFold_prefix_step d m hWord answers fg tbl0 tbl' cnt0 k hk hlen hmono hc
    set wPre := (List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg) ⟨fg.sig.c0, [], []⟩
    set wNext := (List.range (k + 1)).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩
    have hwNextEq : wNext = F.lsagWalkStep tbl' d m hWord fg wPre k := by
      simp only [wNext, wPre, List.range_succ, List.foldl_concat]
    have hcurEq' : wNext.curC =
        ((List.range (k + 1)).foldl (F.lsagVerifyStepDet d m hWord fg answers)
          ⟨fg.sig.c0, tbl0, cnt0⟩).curC := by
      rw [hwNextEq, List.range_succ, List.foldl_concat]; exact hcurEq
    have htagsLen' : wNext.tagsRev.length = k + 1 := by
      rw [hwNextEq, hwTags, List.length_cons, htLen]
    have hcsLen' : wNext.csRev.length = k + 1 := by
      rw [hwNextEq, hwCs, List.length_cons, hcLen]
    refine ⟨hcurEq', htagsLen', hcsLen', fun t ht => ?_⟩
    have hcsRevLen : wPre.csRev.reverse.length = k := by rw [List.length_reverse, hcLen]
    have htagsRevLen : wPre.tagsRev.reverse.length = k := by rw [List.length_reverse, htLen]
    rw [hwNextEq, hwCs, hwTags, List.reverse_cons, List.reverse_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · obtain ⟨et, hetTbl, hetTag, hetNext, hetLast⟩ := hprev t ht'
      have hcsT : (wPre.csRev.reverse ++ [wPre.curC]).getD t [] = wPre.csRev.reverse.getD t [] :=
        List.getD_append _ _ _ _ (hcsRevLen ▸ ht')
      have htagT : (wPre.tagsRev.reverse ++ [e.tag]).getD t 0 = wPre.tagsRev.reverse.getD t 0 :=
        List.getD_append _ _ _ _ (htagsRevLen ▸ ht')
      refine ⟨et, by rwa [hcsT], by rwa [htagT], fun hlt => ?_, fun heq => by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
      · rw [List.getD_append _ _ _ _ (hcsRevLen ▸ hlt')]; exact hetNext hlt'
      · rw [heq', List.getD_append_right _ _ _ _ (hcsRevLen ▸ le_rfl)]
        simp only [hcsRevLen, Nat.sub_self, List.getD_cons_zero, hc]
        exact hetLast heq'
    · rw [List.getD_append_right _ _ _ _ (hcsRevLen ▸ le_rfl),
        List.getD_append_right _ _ _ _ (htagsRevLen ▸ le_rfl)]
      simp only [hcsRevLen, htagsRevLen, Nat.sub_self, List.getD_cons_zero]
      exact ⟨e, heTbl, rfl, fun hlt => by omega, fun _ => by
        simpa only [List.range_succ, List.foldl_concat] using hvCur⟩

private theorem lsagWalkFold_csRev_getD_zero (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (tbl0 tbl' : List WordLSAGForkEntry) (cnt0 k : ℕ)
    (hk : k ≤ fg.ring.length) (hkPos : 0 < k) (hlen : cnt0 + fg.ring.length ≤ answers.length)
    (hmono : ∀ {x e},
      ((List.range fg.ring.length).foldl (F.lsagVerifyStepDet d m hWord fg answers)
        ⟨fg.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tbl'.find? (fun y => y.point == x) = some e) :
    ((List.range k).foldl (F.lsagWalkStep tbl' d m hWord fg)
      ⟨fg.sig.c0, [], []⟩).csRev.reverse.getD 0 [] = fg.sig.c0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    cases k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, lsagWalkStep]
      cases tbl'.find? _ <;> simp
    | succ k' =>
      set wPre := (List.range (k' + 1)).foldl (F.lsagWalkStep tbl' d m hWord fg)
        ⟨fg.sig.c0, [], []⟩
      have hwLen : wPre.csRev.length = k' + 1 :=
        (F.lsagWalkFold_prefix_match d m hWord answers fg tbl0 tbl' cnt0 (k' + 1)
          (Nat.le_of_succ_le hk) hlen hmono).2.2.1
      dsimp only [lsagWalkStep]
      cases hlu : tbl'.find? _ <;>
        · dsimp only [Option.elim]
          rw [List.reverse_cons]
          exact (List.getD_append wPre.csRev.reverse [wPre.curC] [] 0
            (by rw [List.length_reverse, hwLen]; exact Nat.succ_pos k')).trans
            (ih (Nat.le_of_succ_le hk) (Nat.succ_pos k'))

private theorem lsagVerifyListDet_cons_step (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (hd : WordLSAGForge) (rest : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen (hd :: rest) ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)).1 = true) :
    let st1 := F.lsagVerifyOneDet d m hWord answers (true, tbl0, cnt0) hd
    F.lsagVerifyFormat d m hWord hd.ring hd.sig = true ∧
      st1.2.2 + lsagTotalVerifyLen rest ≤ answers.length ∧
      st1 = (true, st1.2.1, st1.2.2) := by
  dsimp only [lsagVerifyListDet, List.foldl_cons] at hok
  have hhd_ok : (F.lsagVerifyOneDet d m hWord answers (true, tbl0, cnt0) hd).1 = true :=
    F.lsagVerifyListDet_fold_ok_iff d m hWord answers rest _ _ _ hok
  have hfmtHd : F.lsagVerifyFormat d m hWord hd.ring hd.sig = true := by
    dsimp only [lsagVerifyOneDet] at hhd_ok
    split_ifs at hhd_ok with hfmt
    exact hfmt
  have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
    simp [lsagTotalVerifyLen_eq_sum]
  set st1 := F.lsagVerifyOneDet d m hWord answers (true, tbl0, cnt0) hd
  have hcnt1 : st1.2.2 ≤ cnt0 + hd.ring.length := by
    simp only [st1, lsagVerifyOneDet, hfmtHd, ↓reduceIte]
    simpa only [lsagVerifyOneAcc, List.length_range] using
      (F.lsagVerifyFold_count_le d m hWord answers hd (List.range hd.ring.length)
        ⟨hd.sig.c0, tbl0, cnt0⟩).2
  have hst1Eq : st1 = (true, st1.2.1, st1.2.2) := by
    rcases st1 with ⟨a, b, c⟩
    subst hhd_ok
    rfl
  exact ⟨hfmtHd, by omega, hst1Eq⟩

private theorem lsagVerifyListDet_mem_head (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (hd : WordLSAGForge) (rest : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen (hd :: rest) ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)).1 = true) :
    let ver := F.lsagVerifyListDet d m hWord answers tbl0 cnt0 (hd :: rest)
    F.lsagVerifyFormat d m hWord hd.ring hd.sig = true ∧
    let wc := F.lsagWalkTags ver.2.1 d m hWord hd
    wc.1.length = hd.ring.length ∧ wc.2.length = hd.ring.length ∧
    ∀ t (_ht : t < hd.ring.length),
      let pt := F.lsagStepPt d hWord hd (wc.2.getD t []) t
      ∃ e, ver.2.1.find? (fun y => y.point == pt) = some e ∧
        wc.1.getD t 0 = e.tag ∧
        wc.2.getD ((t + 1) % hd.ring.length) [] = e.ans.take m := by
  dsimp only [lsagVerifyListDet, List.foldl_cons]
  have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
    simp [lsagTotalVerifyLen_eq_sum]
  set st1 := F.lsagVerifyOneDet d m hWord answers (true, tbl0, cnt0) hd
  obtain ⟨hfmtHd, _, hst1Eq⟩ :=
    F.lsagVerifyListDet_cons_step d m hWord answers hd rest tbl0 cnt0 hlen hok
  set tblEnd := (rest.foldl (F.lsagVerifyOneDet d m hWord answers) st1).2.1
  have hmono : ∀ {x e},
      ((List.range hd.ring.length).foldl (F.lsagVerifyStepDet d m hWord hd answers)
        ⟨hd.sig.c0, tbl0, cnt0⟩).tbl.find? (fun y => y.point == x) = some e →
      tblEnd.find? (fun y => y.point == x) = some e := by
    intro x e hx
    dsimp only [tblEnd, st1]
    rw [hst1Eq]
    refine F.lsagVerifyListDet_find?_preserve d m hWord answers st1.2.1 st1.2.2 rest ?_
    simpa [st1, lsagVerifyOneDet, hfmtHd, lsagVerifyOneAcc] using hx
  have hm := F.lsagWalkFold_prefix_match d m hWord answers hd tbl0 tblEnd cnt0
    hd.ring.length le_rfl (by omega) hmono
  have hcur : ((List.range hd.ring.length).foldl (F.lsagVerifyStepDet d m hWord hd answers)
      ⟨hd.sig.c0, tbl0, cnt0⟩).curC = hd.sig.c0 := by
    have hhd_ok : st1.1 = true := congrArg Prod.fst hst1Eq
    simp only [st1, lsagVerifyOneDet, hfmtHd, ↓reduceIte, Bool.true_and, beq_iff_eq,
      lsagVerifyOneAcc] at hhd_ok
    exact hhd_ok
  have hpos : 0 < hd.ring.length := by
    simp only [lsagVerifyFormat, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hfmtHd
    exact List.length_pos_of_ne_nil hfmtHd.1.1.1.1.1.2
  have hc0 := F.lsagWalkFold_csRev_getD_zero d m hWord answers hd tbl0 tblEnd cnt0
    hd.ring.length le_rfl hpos (by omega) hmono
  refine ⟨hfmtHd, by simpa only [lsagWalkTags, lsagWalkFold, List.length_reverse] using hm.2.1,
    by simpa only [lsagWalkTags, lsagWalkFold, List.length_reverse] using hm.2.2.1,
    fun t ht => ?_⟩
  obtain ⟨e, heF, heTag, heNext, heLast⟩ := hm.2.2.2 t ht
  refine ⟨e, heF, heTag, ?_⟩
  dsimp only [lsagWalkTags, lsagWalkFold] at hc0 ⊢
  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht) with
  | inl hlt =>
    rw [Nat.mod_eq_of_lt hlt]
    exact heNext hlt
  | inr heq =>
    have heq' : t + 1 = hd.ring.length := heq
    rw [heq', Nat.mod_self, hc0, ← hcur]
    exact heLast heq

private theorem lsagVerifyListDet_mem_spec (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (hlen : cnt0 + lsagTotalVerifyLen sigs ≤ answers.length)
    (hok : (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs).1 = true)
    {fg : WordLSAGForge} (hfg : fg ∈ sigs) :
    let ver := F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs
    F.lsagVerifyFormat d m hWord fg.ring fg.sig = true ∧
    let wc := F.lsagWalkTags ver.2.1 d m hWord fg
    wc.1.length = fg.ring.length ∧ wc.2.length = fg.ring.length ∧
    ∀ t (_ht : t < fg.ring.length),
      let pt := F.lsagStepPt d hWord fg (wc.2.getD t []) t
      ∃ e, ver.2.1.find? (fun y => y.point == pt) = some e ∧
        wc.1.getD t 0 = e.tag ∧
        wc.2.getD ((t + 1) % fg.ring.length) [] = e.ans.take m := by
  induction sigs generalizing tbl0 cnt0 with
  | nil => cases hfg
  | cons hd rest ih =>
    rcases List.mem_cons.mp hfg with rfl | hmem
    · exact F.lsagVerifyListDet_mem_head d m hWord answers fg rest tbl0 cnt0 hlen hok
    · dsimp only [lsagVerifyListDet, List.foldl_cons]
      set st1 := F.lsagVerifyOneDet d m hWord answers (true, tbl0, cnt0) hd
      obtain ⟨_, hrem, hst1Eq⟩ :=
        F.lsagVerifyListDet_cons_step d m hWord answers hd rest tbl0 cnt0 hlen hok
      dsimp only [st1]
      rw [hst1Eq]
      exact ih st1.2.1 st1.2.2 hrem
        (by dsimp only [lsagVerifyListDet, st1] at hok ⊢; rw [← hst1Eq]; exact hok) hmem

private def LSAGTableQuerySpec (queries answers : List (List Bool))
    (tbl : List WordLSAGForkEntry) (count : ℕ) : Prop :=
  count = queries.length ∧ count ≤ answers.length ∧
  ∀ e ∈ tbl, 0 < e.tag →
    1 ≤ e.tag ∧ e.tag ≤ queries.length ∧
    queries[e.tag - 1]? = some e.point ∧
    answers[e.tag - 1]? = some e.ans

private theorem lsagTableQuerySpec_append_query {queries answers : List (List Bool)}
    {tbl : List WordLSAGForkEntry} {count : ℕ}
    (hspec : LSAGTableQuerySpec queries answers tbl count)
    {pt ans : List Bool} (hlen : count + 1 ≤ answers.length)
    (hans : answers[count]? = some ans) :
    LSAGTableQuerySpec (queries ++ [pt]) answers (⟨pt, ans, count + 1⟩ :: tbl) (count + 1) := by
  rcases hspec with ⟨rfl, _, hent⟩
  refine ⟨by simp, hlen, fun e he hpos => ?_⟩
  rcases List.mem_cons.mp he with rfl | heOld
  · refine ⟨by omega, by simp, ?_, ?_⟩
    · dsimp only
      rw [Nat.add_sub_cancel, List.getElem?_append_right (le_refl queries.length),
        Nat.sub_self, List.getElem?_cons_zero]
    · simpa using hans
  · obtain ⟨h1, h2, hq, ha⟩ := hent e heOld hpos
    refine ⟨h1, by simp; omega, ?_, ha⟩
    rw [List.getElem?_append_left (by omega)]
    exact hq

private theorem lsagInsertForkTable_tableSpec {queries answers : List (List Bool)}
    {entries : List (List Bool × List Bool)} {tbl : List WordLSAGForkEntry} {count : ℕ}
    (hspec : LSAGTableQuerySpec queries answers tbl count) :
    LSAGTableQuerySpec queries answers (lsagInsertForkTable entries tbl) count := by
  induction entries generalizing tbl with
  | nil => exact hspec
  | cons kv rest ih =>
    apply ih
    dsimp only [lsagInsertForkEntry]
    split_ifs
    · exact hspec
    · rcases hspec with ⟨hc, hle, hent⟩
      refine ⟨hc, hle, fun e he hpos => ?_⟩
      rcases List.mem_cons.mp he with rfl | heOld
      · cases hpos
      · exact hent e heOld hpos

private theorem lsagForkStep_tableSpec (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (req : Bool × List Bool) (st : WordLSAGForkState)
    {queries : List (List Bool)}
    (hspec : LSAGTableQuerySpec queries banks.answers st.table st.hashCount)
    (hlen : req.1 = true → (st.table.find? (fun e => e.point == req.2)).isNone = true →
      st.hashCount < banks.answers.length) :
    let queries' := if req.1 && (st.table.find? (fun e => e.point == req.2)).isNone
      then queries ++ [req.2] else queries
    LSAGTableQuerySpec queries' banks.answers (F.lsagForkStep ctx banks req st).2.table
      (F.lsagForkStep ctx banks req st).2.hashCount := by
  rcases req with ⟨_ | _, word⟩
  · simp only [lsagForkStep, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact lsagInsertForkTable_tableSpec hspec
    · exact hspec
    · exact hspec
  · simp only [lsagForkStep, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      simpa only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hspec
    | none =>
      have hlen' : st.hashCount < banks.answers.length := hlen rfl (by simp [hlu])
      cases hans : banks.answers[st.hashCount]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hans) (not_le.mpr hlen')
      | some ans =>
        simpa only [Option.isNone_none, Bool.and_true, ↓reduceIte] using
          lsagTableQuerySpec_append_query hspec hlen' hans

/-! ### Typed forking program and exact replay correspondence -/

private def lsagReplayCore (F : DecodablePrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F) (tape : List Bool) :
    OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool) :=
  let pub : WordLSAGPublicInput F := ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩
  let fullIn := encProd encUnary (encWordLSAGPublicInput F) (ctx.secParam, pub)
  if fullIn.length ≤ pubC * (ctx.secParam + 1) ^ pubD then
    machine.runCoins (fun op word => OracleComp.query (op, word))
      (tape.take (c * (fullIn.length + 1) ^ d)) fullIn
  else pure []

private theorem lsagSavedReplay_eq_interpret_lift (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (ctx : WordLSAGForkContext F) (tape : List Bool) :
    F.lsagSavedReplay machine c d pubC pubD (ctx, tape) =
      OracleComp.interpret (fun q => ProbOracleComp.query q)
        (F.lsagReplayCore machine c d pubC pubD ctx tape) := by
  dsimp only [lsagSavedReplay, lsagReplayCore]
  split_ifs with hlen
  · rw [_root_.Turing.MultiTapePTM.interpret_runCoins]
    rfl
  · simp

private theorem isQueryBounded_lsagReplayCore (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (ctx : WordLSAGForkContext F) (tape : List Bool) :
    (F.lsagReplayCore machine c d pubC pubD ctx tape).IsQueryBounded
      (c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ d) := by
  dsimp only [lsagReplayCore]
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  split_ifs with hlen
  · have hb : (machine.runCoins
        (fun op word => OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (op, word))
        (tape.take (c * (fullIn.length + 1) ^ d)) fullIn).IsQueryBounded
        ((tape.take (c * (fullIn.length + 1) ^ d)).length * 1) :=
      machine.isCostBounded_runCoins (spec := fun _ : Bool × List Bool => List Bool)
        (cost := fun _ => 1)
        (fun op word => OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (op, word))
        1 (fun op word => OracleComp.IsCostBounded.query (op, word))
        (tape.take (c * (fullIn.length + 1) ^ d)) fullIn
    have hlenTake : (tape.take (c * (fullIn.length + 1) ^ d)).length * 1 ≤
        c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ d := by
      have h1 : (tape.take (c * (fullIn.length + 1) ^ d)).length ≤
          c * (fullIn.length + 1) ^ d :=
        List.length_take_le (c * (fullIn.length + 1) ^ d) tape
      have h2 := Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left
          (by omega : fullIn.length + 1 ≤ pubC * (ctx.secParam + 1) ^ pubD + 1) d)
      omega
    exact hb.mono hlenTake
  · exact OracleComp.IsCostBounded.pure [] _

private structure LSAGTypedSeed (F : DecodablePrimeOrderGroupFamily)
    (m ringSize Q_adv : ℕ) where
  desc : F.Desc
  beta : ZMod (F.order desc)
  sks : Fin ringSize → ZMod (F.order desc)
  tape : List Bool
  simBanks : Fin Q_adv → WordLSAGSignBank
  kStarGuess : ℕ
  qNextGuess : ℕ

private def lsagTypedSeedCtx (F : DecodablePrimeOrderGroupFamily)
    {m ringSize Q_adv : ℕ} (n maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) : WordLSAGForkContext F :=
  let hWord := F.encode s.desc (s.beta • F.generator s.desc)
  let pkList := List.ofFn fun i : Fin ringSize =>
    F.encode s.desc (s.sks i • F.generator s.desc)
  ⟨n, s.desc, m, hWord, pkList, s.beta.val, maxVerify, s.kStarGuess, s.qNextGuess⟩

private def lsagTypedForkStep (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) :
    StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  fun st =>
  if req.1 then
    match st.table.find? (fun e => e.point == req.2) with
    | some e => pure (e.ans, { st with used := st.used + 1 })
    | none => do
      let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) req.2
      let ans := List.ofFn ansBits
      return (ans, ⟨⟨req.2, ans, st.hashCount + 1⟩ :: st.table,
        st.signedPairs, st.signedHonestKeys, st.simIdx, st.hashCount + 1, st.used + 1⟩)
  else
    let r := decoderWordLSAGSignReq.decode req.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase r.ring r.signerIdx then
      let pk := r.ring.getD r.signerIdx []
      if ctx.pkList.contains pk then
        let bank := simBanks.getD st.used ⟨[], []⟩
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          r.ring r.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take r.ring.length⟩
        pure (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries st.table, (r.ring, r.msg) :: st.signedPairs,
            pk :: st.signedHonestKeys, st.simIdx + 1, st.hashCount, st.used + 1⟩)
      else pure ([], { st with used := st.used + 1 })
    else pure ([], { st with used := st.used + 1 })

private def lsagTypedVerifyStep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGVerifyAcc) (t : ℕ) :
    OracleComp (fun _ : List Bool => BitString m) LSAGVerifyAcc :=
  let x := F.lsagStepPt d hWord fg acc.curC t
  match acc.tbl.find? (fun e => e.point == x) with
  | some e => pure { acc with curC := e.ans.take m }
  | none => do
    let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) x
    let ans := List.ofFn ansBits
    return ⟨ans.take m, ⟨x, ans, acc.count + 1⟩ :: acc.tbl, acc.count + 1⟩

private def lsagTypedVerifyOne (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (st : Bool × List WordLSAGForkEntry × ℕ) (fg : WordLSAGForge) :
    OracleComp (fun _ : List Bool => BitString m) (Bool × List WordLSAGForkEntry × ℕ) :=
  if F.lsagVerifyFormat d m hWord fg.ring fg.sig then do
    let acc ← (List.range fg.ring.length).foldlM
      (F.lsagTypedVerifyStep d m hWord fg) ⟨fg.sig.c0, st.2.1, st.2.2⟩
    return (st.1 && (acc.curC == fg.sig.c0), acc.tbl, acc.count)
  else
    return (false, st.2.1, st.2.2)

private def lsagTypedVerifyList (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    OracleComp (fun _ : List Bool => BitString m) (Bool × List WordLSAGForkEntry × ℕ) :=
  sigs.foldlM (F.lsagTypedVerifyOne d m hWord) (true, tbl, count)

private def lsagTypedForkCore (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m)
      (Bool × ℕ × ℕ × ℕ × WordLSAGForkOut) := do
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  let run ← (OracleComp.interpret
    (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
    (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
    (F.lsagReplayCore machine c dm pubC pubD ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩
  let sel := F.lsagSelectTarget isLink ctx run.1 run.2
  if sel.1 && decide (0 < sel.2.2.ring.length) &&
      decide (lsagTotalVerifyLen sel.2.1 ≤ maxVerify) then
    let ver ← F.lsagTypedVerifyList ctx.desc m ctx.tagBase run.2.table run.2.hashCount sel.2.1
    let wc := F.lsagWalkTags ver.2.1 ctx.desc m ctx.tagBase sel.2.2
    let kStar := lsagArgmaxTag wc.1
    let maxTag := wc.1.getD kStar 0
    let nextIdx := (kStar + 1) % sel.2.2.ring.length
    let qNextTag := wc.1.getD nextIdx 0
    let out : WordLSAGForkOut :=
      ⟨maxTag, sel.2.2.ring.getD nextIdx [], sel.2.2.sig.keyImage,
        sel.2.2.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩
    return (ver.1, kStar, maxTag, qNextTag, out)
  else
    return (false, 0, 0, 0, ⟨0, [], [], [], []⟩)

private def lsagTypedForkProg (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) (Option ℕ × WordLSAGForkOut) := do
  let res ← F.lsagTypedForkCore isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s
  if res.1 && decide (res.2.1 == s.kStarGuess) && decide (0 < res.2.2.1) &&
      decide (0 < res.2.2.2.1) && decide (res.2.2.2.1 - 1 == s.qNextGuess) then
    return (some (res.2.2.1 - 1), res.2.2.2.2)
  else
    return (none, ⟨0, [], [], [], []⟩)

private theorem isCostBounded_foldlM {ι : Type} {spec : OracleSpec ι} {α σ : Type}
    {cost : ι → ℕ} (w : α → ℕ) (f : σ → α → OracleComp spec σ)
    (hf : ∀ s a, OracleComp.IsCostBounded cost (f s a) (w a))
    (xs : List α) (init : σ) :
    OracleComp.IsCostBounded cost (xs.foldlM f init) (xs.map w).sum := by
  induction xs generalizing init with
  | nil => exact .pure init 0
  | cons a rest ih =>
    simpa only [List.foldlM_cons, List.map_cons, List.sum_cons] using
      (hf init a).bind (fun s => ih s)

private theorem isQueryBounded_lsagTypedForkStep (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) (st : WordLSAGForkState) :
    ((F.lsagTypedForkStep ctx simBanks m req).run st).IsQueryBounded 1 := by
  dsimp only [lsagTypedForkStep, StateT.run]
  split_ifs
  · cases st.table.find? (fun e => e.point == req.2) with
    | some _ => exact .pure _ 1
    | none =>
      exact (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString m) req.2).bind
        fun _ => .pure _ 0
  · exact .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

private theorem isQueryBounded_lsagTypedVerifyStep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGVerifyAcc) (t : ℕ) :
    (F.lsagTypedVerifyStep d m hWord fg acc t).IsQueryBounded 1 := by
  dsimp only [lsagTypedVerifyStep]
  cases acc.tbl.find? _ with
  | some _ => exact .pure _ 1
  | none =>
    exact (OracleComp.IsCostBounded.query (spec := fun _ : List Bool => BitString m) _).bind
      fun _ => .pure _ 0

private theorem isQueryBounded_lsagTypedVerifyList (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (tbl : List WordLSAGForkEntry) (count : ℕ) (sigs : List WordLSAGForge) :
    (F.lsagTypedVerifyList d m hWord tbl count sigs).IsQueryBounded (lsagTotalVerifyLen sigs) := by
  rw [lsagTotalVerifyLen_eq_sum]
  refine isCostBounded_foldlM (fun fg => fg.ring.length) _ (fun st fg => ?_) sigs _
  dsimp only [lsagTypedVerifyOne]
  split_ifs
  · have hsum : ((List.range fg.ring.length).map fun _ => 1).sum = fg.ring.length := by simp
    refine (hsum ▸ isCostBounded_foldlM (fun _ => 1) _
      (fun acc t => F.isQueryBounded_lsagTypedVerifyStep d m hWord fg acc t)
      (List.range fg.ring.length) ⟨fg.sig.c0, st.2.1, st.2.2⟩).bind fun acc => .pure _ 0
  · exact .pure _ fg.ring.length

private theorem isQueryBounded_lsagTypedForkProg (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify : ℕ)
    (hadv : c * (pubC * (n + 1) ^ pubD + 1) ^ dm ≤ Q_adv)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify
      s).IsQueryBounded (Q_adv + maxVerify + 1) := by
  unfold lsagTypedForkProg lsagTypedForkCore
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  set handler := F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m
  have hrep : ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        handler (F.lsagReplayCore machine c dm pubC pubD ctx s.tape)).run
      ⟨[], [], [], 0, 0, 0⟩).IsQueryBounded Q_adv :=
    ((F.isQueryBounded_lsagReplayCore machine c dm pubC pubD ctx s.tape).mono hadv).run_interpret
      (fun q st => F.isQueryBounded_lsagTypedForkStep ctx (List.ofFn s.simBanks) m q st)
      ⟨[], [], [], 0, 0, 0⟩
  have hcore : (F.lsagTypedForkCore isLink machine c dm pubC pubD n m ringSize Q_adv
      maxVerify s).IsQueryBounded (Q_adv + maxVerify) := by
    refine hrep.bind fun run => ?_
    dsimp only
    split_ifs with hguard
    · have hle : lsagTotalVerifyLen
          (F.lsagSelectTarget isLink ctx run.1 run.2).2.1 ≤ maxVerify := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        exact hguard.2
      exact ((F.isQueryBounded_lsagTypedVerifyList _ m _ run.2.table run.2.hashCount _).mono
        hle).bind fun _ => .pure _ 0
    · exact .pure _ maxVerify
  refine hcore.bind fun res => ?_
  split_ifs <;> exact .pure _ 1

private def lsagDetRun (F : DecodablePrimeOrderGroupFamily) (ctx : WordLSAGForkContext F)
    (banks : WordLSAGForkBanks) {α : Type} :
    OracleComp (fun _ : Bool × List Bool => List Bool) α → WordLSAGForkState →
      α × WordLSAGForkState
  | .pure a, st => (a, st)
  | .liftBind q cont, st =>
    let res := F.lsagForkStep ctx banks q st
    F.lsagDetRun ctx banks (cont res.1) res.2

private theorem lsagForkRun_eq_pure_lsagDetRun (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkPassInput F) :
    F.lsagForkRun machine c d pubC pubD input =
      pure (F.lsagDetRun input.ctx input.banks
        (F.lsagReplayCore machine c d pubC pubD input.ctx input.coins)
        ⟨[], [], [], 0, 0, 0⟩) := by
  have hgen : ∀ {α : Type} (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α)
      (st : WordLSAGForkState),
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req s => pure (F.lsagForkStep input.ctx input.banks req s)))
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog)).run st =
        pure (F.lsagDetRun input.ctx input.banks prog st) := by
    intro α prog
    induction prog using OracleComp.induction with
    | pure a => intro st; rfl
    | query_bind q cont ih =>
      intro st
      simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
        OracleComp.interpret_query, ProbOracleComp.query, StateT.run_bind]
      rw [OracleComp.sumHandler_inr]
      dsimp only [StateT.run, lsagDetRun]
      rw [pure_bind]
      exact ih (F.lsagForkStep input.ctx input.banks q st).1
        (F.lsagForkStep input.ctx input.banks q st).2
  unfold lsagForkRun
  rw [F.lsagSavedReplay_eq_interpret_lift machine c d pubC pubD input.ctx input.coins]
  exact hgen _ _

private theorem lsagTableQuerySpec_headD_append {m Q_fork : ℕ}
    {ansVec : Fin Q_fork → BitString m} {queries : List (List Bool)}
    {tbl : List WordLSAGForkEntry} {count : ℕ} (pt : List Bool)
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl count)
    (hq : count < Q_fork) :
    ((List.ofFn ansVec).drop queries.length).headD (fun _ => false) =
      ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩ ∧
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))[count]? =
        some (List.ofFn (ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩)) ∧
      LSAGTableQuerySpec (queries ++ [pt])
        (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))
        (⟨pt, List.ofFn (ansVec ⟨queries.length, hspec.1.symm ▸ hq⟩), count + 1⟩ :: tbl)
        (count + 1) := by
  have hlen : queries.length = count := hspec.1.symm
  have hlt : queries.length < Q_fork := hlen ▸ hq
  have hhead : (((List.ofFn ansVec).drop queries.length).headD (fun _ => false)) =
      ansVec ⟨queries.length, hlt⟩ := by
    rw [List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.add_zero, List.getElem?_ofFn, dite_eq_left hlt]
    rfl
  have hans : (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i))[count]? =
      some (List.ofFn (ansVec ⟨queries.length, hlt⟩)) := by
    simp only [List.getElem?_ofFn, hlen, dite_eq_left hq]
  exact ⟨hhead, hans,
    lsagTableQuerySpec_append_query (pt := pt) hspec (by simpa using Nat.succ_le_of_lt hq) hans⟩

private theorem lsagTypedForkStep_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (q : Bool × List Bool) (st : WordLSAGForkState) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.hashCount)
    (hq : st.hashCount < Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨simBanks, answers⟩
    let rw := OracleComp.runWithAnswers defaultAns
      ((F.lsagTypedForkStep ctx simBanks m q).run st) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagForkStep ctx banks q st ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.2.table rw.1.2.hashCount ∧
    rw.1.2.hashCount ≤ st.hashCount + 1 := by
  intro defaultAns answers banks rw
  have hlen : queries.length = st.hashCount := hspec.1.symm
  have hlt : queries.length < Q_fork := hlen ▸ hq
  rcases q with ⟨_ | _, word⟩
  · have hr1 : rw.1 = F.lsagForkStep ctx banks (false, word) st := by
      simp only [rw, lsagTypedForkStep, StateT.run, Bool.false_eq_true, ↓reduceIte, lsagForkStep]
      split_ifs <;> rfl
    have hnil : rw.2 = [] := by
      simp only [rw, lsagTypedForkStep, StateT.run, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    refine ⟨hr1, ?_, ?_⟩
    · rw [hnil, List.append_nil, hr1]
      have hts := F.lsagForkStep_tableSpec ctx banks (false, word) st hspec (fun h => by cases h)
      simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hts
    · rw [hr1]
      simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> dsimp only <;> omega
  · simp only [rw, lsagTypedForkStep, StateT.run, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      have hts := F.lsagForkStep_tableSpec ctx banks (true, word) st hspec
        (fun _ hnone => by simp [hlu] at hnone)
      simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagForkStep, hlu, ↓reduceIte,
        Option.isNone_some, Bool.and_false, Bool.false_eq_true] at hts ⊢
      exact ⟨trivial, hts, Nat.le_succ _⟩
    | none =>
      obtain ⟨hhead, hans, hts⟩ := lsagTableQuerySpec_headD_append word hspec hq
      dsimp only [rw, defaultAns, banks, answers]
      simp only [hlu, OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
        lsagForkStep, ↓reduceIte]
      rw [hhead, hans]
      exact ⟨rfl, hts, le_rfl⟩

private theorem lsagReplayCore_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    {α : Type} (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α)
    (rem : ℕ) (hrem : prog.IsQueryBounded rem)
    (st : WordLSAGForkState) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.table st.hashCount)
    (hq : st.hashCount + rem ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨simBanks, answers⟩
    let rw := OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx simBanks m) prog).run st)
      ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagDetRun ctx banks prog st ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.2.table rw.1.2.hashCount ∧
    rw.1.2.hashCount ≤ st.hashCount + rem := by
  induction hrem generalizing st queries with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, OracleComp.runWithAnswers_pure,
      List.append_nil]
    exact ⟨rfl, hspec, by omega⟩
  | liftBind q cont n hcont ih =>
    intro defaultAns answers banks rw
    have hqPos : st.hashCount < Q_fork := by omega
    obtain ⟨hstep1, hstepSpec, hstepHash⟩ :=
      F.lsagTypedForkStep_runWithAnswers ctx simBanks ansVec q st queries hspec hqPos
    set rwStep := OracleComp.runWithAnswers defaultAns
      ((F.lsagTypedForkStep ctx simBanks m q).run st) ((List.ofFn ansVec).drop queries.length)
    set restProg := (OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep ctx simBanks m) (cont rwStep.1.1)).run rwStep.1.2
    have hrestLen : (queries ++ rwStep.2).length = queries.length + rwStep.2.length :=
      List.length_append
    set rwRest := OracleComp.runWithAnswers defaultAns restProg
      ((List.ofFn ansVec).drop (queries ++ rwStep.2).length)
    have hrwEq : rw = (rwRest.1, rwStep.2 ++ rwRest.2) := by
      dsimp only [rw, rwRest, restProg, rwStep]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query,
        StateT.run_bind, OracleComp.runWithAnswers_bind, List.drop_drop, hrestLen]
    have hspecCnt : rwStep.1.2.hashCount + n ≤ Q_fork := by omega
    obtain ⟨hrest1, hrestSpec, hrestHash⟩ :=
      ih rwStep.1.1 rwStep.1.2 (queries ++ rwStep.2) hstepSpec hspecCnt
    rw [hrwEq]
    refine ⟨?_, ?_, by dsimp only [rwRest, restProg, defaultAns]; omega⟩
    · change rwRest.1 = F.lsagDetRun ctx banks (cont (F.lsagForkStep ctx banks q st).1)
        (F.lsagForkStep ctx banks q st).2
      rw [← hstep1]
      exact hrest1
    · rw [← List.append_assoc]
      exact hrestSpec

private theorem lsagTypedVerifyStep_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (acc : LSAGVerifyAcc) (t : ℕ) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) acc.tbl acc.count)
    (hq : acc.count < Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyStep d m hWord fg acc t) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagVerifyStepDet d m hWord fg answers acc t ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.tbl rw.1.count ∧
    rw.1.count ≤ acc.count + 1 := by
  intro defaultAns answers rw
  have hlen : queries.length = acc.count := hspec.1.symm
  have hlt : queries.length < Q_fork := hlen ▸ hq
  dsimp only [rw, lsagTypedVerifyStep]
  set pt := F.lsagStepPt d hWord fg acc.curC t
  cases hlu : acc.tbl.find? (fun e => e.point == pt) with
  | some e =>
    dsimp only [pt] at hlu
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagVerifyStepDet, hlu,
      Option.elim_some]
    exact ⟨trivial, hspec, by omega⟩
  | none =>
    obtain ⟨hhead, hans, hts⟩ := lsagTableQuerySpec_headD_append pt hspec hq
    dsimp only [pt] at hlu ⊢
    dsimp only [rw, defaultAns, answers]
    simp only [hlu, Option.elim_none, OracleComp.runWithAnswers_query_bind,
      OracleComp.runWithAnswers_pure, lsagVerifyStepDet]
    rw [hhead, hans]
    exact ⟨rfl, hts, le_rfl⟩

private theorem lsagTypedVerifyFold_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (hWord : List Bool) (fg : WordLSAGForge)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (xs : List ℕ) (acc : LSAGVerifyAcc) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) acc.tbl acc.count)
    (hq : acc.count + xs.length ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (xs.foldlM (F.lsagTypedVerifyStep d m hWord fg) acc)
      ((List.ofFn ansVec).drop queries.length)
    rw.1 = xs.foldl (F.lsagVerifyStepDet d m hWord fg answers) acc ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.tbl rw.1.count ∧
    rw.1.count ≤ acc.count + xs.length := by
  induction xs generalizing acc queries with
  | nil =>
    simp only [List.foldlM_nil, OracleComp.runWithAnswers_pure, List.foldl_nil, List.append_nil,
      List.length_nil]
    exact ⟨trivial, hspec, by omega⟩
  | cons k rest ih =>
    intro defaultAns answers rw
    simp only [List.length_cons] at hq
    obtain ⟨hstep1, hstepSpec, hstepCnt⟩ :=
      F.lsagTypedVerifyStep_runWithAnswers d hWord fg ansVec acc k queries hspec (by omega)
    set rwStep := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyStep d m hWord fg acc k) ((List.ofFn ansVec).drop queries.length)
    set rwRest := OracleComp.runWithAnswers defaultAns
      (rest.foldlM (F.lsagTypedVerifyStep d m hWord fg) rwStep.1)
      ((List.ofFn ansVec).drop (queries ++ rwStep.2).length)
    have hrwEq : rw = (rwRest.1, rwStep.2 ++ rwRest.2) := by
      dsimp only [rw, rwRest, rwStep]
      rw [List.foldlM_cons, OracleComp.runWithAnswers_bind, List.drop_drop, List.length_append]
    obtain ⟨hrest1, hrestSpec, hrestCnt⟩ :=
      ih rwStep.1 (queries ++ rwStep.2) hstepSpec (by omega)
    rw [hrwEq]
    refine ⟨?_, ?_, by
      dsimp only [rwRest, defaultAns]
      simp only [List.length_cons]
      omega⟩
    · rw [List.foldl_cons, ← hstep1]; exact hrest1
    · dsimp only [answers] at ⊢; rwa [← List.append_assoc]

private theorem lsagTypedVerifyOne_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (hWord : List Bool) {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (st : Bool × List WordLSAGForkEntry × ℕ) (fg : WordLSAGForge) (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) st.2.1 st.2.2)
    (hq : st.2.2 + fg.ring.length ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyOne d m hWord st fg) ((List.ofFn ansVec).drop queries.length)
    rw.1 = F.lsagVerifyOneDet d m hWord answers st fg ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.2.1 rw.1.2.2 ∧
    rw.1.2.2 ≤ st.2.2 + fg.ring.length := by
  intro defaultAns answers rw
  dsimp only [rw, lsagTypedVerifyOne, lsagVerifyOneDet]
  split_ifs
  · rw [OracleComp.runWithAnswers_bind]
    obtain ⟨hf1, hfSpec, hfCnt⟩ := F.lsagTypedVerifyFold_runWithAnswers d hWord fg ansVec
      (List.range fg.ring.length) ⟨fg.sig.c0, st.2.1, st.2.2⟩ queries hspec
      (by simpa [List.length_range] using hq)
    set rFold := OracleComp.runWithAnswers defaultAns
      ((List.range fg.ring.length).foldlM (F.lsagTypedVerifyStep d m hWord fg)
        ⟨fg.sig.c0, st.2.1, st.2.2⟩)
      ((List.ofFn ansVec).drop queries.length)
    simp only [OracleComp.runWithAnswers_pure, List.append_nil, lsagVerifyOneAcc]
    rw [hf1] at hfSpec hfCnt ⊢
    exact ⟨rfl, hfSpec, by simpa [List.length_range] using hfCnt⟩
  · simp only [OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨trivial, hspec, by omega⟩

private theorem lsagTypedVerifyList_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (hWord : List Bool)
    {m Q_fork : ℕ} (ansVec : Fin Q_fork → BitString m)
    (sigs : List WordLSAGForge) (ok0 : Bool) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    (queries : List (List Bool))
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0)
    (hq : cnt0 + lsagTotalVerifyLen sigs ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let rw := OracleComp.runWithAnswers defaultAns
      (sigs.foldlM (F.lsagTypedVerifyOne d m hWord) (ok0, tbl0, cnt0))
      ((List.ofFn ansVec).drop queries.length)
    rw.1 = sigs.foldl (F.lsagVerifyOneDet d m hWord answers) (ok0, tbl0, cnt0) ∧
    LSAGTableQuerySpec (queries ++ rw.2) answers rw.1.2.1 rw.1.2.2 ∧
    rw.1.2.2 ≤ cnt0 + lsagTotalVerifyLen sigs := by
  induction sigs generalizing ok0 tbl0 cnt0 queries with
  | nil =>
    simp only [List.foldlM_nil, OracleComp.runWithAnswers_pure, List.foldl_nil, List.append_nil,
      lsagTotalVerifyLen]
    exact ⟨trivial, hspec, by omega⟩
  | cons fg rest ih =>
    intro defaultAns answers rw
    have hsum : lsagTotalVerifyLen (fg :: rest) = fg.ring.length + lsagTotalVerifyLen rest := by
      simp [lsagTotalVerifyLen_eq_sum]
    rw [hsum] at hq ⊢
    obtain ⟨h1, hspec1, hcnt1⟩ := F.lsagTypedVerifyOne_runWithAnswers d hWord ansVec
      (ok0, tbl0, cnt0) fg queries hspec (by dsimp only; omega)
    set r1 := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedVerifyOne d m hWord (ok0, tbl0, cnt0) fg)
      ((List.ofFn ansVec).drop queries.length)
    set r2 := OracleComp.runWithAnswers defaultAns
      (rest.foldlM (F.lsagTypedVerifyOne d m hWord) r1.1)
      ((List.ofFn ansVec).drop (queries ++ r1.2).length)
    have hrwEq : rw = (r2.1, r1.2 ++ r2.2) := by
      dsimp only [rw, r2, r1]
      rw [List.foldlM_cons, OracleComp.runWithAnswers_bind, List.drop_drop, List.length_append]
    rcases h1p : r1.1 with ⟨ok1, tbl1, cnt1⟩
    rw [h1p] at h1 hspec1 hcnt1
    dsimp only at hcnt1
    obtain ⟨h2, hspec2, hcnt2⟩ := ih ok1 tbl1 cnt1 (queries ++ r1.2) hspec1 (by omega)
    rw [hrwEq]
    refine ⟨?_, ?_, ?_⟩
    · change r2.1 = _
      dsimp only [answers] at ⊢
      rw [List.foldl_cons, ← h1]
      simpa only [r2, h1p] using h2
    · rw [← List.append_assoc]
      simpa only [r2, h1p] using hspec2
    · change r2.1.2.2 ≤ _
      dsimp only [r2, defaultAns]
      rw [h1p]
      omega

private theorem lsagTypedForkCore_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨List.ofFn s.simBanks, answers⟩
    let detRun := F.lsagDetRun ctx banks
      (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
    let sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedForkCore isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ansVec)
    LSAGTableQuerySpec rw.2 answers
      (if sel.1 && decide (0 < sel.2.2.ring.length) &&
          decide (lsagTotalVerifyLen sel.2.1 ≤ maxVerify)
        then (F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
          detRun.2.table detRun.2.hashCount sel.2.1).2.1
        else detRun.2.table)
      rw.2.length ∧
    rw.2.length ≤ Q_fork ∧
    if sel.1 && decide (0 < sel.2.2.ring.length) &&
        decide (lsagTotalVerifyLen sel.2.1 ≤ maxVerify) then
      let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
        detRun.2.table detRun.2.hashCount sel.2.1
      let wc := F.lsagWalkTags ver.2.1 ctx.desc m ctx.tagBase sel.2.2
      let kStar := lsagArgmaxTag wc.1
      let maxTag := wc.1.getD kStar 0
      let nextIdx := (kStar + 1) % sel.2.2.ring.length
      let qNextTag := wc.1.getD nextIdx 0
      rw.1 = (ver.1, kStar, maxTag, qNextTag,
        ⟨maxTag, sel.2.2.ring.getD nextIdx [], sel.2.2.sig.keyImage,
          sel.2.2.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩) ∧
      ver.2.2 = rw.2.length
    else rw.1 = (false, 0, 0, 0, ⟨0, [], [], [], []⟩) := by
  intro defaultAns ctx answers banks detRun sel rw
  have hspec0 : LSAGTableQuerySpec [] answers [] 0 :=
    ⟨rfl, Nat.zero_le _, fun _ he _ => by cases he⟩
  obtain ⟨hrun1, hrunSpec, hrunCnt⟩ := F.lsagReplayCore_runWithAnswers ctx (List.ofFn s.simBanks)
    ansVec (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) Q_adv hadv
    ⟨[], [], [], 0, 0, 0⟩ [] hspec0 (by simpa using le_trans (Nat.le_add_right _ _) hq)
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hrun1 hrunSpec hrunCnt
  set rwRun := OracleComp.runWithAnswers defaultAns
    ((OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep (F.lsagTypedSeedCtx n maxVerify s) (List.ofFn s.simBanks) m)
      (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n maxVerify s) s.tape)).run
        ⟨[], [], [], 0, 0, 0⟩)
    (List.ofFn ansVec)
  have hrwRunEq : rwRun.1 = detRun := hrun1
  have hrwRunSpec : LSAGTableQuerySpec rwRun.2 answers detRun.2.table detRun.2.hashCount :=
    hrwRunEq ▸ hrunSpec
  have hcntRun : detRun.2.hashCount ≤ Q_adv := hrwRunEq ▸ (by simpa using hrunCnt)
  dsimp only [rw, lsagTypedForkCore]
  rw [OracleComp.runWithAnswers_bind]
  have hrunSwap : OracleComp.runWithAnswers defaultAns
      ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep (F.lsagTypedSeedCtx n maxVerify s) (List.ofFn s.simBanks) m)
        (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n maxVerify s) s.tape)).run
          ⟨[], [], [], 0, 0, 0⟩)
      (List.ofFn ansVec) = rwRun := rfl
  rw [hrunSwap, hrwRunEq]
  split_ifs with hguard
  · have hmv : lsagTotalVerifyLen sel.2.1 ≤ maxVerify := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard; exact hguard.2
    obtain ⟨hver1, hverSpec, hverCnt⟩ := F.lsagTypedVerifyList_runWithAnswers
      (F.lsagTypedSeedCtx n maxVerify s).desc (F.lsagTypedSeedCtx n maxVerify s).tagBase
      ansVec sel.2.1 true detRun.2.table detRun.2.hashCount rwRun.2 hrwRunSpec (by omega)
    dsimp only [lsagTypedVerifyList]
    rw [OracleComp.runWithAnswers_bind, OracleComp.runWithAnswers_pure, List.append_nil, hver1]
    rw [hver1] at hverSpec hverCnt
    refine ⟨?_, ?_, rfl, hverSpec.1⟩
    · simpa only [lsagVerifyListDet, defaultAns, answers, sel, ctx, ← List.length_append,
        hverSpec.1] using hverSpec
    · rw [← hverSpec.1]; omega
  · rw [OracleComp.runWithAnswers_pure, List.append_nil, ← hrwRunSpec.1]
    exact ⟨hrwRunSpec, by omega, rfl⟩

private theorem lsagSelectTarget_link_spec (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (rawOut : List Bool) (st : WordLSAGForkState)
    (hsel : (F.lsagSelectTarget true ctx rawOut st).1 = true) :
    let out := decoderWordLSAGLinkOut.decode rawOut
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    ∃ tfg ∈ out.sigs,
      out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) = some tfg ∧
      (F.lsagSelectTarget true ctx rawOut st).2 = (out.sigs, tfg) ∧
      knownKI.contains tfg.sig.keyImage = false ∧
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys = true ∧
      ∀ fg ∈ out.sigs, ∀ pk ∈ fg.ring,
        pk ∈ ctx.pkList ∨ ∃ skWord, (pk, skWord) ∈ out.corruptKeys := by
  dsimp only [lsagSelectTarget] at hsel ⊢
  simp only [↓reduceIte] at hsel
  set out := decoderWordLSAGLinkOut.decode rawOut
  set knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
    (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
  have hselAnd : (rawOut == encWordLSAGLinkOut out &&
      F.lsagValidCorruptPairs ctx.desc out.corruptKeys &&
      out.sigs.all (fun fg => fg.ring.all fun pk =>
        ctx.pkList.contains pk || (out.corruptKeys.map Prod.fst).contains pk) &&
      (out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage)).elim false (fun _ => true)) =
      true := hsel
  simp only [Bool.and_eq_true] at hselAnd
  cases hopt : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) with
  | none =>
    have h4 := hselAnd.2
    simp only [hopt, Option.elim_none, Bool.false_eq_true] at h4
  | some tfg =>
    refine ⟨tfg, List.mem_of_find?_eq_some hopt, rfl, rfl, ?_, hselAnd.1.1.2, ?_⟩
    · simpa [Bool.not_eq_true'] using List.find?_some hopt
    · intro fg hfg pk hpk
      have hall := List.all_eq_true.mp (List.all_eq_true.mp hselAnd.1.2 fg hfg) pk hpk
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at hall
      rcases hall with h1 | ⟨⟨p, sk⟩, hmem, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨sk, hmem⟩

private theorem lsagSelectTarget_mem (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ctx : WordLSAGForkContext F) (rawOut : List Bool)
    (st : WordLSAGForkState) (hsel : (F.lsagSelectTarget isLink ctx rawOut st).1 = true) :
    (F.lsagSelectTarget isLink ctx rawOut st).2.2 ∈
      (F.lsagSelectTarget isLink ctx rawOut st).2.1 := by
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_singleton_self _
  · obtain ⟨tfg, hmem, _, hpair, _⟩ := F.lsagSelectTarget_link_spec ctx rawOut st hsel
    rw [hpair]
    exact hmem

private theorem lsag_fork_detRun_hashCnt_le (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hle : Q_adv ≤ Q_fork) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    (F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩
      (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩).2.hashCount ≤
      Q_adv := by
  obtain ⟨hrun1, _, hrunCnt⟩ := F.lsagReplayCore_runWithAnswers (F.lsagTypedSeedCtx n maxVerify s)
    (List.ofFn s.simBanks) ans _ Q_adv hadv ⟨[], [], [], 0, 0, 0⟩ []
    ⟨rfl, Nat.zero_le _, fun _ h _ => by cases h⟩ (by simpa using hle)
  simp only [List.length_nil, List.drop_zero] at hrun1 hrunCnt
  rw [hrun1] at hrunCnt
  simpa using hrunCnt

private theorem lsagTypedForkProg_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork) :
    let defaultAns : BitString m := fun _ => false
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let banks : WordLSAGForkBanks := ⟨List.ofFn s.simBanks, answers⟩
    let detRun := F.lsagDetRun ctx banks
      (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
    let rw := OracleComp.runWithAnswers defaultAns
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ansVec)
    (∀ j, rw.1.1 = some j →
      j < rw.2.length ∧ rw.2.length ≤ Q_fork ∧
      let sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
      let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
        detRun.2.table detRun.2.hashCount sel.2.1
      let wc := F.lsagWalkTags ver.2.1 ctx.desc m ctx.tagBase sel.2.2
      let kStar := lsagArgmaxTag wc.1
      let maxTag := wc.1.getD kStar 0
      let nextIdx := (kStar + 1) % sel.2.2.ring.length
      let qNextTag := wc.1.getD nextIdx 0
      sel.1 = true ∧ 0 < sel.2.2.ring.length ∧ lsagTotalVerifyLen sel.2.1 ≤ maxVerify ∧
      ver.1 = true ∧ kStar = s.kStarGuess ∧ maxTag = j + 1 ∧
      0 < qNextTag ∧ qNextTag - 1 = s.qNextGuess ∧ qNextTag ≤ j + 1 ∧
      LSAGTableQuerySpec rw.2 answers ver.2.1 ver.2.2 ∧ ver.2.2 = rw.2.length ∧
      rw.1.2 = ⟨j + 1, sel.2.2.ring.getD nextIdx [], sel.2.2.sig.keyImage,
        sel.2.2.sig.resp.getD nextIdx [], wc.2.getD nextIdx []⟩) ∧
    (rw.1.1 = none → rw.1.2 = ⟨0, [], [], [], []⟩) := by
  intro defaultAns ctx answers banks detRun rw
  have hcore := F.lsagTypedForkCore_runWithAnswers isLink machine c dm pubC pubD n m ringSize
    Q_adv maxVerify Q_fork s ansVec hadv hq
  dsimp only at hcore
  rcases hcore with ⟨hspec, hlenLe, hbody⟩
  dsimp only [rw, lsagTypedForkProg]
  rw [OracleComp.runWithAnswers_bind]
  split_ifs at hbody with hguard
  · rcases hbody with ⟨hrwCore1, hverCnt⟩
    have hcntRun : detRun.2.hashCount ≤ Q_adv := F.lsag_fork_detRun_hashCnt_le machine c dm pubC
      pubD n m ringSize Q_adv Q_fork maxVerify s ansVec hadv (by omega)
    have hcntRun' : detRun.2.hashCount ≤ Q_adv := hcntRun
    rw [hrwCore1]
    set sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
    set ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers
      detRun.2.table detRun.2.hashCount sel.2.1
    set wc := F.lsagWalkTags ver.2.1 ctx.desc m ctx.tagBase sel.2.2
    have hguardEq : (if sel.1 && decide (0 < sel.2.2.ring.length) &&
        decide (lsagTotalVerifyLen sel.2.1 ≤ maxVerify) then ver.2.1 else detRun.2.table) =
        ver.2.1 := by simp only [hguard, ↓reduceIte]
    rw [hguardEq] at hspec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    split_ifs with hcond
    · rw [OracleComp.runWithAnswers_pure, List.append_nil]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      dsimp only
      refine ⟨fun j hj => ?_, fun hnone => by cases hnone⟩
      obtain rfl := Option.some.inj hj
      have hmem := F.lsagVerifyListDet_mem_spec ctx.desc m ctx.tagBase answers
        sel.2.1 detRun.2.table detRun.2.hashCount
        (by simp only [answers, List.length_ofFn]; omega)
        hcond.1.1.1.1 (F.lsagSelectTarget_mem isLink ctx detRun.1 detRun.2 hguard.1.1)
      have hwcLen : wc.1.length = sel.2.2.ring.length := hmem.2.1
      have hklt : lsagArgmaxTag wc.1 < wc.1.length :=
        lsagArgmaxTag_lt (by rw [hwcLen]; exact hguard.1.2)
      obtain ⟨eMax, heMaxF, heMaxTag, _⟩ := hmem.2.2.2 (lsagArgmaxTag wc.1) (hwcLen ▸ hklt)
      have hmaxLe : wc.1.getD (lsagArgmaxTag wc.1) 0 ≤ ver.2.2 := by
        rw [hverCnt, heMaxTag]
        exact (hspec.2.2 eMax (List.mem_of_find?_eq_some heMaxF)
          (heMaxTag ▸ hcond.1.1.2)).2.1
      have hqnLe : wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) 0 ≤
          wc.1.getD (lsagArgmaxTag wc.1) 0 :=
        lsagArgmaxTag_getD_ge _ (by rw [hwcLen]; exact Nat.mod_lt _ hguard.1.2)
      have hlenRw : (OracleComp.runWithAnswers defaultAns
          (F.lsagTypedForkCore isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
          (List.ofFn ansVec)).2.length = ver.2.2 := hverCnt.symm
      rw [← hverCnt] at hspec
      refine ⟨by omega, hlenLe, hguard.1.1, hguard.1.2, hguard.2, hcond.1.1.1.1,
        hcond.1.1.1.2, by omega, hcond.1.2, hcond.2, by omega, hspec, hverCnt, ?_⟩
      simp only [WordLSAGForkOut.mk.injEq, and_true]
      exact (Nat.sub_add_cancel hcond.1.1.2).symm
    · rw [OracleComp.runWithAnswers_pure, List.append_nil]
      exact ⟨(fun j hj => by cases hj), fun _ => rfl⟩
  · rw [hbody]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [OracleComp.runWithAnswers_pure, List.append_nil]
    exact ⟨(fun j hj => by cases hj), fun _ => rfl⟩

private def LSAGZeroTagInv (F : DecodablePrimeOrderGroupFamily) (ctx : WordLSAGForkContext F)
    (st : WordLSAGForkState) : Prop :=
  ∀ e ∈ st.table, e.tag = 0 →
    ∃ ring msg pk lhs rhs,
      (ring, msg) ∈ st.signedPairs ∧ pk ∈ st.signedHonestKeys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs

private theorem lsagInsertForkTable_zeroTagInv (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (entries : List (List Bool × List Bool))
    (tbl : List WordLSAGForkEntry) (pairs : List (List (List Bool) × List Bool))
    (keys : List (List Bool))
    (hold : ∀ e ∈ tbl, e.tag = 0 →
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs)
    (hnew : ∀ kv ∈ entries,
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      kv.1 = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs) :
    ∀ e ∈ lsagInsertForkTable entries tbl, e.tag = 0 →
      ∃ ring msg pk lhs rhs, (ring, msg) ∈ pairs ∧ pk ∈ keys ∧
      e.point = lsagHashPointWord ring (F.smul (ctx.desc, ctx.beta, pk)) msg lhs rhs := by
  induction entries generalizing tbl with
  | nil => exact hold
  | cons kv rest ih =>
    apply ih
    · intro e he hz
      dsimp only [lsagInsertForkEntry] at he
      split_ifs at he
      · exact hold e he hz
      · rcases List.mem_cons.mp he with rfl | heOld
        · exact hnew kv List.mem_cons_self
        · exact hold e heOld hz
    · exact fun x hx => hnew x (List.mem_cons_of_mem _ hx)

private theorem lsagForkStep_zeroTagInv (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (q : Bool × List Bool) {st : WordLSAGForkState}
    (hinv : F.LSAGZeroTagInv ctx st) :
    F.LSAGZeroTagInv ctx (F.lsagForkStep ctx banks q st).2 := by
  rcases q with ⟨_ | _, word⟩
  · simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · refine F.lsagInsertForkTable_zeroTagInv ctx _ _ _ _ ?_ ?_
      · intro e he hz
        obtain ⟨r, m, p, l, rh, hr, hp, hpt⟩ := hinv e he hz
        exact ⟨r, m, p, l, rh, List.mem_cons_of_mem _ hr, List.mem_cons_of_mem _ hp, hpt⟩
      · intro kv hkv
        dsimp only [lsagIdealEntries] at hkv
        rw [List.mem_map] at hkv
        rcases hkv with ⟨t, _, rfl⟩
        exact ⟨_, _, _, _, _, List.mem_cons_self, List.mem_cons_self, rfl⟩
    · simpa only [LSAGZeroTagInv] using hinv
    · simpa only [LSAGZeroTagInv] using hinv
  · simp only [lsagForkStep, ↓reduceIte]
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some _ => simpa only [LSAGZeroTagInv] using hinv
    | none =>
      cases banks.answers[st.hashCount]? with
      | none => simpa only [LSAGZeroTagInv] using hinv
      | some ans =>
        intro e he hz
        rcases List.mem_cons.mp he with rfl | heOld
        · simp at hz
        · exact hinv e heOld hz

private theorem lsagDetRun_zeroTagInv (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) {α : Type}
    (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : WordLSAGForkState)
    (hinv : F.LSAGZeroTagInv ctx st) :
    F.LSAGZeroTagInv ctx (F.lsagDetRun ctx banks prog st).2 := by
  induction prog generalizing st with
  | pure a => exact hinv
  | liftBind q cont ih => exact ih _ _ (F.lsagForkStep_zeroTagInv ctx banks q hinv)

private theorem lsagVerifyStepDet_zeroTag_mem (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (fg : WordLSAGForge) (acc : LSAGVerifyAcc) (t : ℕ)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyStepDet d m hWord fg answers acc t).tbl) (hz : e.tag = 0) :
    e ∈ acc.tbl := by
  dsimp only [lsagVerifyStepDet] at he
  cases hlu : acc.tbl.find? (fun y => y.point == F.lsagStepPt d hWord fg acc.curC t) with
  | some _ => simpa only [hlu, Option.elim_some] using he
  | none =>
    cases hans : answers[acc.count]? with
    | none => simpa only [hlu, hans, Option.elim_none] using he
    | some _ =>
      simp only [hlu, hans, Option.elim_none, Option.elim_some, List.mem_cons] at he
      rcases he with rfl | heOld
      · simp at hz
      · exact heOld

private theorem lsagVerifyListDet_zeroTag_mem (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (answers : List (List Bool))
    (sigs : List WordLSAGForge) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyListDet d m hWord answers tbl0 cnt0 sigs).2.1) (hz : e.tag = 0) :
    e ∈ tbl0 := by
  have hfold : ∀ (xs : List WordLSAGForge) (st : Bool × List WordLSAGForkEntry × ℕ),
      e ∈ (xs.foldl (F.lsagVerifyOneDet d m hWord answers) st).2.1 → e ∈ st.2.1 := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons fg rest ih =>
      intro st h
      have h1 := ih _ h
      dsimp only [lsagVerifyOneDet] at h1
      split_ifs at h1
      · suffices ∀ (ys : List ℕ) (a : LSAGVerifyAcc),
            e ∈ (ys.foldl (F.lsagVerifyStepDet d m hWord fg answers) a).tbl → e ∈ a.tbl from
          this (List.range fg.ring.length) ⟨fg.sig.c0, st.2.1, st.2.2⟩ h1
        intro ys
        induction ys with
        | nil => intro a ha; exact ha
        | cons k ks ihk =>
          intro a ha
          exact F.lsagVerifyStepDet_zeroTag_mem d m hWord answers fg a k (ihk _ ha) hz
      · exact h1
  exact hfold sigs (true, tbl0, cnt0) he

private theorem lsag_entry_tag_pos_of_sel (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ctx : WordLSAGForkContext F) (rawOut : List Bool)
    (st : WordLSAGForkState) (hinv : F.LSAGZeroTagInv ctx st)
    (answers : List (List Bool))
    (hsel : (F.lsagSelectTarget isLink ctx rawOut st).1 = true)
    {e : WordLSAGForkEntry}
    (he : e ∈ (F.lsagVerifyListDet ctx.desc ctx.chalBits ctx.tagBase answers
      st.table st.hashCount (F.lsagSelectTarget isLink ctx rawOut st).2.1).2.1)
    {curC : List Bool} {t : ℕ}
    (hpt : e.point = F.lsagStepPt ctx.desc ctx.tagBase
      (F.lsagSelectTarget isLink ctx rawOut st).2.2 curC t) :
    0 < e.tag := by
  by_contra hnpos
  have hz : e.tag = 0 := Nat.eq_zero_of_not_pos hnpos
  have heSt : e ∈ st.table := F.lsagVerifyListDet_zeroTag_mem ctx.desc ctx.chalBits ctx.tagBase
    answers _ st.table st.hashCount he hz
  obtain ⟨reqRing, reqMsg, reqPk, lhs, rhs, hpair, hpk, heq⟩ := hinv e heSt hz
  rw [hpt, lsagStepPt, lsagHashPointWord, lsagHashPointWord] at heq
  have hinj := encWordLSAGHashQuery.injective heq
  have hringEq : (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring = reqRing :=
    congrArg WordLSAGHashQuery.ring hinj
  have hkiEq : (F.lsagSelectTarget isLink ctx rawOut st).2.2.sig.keyImage =
      F.smul (ctx.desc, ctx.beta, reqPk) :=
    congrArg WordLSAGHashQuery.keyImage hinj
  have hmsgEq : (F.lsagSelectTarget isLink ctx rawOut st).2.2.msg = reqMsg :=
    congrArg WordLSAGHashQuery.msg hinj
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte] at hringEq hmsgEq
    simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hsel
    have hmem : st.signedPairs.contains (reqRing, reqMsg) = true :=
      List.contains_iff_mem.mpr hpair
    rw [hringEq, hmsgEq, hmem] at hsel
    exact Bool.false_ne_true hsel.2.symm
  · obtain ⟨tfg, _, _, hpair2, hnot, _⟩ := F.lsagSelectTarget_link_spec ctx rawOut st hsel
    have hselTfg : (F.lsagSelectTarget true ctx rawOut st).2.2 = tfg := congrArg Prod.snd hpair2
    have hmemKi : F.smul (ctx.desc, ctx.beta, reqPk) ∈
        ((decoderWordLSAGLinkOut.decode rawOut).corruptKeys.map fun p =>
          F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
        (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨reqPk, hpk, rfl⟩)
    rw [hselTfg] at hkiEq
    rw [hkiEq] at hnot
    rw [List.contains_iff_mem.mpr hmemKi] at hnot
    exact Bool.false_ne_true hnot.symm

private theorem lsagStepCommitWord_eq_encode (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (h pkElem IElem : F.Carrier d) (sWord cWord : List Bool) :
    F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) sWord cWord =
      (F.encode d ((ofBits sWord : ZMod (F.order d)) • F.generator d +
        (ofBits cWord : ZMod (F.order d)) • pkElem),
       F.encode d ((ofBits sWord : ZMod (F.order d)) • h +
        (ofBits cWord : ZMod (F.order d)) • IElem)) := by
  simp only [lsagStepCommitWord, F.smul_encode, F.add_encode]

private theorem lsag_extractNat_from_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (h pkElem IElem : F.Carrier d)
    (c1 c2 s1 s2 : List Bool) (hc1 : c1.length = m) (hc2 : c2.length = m) (hne : c1 ≠ c2)
    (heq : F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) s1 c1 =
      F.lsagStepCommitWord d (F.encode d h) (F.encode d IElem) (F.encode d pkElem) s2 c2) :
    let skExt := PrimeOrderGroupFamily.extractNat (F.order d)
      (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1)
    (skExt : ZMod (F.order d)) • F.generator d = pkElem ∧
      (skExt : ZMod (F.order d)) • h = IElem := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hlt1 : ofBits c1 < F.order d :=
    lt_of_lt_of_le (hc1 ▸ _root_.Turing.MultiTapeTM.ofBits_lt_two_pow c1) hm
  have hlt2 : ofBits c2 < F.order d :=
    lt_of_lt_of_le (hc2 ▸ _root_.Turing.MultiTapeTM.ofBits_lt_two_pow c2) hm
  have hneNat : ofBits c1 ≠ ofBits c2 := fun h =>
    hne (_root_.Turing.MultiTapeTM.ofBits_injective_of_length_eq (hc1.trans hc2.symm) h)
  have hcZ : ((ofBits c1 : ℕ) : ZMod (F.order d)) ≠ ((ofBits c2 : ℕ) : ZMod (F.order d)) := by
    intro hcast
    apply hneNat
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  rw [F.lsagStepCommitWord_eq_encode, F.lsagStepCommitWord_eq_encode] at heq
  have h1 := F.encode_injective d (Prod.mk.inj heq).1
  have h2 := F.encode_injective d (Prod.mk.inj heq).2
  have hextract : ∀ {A B : F.Carrier d},
      (ofBits s1 : ZMod (F.order d)) • A + (ofBits c1 : ZMod (F.order d)) • B =
        (ofBits s2 : ZMod (F.order d)) • A + (ofBits c2 : ZMod (F.order d)) • B →
      (PrimeOrderGroupFamily.extractNat (F.order d)
        (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order d)) • A = B := by
    intro A B hAB
    have hdiff : ((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d))) • B =
        ((ofBits s2 : ZMod (F.order d)) - (ofBits s1 : ZMod (F.order d))) • A := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add,
        add_comm ((ofBits c1 : ZMod (F.order d)) • B) _]
      exact hAB
    calc (PrimeOrderGroupFamily.extractNat (F.order d)
          (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order d)) • A
        = (((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d)))⁻¹ *
            ((ofBits s2 : ZMod (F.order d)) - (ofBits s1 : ZMod (F.order d)))) • A := by
          rw [PrimeOrderGroupFamily.extractNat_cast hcZ]
      _ = ((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d)))⁻¹ •
            (((ofBits c1 : ZMod (F.order d)) - (ofBits c2 : ZMod (F.order d))) • B) := by
          rw [mul_smul, hdiff]
      _ = B := by
          rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcZ), one_smul]
  exact ⟨hextract h1, hextract h2⟩

private theorem lsag_pkTarget_mem_pkList_of_sel (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ctx : WordLSAGForkContext F) (rawOut : List Bool)
    (st : WordLSAGForkState) (hsel : (F.lsagSelectTarget isLink ctx rawOut st).1 = true)
    (htb : ctx.tagBase = F.encode ctx.desc (ctx.beta • F.generator ctx.desc))
    {nextIdx : ℕ} (hnext : nextIdx < (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring.length)
    {skExt : ℕ}
    (hpkEq : F.encode ctx.desc ((skExt : ZMod (F.order ctx.desc)) • F.generator ctx.desc) =
      (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring.getD nextIdx [])
    (hkiEq : F.encode ctx.desc
        ((skExt : ZMod (F.order ctx.desc)) • (ctx.beta • F.generator ctx.desc)) =
      (F.lsagSelectTarget isLink ctx rawOut st).2.2.sig.keyImage) :
    (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring.getD nextIdx [] ∈ ctx.pkList := by
  have hget : (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring.getD nextIdx [] ∈
      (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext]
    exact List.getElem_mem hnext
  cases isLink
  · simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem] at hsel
    exact hsel.1.2 _ hget
  · obtain ⟨tfg, htfgMem, _, hpair2, hnot, hvalidPairs, hrings⟩ :=
      F.lsagSelectTarget_link_spec ctx rawOut st hsel
    have hselTfg : (F.lsagSelectTarget true ctx rawOut st).2.2 = tfg := congrArg Prod.snd hpair2
    rcases hrings tfg htfgMem _ (hselTfg ▸ hget) with hpkList | ⟨skWord, hpairMem⟩
    · exact hselTfg ▸ hpkList
    · have hvalid := List.all_eq_true.mp hvalidPairs (tfg.ring.getD nextIdx [], skWord) hpairMem
      simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
      have hpkSM := hvalid.2
      have hpkTfg := hpkEq.symm
      rw [hselTfg] at hpkTfg
      rw [F.smul_encode] at hpkSM
      rw [hpkTfg] at hpkSM
      have hskEq := F.smul_generator_injective ctx.desc (F.encode_injective ctx.desc hpkSM)
      have hkiIn : tfg.sig.keyImage ∈
          ((decoderWordLSAGLinkOut.decode rawOut).corruptKeys.map fun p =>
            F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
          (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)) := by
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨(tfg.ring.getD nextIdx [], skWord), hpairMem, ?_⟩)
        have hkiTfg := hkiEq
        rw [hselTfg] at hkiTfg
        rw [htb, F.smul_encode, ← hskEq, hkiTfg]
      rw [List.contains_iff_mem.mpr hkiIn] at hnot
      exact absurd hnot.symm Bool.false_ne_true

private theorem lsag_fork_cNext_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) {m Q_fork : ℕ} (hWord : List Bool) (ansVec : Fin Q_fork → BitString m)
    (tbl0 verTbl : List WordLSAGForkEntry) (cnt0 verCnt : ℕ) (sigs : List WordLSAGForge)
    (fg : WordLSAGForge) (queries : List (List Bool)) (j : Fin Q_fork)
    (hspec : LSAGTableQuerySpec queries
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) verTbl verCnt)
    (hverOk : (F.lsagVerifyListDet d m hWord
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0 sigs).1 = true)
    (hverTbl : (F.lsagVerifyListDet d m hWord
      (List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)) tbl0 cnt0 sigs).2.1 = verTbl)
    (_hverCnt : verCnt = queries.length)
    (hfg : fg ∈ sigs) (hlen : cnt0 + lsagTotalVerifyLen sigs ≤ Q_fork)
    (hpos : 0 < fg.ring.length)
    (hmax : ((F.lsagWalkTags verTbl d m hWord fg).1.getD
      (lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1) 0) = j.val + 1) :
    (F.lsagWalkTags verTbl d m hWord fg).2.getD
      ((lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1 + 1) % fg.ring.length) [] =
      List.ofFn (ansVec j) := by
  have hmem := F.lsagVerifyListDet_mem_spec d m hWord _ sigs tbl0 cnt0
    (by simpa [List.length_ofFn] using hlen) hverOk hfg
  simp only [hverTbl] at hmem
  have hklt : lsagArgmaxTag (F.lsagWalkTags verTbl d m hWord fg).1 < fg.ring.length :=
    hmem.2.1 ▸ lsagArgmaxTag_lt (by simpa [hmem.2.1] using hpos)
  obtain ⟨eMax, heMaxF, heMaxTag, heMaxNext⟩ := hmem.2.2.2 _ hklt
  have htagPos : 0 < eMax.tag := by rw [← heMaxTag, hmax]; exact Nat.succ_pos _
  have hans := (hspec.2.2 eMax (List.mem_of_find?_eq_some heMaxF) htagPos).2.2.2
  have heqTag : eMax.tag - 1 = j.val := by rw [← heMaxTag, hmax, Nat.add_sub_cancel]
  rw [heqTag, List.getElem?_ofFn, dite_eq_left j.isLt] at hans
  rw [← Option.some.inj hans] at heMaxNext
  rw [heMaxNext, List.take_of_length_le (by simp)]

private theorem lsag_fork_pt_of_run (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans : Fin Q_fork → BitString m)
    (j : Fin Q_fork)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hout : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ans)).1.1 = some j.val) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let det := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩
      (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
    let sel := F.lsagSelectTarget isLink ctx det.1 det.2
    let ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase (List.ofFn fun i => List.ofFn (ans i))
      det.2.table det.2.hashCount sel.2.1
    let wc := F.lsagWalkTags ver.2.1 ctx.desc m ctx.tagBase sel.2.2
    let nextIdx := (s.kStarGuess + 1) % sel.2.2.ring.length
    ∃ e : WordLSAGForkEntry,
      sel.1 = true ∧ 0 < sel.2.2.ring.length ∧
      F.lsagVerifyFormat ctx.desc m ctx.tagBase sel.2.2.ring sel.2.2.sig = true ∧
      wc.2.getD nextIdx [] = List.ofFn (ans j) ∧
      e.point = F.lsagStepPt ctx.desc ctx.tagBase sel.2.2 (List.ofFn (ans j)) nextIdx ∧
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
        (List.ofFn ans)).2[s.qNextGuess]? = some e.point := by
  have hp := (F.lsagTypedForkProg_runWithAnswers isLink machine c dm pubC pubD n m ringSize
    Q_adv maxVerify Q_fork s ans hadv hq).1 j.val hout
  rcases hp with ⟨_, hlen, hsel, hringPos, hmv, hverOk, hk, hmax, hqnPos, hqnG, _, hspec,
    hverCnt, _⟩
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  set det := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩
    (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
  set sel := F.lsagSelectTarget isLink ctx det.1 det.2
  set ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase _ det.2.table det.2.hashCount sel.2.1
  have hcnt : det.2.hashCount ≤ Q_adv := F.lsag_fork_detRun_hashCnt_le machine c dm pubC pubD
    n m ringSize Q_adv Q_fork maxVerify s ans hadv (by omega)
  have hm := F.lsagVerifyListDet_mem_spec ctx.desc m ctx.tagBase _ sel.2.1 det.2.table
    det.2.hashCount (by simp [List.length_ofFn]; omega) hverOk
    (F.lsagSelectTarget_mem _ _ _ _ hsel)
  have hc := F.lsag_fork_cNext_eq ctx.desc ctx.tagBase ans det.2.table ver.2.1 det.2.hashCount
    ver.2.2 sel.2.1 sel.2.2 _ j hspec hverOk rfl hverCnt
    (F.lsagSelectTarget_mem _ _ _ _ hsel) (by omega) hringPos hmax
  dsimp only [ver, sel, det] at hc hk hqnPos hqnG
  rw [hk] at hc hqnPos hqnG
  obtain ⟨e, heF, heTag, _⟩ := hm.2.2.2 ((s.kStarGuess + 1) % sel.2.2.ring.length)
    (Nat.mod_lt _ hringPos)
  have hqIdx := (hspec.2.2 e (List.mem_of_find?_eq_some heF) (heTag ▸ hqnPos)).2.2.1
  rw [← heTag, hqnG] at hqIdx
  have hfind := List.find?_some heF
  simp only [beq_iff_eq] at hfind
  refine ⟨e, hsel, hringPos, hm.1, hc, ?_, hqIdx⟩
  rw [hfind]; dsimp only [ver, sel, det]; rw [hc]

private theorem lsag_fork_pt_eq_of_take (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hout1 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ans1)).1.1 = some j.val)
    (hout2 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ans2)).1.1 = some j.val)
    (htake : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ans1)).2.take (j.val + 1) =
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
        (List.ofFn ans2)).2.take (j.val + 1)) :
    let ctx := F.lsagTypedSeedCtx n maxVerify s
    let prog := F.lsagReplayCore machine c dm pubC pubD ctx s.tape
    let det1 := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans1 i)⟩
      prog ⟨[], [], [], 0, 0, 0⟩
    let det2 := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans2 i)⟩
      prog ⟨[], [], [], 0, 0, 0⟩
    let fg1 := (F.lsagSelectTarget isLink ctx det1.1 det1.2).2.2
    let fg2 := (F.lsagSelectTarget isLink ctx det2.1 det2.2).2.2
    let kStar := s.kStarGuess
    let nextIdx1 := (kStar + 1) % fg1.ring.length
    let nextIdx2 := (kStar + 1) % fg2.ring.length
    fg1.ring = fg2.ring ∧ fg1.sig.keyImage = fg2.sig.keyImage ∧ fg1.msg = fg2.msg ∧
      F.lsagStepCommitWord ctx.desc ctx.tagBase fg1.sig.keyImage (fg1.ring.getD nextIdx1 [])
        (fg1.sig.resp.getD nextIdx1 []) (List.ofFn (ans1 j)) =
      F.lsagStepCommitWord ctx.desc ctx.tagBase fg2.sig.keyImage (fg2.ring.getD nextIdx2 [])
        (fg2.sig.resp.getD nextIdx2 []) (List.ofFn (ans2 j)) := by
  have hp1 := (F.lsagTypedForkProg_runWithAnswers isLink machine c dm pubC pubD n m ringSize
    Q_adv maxVerify Q_fork s ans1 hadv hq).1 j.val hout1
  have hqnLe1 := hp1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨e1, _, _, _, _, hePt1, hq1⟩ := F.lsag_fork_pt_of_run isLink machine c dm pubC pubD n m
    ringSize Q_adv maxVerify Q_fork s ans1 j hadv hq hout1
  obtain ⟨e2, _, _, _, _, hePt2, hq2⟩ := F.lsag_fork_pt_of_run isLink machine c dm pubC pubD n m
    ringSize Q_adv maxVerify Q_fork s ans2 j hadv hq hout2
  have hltTake : s.qNextGuess < j.val + 1 := by omega
  have hptEq : e1.point = e2.point := by
    rw [← List.getElem?_take_of_lt (l := _) hltTake, htake,
      List.getElem?_take_of_lt (l := _) hltTake] at hq1
    exact Option.some.inj (hq1.symm.trans hq2)
  rw [hePt1, hePt2, lsagStepPt, lsagStepPt, lsagHashPointWord, lsagHashPointWord] at hptEq
  have hinj := encWordLSAGHashQuery.injective hptEq
  exact ⟨congrArg WordLSAGHashQuery.ring hinj, congrArg WordLSAGHashQuery.keyImage hinj,
    congrArg WordLSAGHashQuery.msg hinj,
    Prod.ext (congrArg WordLSAGHashQuery.lhs hinj) (congrArg WordLSAGHashQuery.rhs hinj)⟩

private theorem lsag_fork_witness_extract (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {m ringSize Q_adv : ℕ}
    (s : LSAGTypedSeed F m ringSize Q_adv) {n maxVerify : ℕ}
    (hmOrd : 2 ^ m ≤ F.order s.desc) (rawOut : List Bool) (st : WordLSAGForkState)
    (hsel : (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).1 = true)
    (hfmt : F.lsagVerifyFormat s.desc m (F.lsagTypedSeedCtx n maxVerify s).tagBase
      (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring
      (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.sig = true)
    (hringPos : 0 <
      (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring.length)
    (c1 c2 : List Bool) (hc1 : c1.length = m) (hc2 : c2.length = m) (hne : c1 ≠ c2)
    (s1 s2 : List Bool)
    (hcommitEq : F.lsagStepCommitWord s.desc (F.lsagTypedSeedCtx n maxVerify s).tagBase
      (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.sig.keyImage
      ((F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring.getD
        ((s.kStarGuess + 1) %
          (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring.length)
        []) s1 c1 =
      F.lsagStepCommitWord s.desc (F.lsagTypedSeedCtx n maxVerify s).tagBase
      (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.sig.keyImage
      ((F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring.getD
        ((s.kStarGuess + 1) %
          (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring.length)
        []) s2 c2) :
    ∃ i₀ : Fin ringSize,
      (PrimeOrderGroupFamily.extractNat (F.order s.desc)
        (ofBits c1) (ofBits s2) (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) = s.sks i₀ := by
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  set fg := (F.lsagSelectTarget isLink ctx rawOut st).2.2
  have hnextLt : (s.kStarGuess + 1) % fg.ring.length < fg.ring.length := Nat.mod_lt _ hringPos
  simp only [lsagVerifyFormat, Bool.and_eq_true, List.all_eq_true] at hfmt
  have hpkWord : F.isElem (s.desc, fg.ring.getD ((s.kStarGuess + 1) % fg.ring.length) []) =
      true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnextLt]
    exact hfmt.1.2 _ (List.getElem_mem hnextLt)
  obtain ⟨pkElem, _, hpkEnc⟩ := F.exists_decode_eq_some_of_isElem hpkWord
  obtain ⟨IElem, _, hkiEnc⟩ := F.exists_decode_eq_some_of_isElem hfmt.1.1.1.2
  have htb : ctx.tagBase = F.encode ctx.desc (ctx.beta • F.generator ctx.desc) := by
    change F.encode s.desc (s.beta • F.generator s.desc) =
      F.encode s.desc (s.beta.val • F.generator s.desc)
    rw [← Nat.cast_smul_eq_nsmul (ZMod (F.order s.desc)), ZMod.natCast_zmod_val]
  have htbS : ctx.tagBase = F.encode s.desc (s.beta.val • F.generator s.desc) := htb
  have hcommitEq' : F.lsagStepCommitWord s.desc (F.encode s.desc (s.beta.val • F.generator s.desc))
      (F.encode s.desc IElem) (F.encode s.desc pkElem) s1 c1 =
      F.lsagStepCommitWord s.desc (F.encode s.desc (s.beta.val • F.generator s.desc))
      (F.encode s.desc IElem) (F.encode s.desc pkElem) s2 c2 := by
    simpa only [htbS, hpkEnc, hkiEnc] using hcommitEq
  obtain ⟨hskPk, hskKi⟩ := F.lsag_extractNat_from_eq s.desc hmOrd (s.beta.val • F.generator s.desc)
    pkElem IElem c1 c2 s1 s2 hc1 hc2 hne hcommitEq'
  have hpkGoal : F.encode ctx.desc
      ((PrimeOrderGroupFamily.extractNat (F.order ctx.desc) (ofBits c1) (ofBits s2)
        (ofBits c2) (ofBits s1) : ZMod (F.order ctx.desc)) • F.generator ctx.desc) =
      (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring.getD
        ((s.kStarGuess + 1) % (F.lsagSelectTarget isLink ctx rawOut st).2.2.ring.length) [] := by
    change F.encode s.desc
        ((PrimeOrderGroupFamily.extractNat (F.order s.desc) (ofBits c1) (ofBits s2)
          (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) • F.generator s.desc) =
      fg.ring.getD ((s.kStarGuess + 1) % fg.ring.length) []
    rw [hskPk, hpkEnc]
  have hkiGoal : F.encode ctx.desc
      ((PrimeOrderGroupFamily.extractNat (F.order ctx.desc) (ofBits c1) (ofBits s2)
        (ofBits c2) (ofBits s1) : ZMod (F.order ctx.desc)) • (ctx.beta • F.generator ctx.desc)) =
      (F.lsagSelectTarget isLink ctx rawOut st).2.2.sig.keyImage := by
    change F.encode s.desc
        ((PrimeOrderGroupFamily.extractNat (F.order s.desc) (ofBits c1) (ofBits s2)
          (ofBits c2) (ofBits s1) : ZMod (F.order s.desc)) • (s.beta.val • F.generator s.desc)) =
      fg.sig.keyImage
    rw [hskKi, hkiEnc]
  have hmemPk := F.lsag_pkTarget_mem_pkList_of_sel isLink ctx rawOut st hsel htb hnextLt
    hpkGoal hkiGoal
  obtain ⟨i₀, hi₀⟩ := List.mem_ofFn.mp (by simpa [ctx, lsagTypedSeedCtx] using hmemPk)
  have hpkEnc' : F.encode s.desc pkElem =
      (F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n maxVerify s) rawOut st).2.2.ring[
        (s.kStarGuess + 1) % fg.ring.length]?.getD [] := by
    dsimp only [fg] at hpkEnc
    rwa [List.getD_eq_getElem?_getD] at hpkEnc
  dsimp only [lsagTypedSeedCtx] at hpkEnc'
  exact ⟨i₀, F.smul_generator_injective s.desc (F.encode_injective s.desc
    (by dsimp only; rw [hskPk, hpkEnc', ← hi₀]))⟩

private theorem lsag_extractNat_of_fork (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify Q_fork : ℕ)
    (first : PMF (LSAGTypedSeed F m ringSize Q_adv))
    (hq : Q_adv + maxVerify ≤ Q_fork)
    (hsuppFirst : ∀ s ∈ first.support,
      (∀ d ∈ [s.desc], 2 ^ m ≤ F.order d) ∧
      (F.lsagReplayCore machine c dm pubC pubD
        (F.lsagTypedSeedCtx n maxVerify s) s.tape).IsQueryBounded Q_adv)
    {j : Fin Q_fork}
    {out1 out2 : (Option ℕ × WordLSAGForkOut) × List (List Bool)}
    (hmem : some (j, out1, out2) ∈ (Probability.Forking.fork first
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv
          maxVerify))).support) :
    ∃ s ∈ first.support,
      ∃ i₀ : Fin ringSize,
        ((ofBits (F.lsagForkOutput s.desc out1.1.2 out2.1.2) : ℕ) :
          ZMod (F.order s.desc)) = s.sks i₀ := by
  obtain ⟨s, hsFirst, ans1, ans2, _, hne, rfl, rfl, hp1, hp2, htake, _⟩ :=
    OracleComp.mem_support_fork hmem
  have hmOrd : 2 ^ m ≤ F.order s.desc :=
    (hsuppFirst s hsFirst).1 s.desc (List.mem_singleton_self _)
  have hadv := (hsuppFirst s hsFirst).2
  have ho1 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ans1)).1.1 = some j.val := by
    simpa [OracleComp.forkNamedPosition] using hp1
  have ho2 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv maxVerify s)
      (List.ofFn ans2)).1.1 = some j.val := by
    simpa [OracleComp.forkNamedPosition] using hp2
  have hp1d := (F.lsagTypedForkProg_runWithAnswers isLink machine c dm pubC pubD n m ringSize
    Q_adv maxVerify Q_fork s ans1 hadv hq).1 j.val ho1
  have hp2d := (F.lsagTypedForkProg_runWithAnswers isLink machine c dm pubC pubD n m ringSize
    Q_adv maxVerify Q_fork s ans2 hadv hq).1 j.val ho2
  rcases hp1d with ⟨_, _, _, _, _, _, hk1, _, _, _, _, _, _, hout1Eq⟩
  rcases hp2d with ⟨_, _, _, _, _, _, hk2, _, _, _, _, _, _, hout2Eq⟩
  obtain ⟨_, hsel1, hringPos1, hfmt, hc1, _, _⟩ := F.lsag_fork_pt_of_run isLink machine c dm
    pubC pubD n m ringSize Q_adv maxVerify Q_fork s ans1 j hadv hq ho1
  obtain ⟨_, _, _, _, hc2, _, _⟩ := F.lsag_fork_pt_of_run isLink machine c dm pubC pubD n m
    ringSize Q_adv maxVerify Q_fork s ans2 j hadv hq ho2
  obtain ⟨hringEq, hkiEq, _, hcommitEq⟩ := F.lsag_fork_pt_eq_of_take isLink machine c dm pubC pubD
    n m ringSize Q_adv maxVerify Q_fork s ans1 ans2 j hadv hq ho1 ho2 htake
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  set det1 := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans1 i)⟩
    (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
  set det2 := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans2 i)⟩
    (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
  set sel1 := F.lsagSelectTarget isLink ctx det1.1 det1.2
  set sel2 := F.lsagSelectTarget isLink ctx det2.1 det2.2
  have hcm : F.lsagStepCommitWord s.desc ctx.tagBase sel1.2.2.sig.keyImage
      (sel1.2.2.ring.getD ((s.kStarGuess + 1) % sel1.2.2.ring.length) [])
      (sel1.2.2.sig.resp.getD ((s.kStarGuess + 1) % sel1.2.2.ring.length) []) (List.ofFn (ans1 j)) =
      F.lsagStepCommitWord s.desc ctx.tagBase sel1.2.2.sig.keyImage
      (sel1.2.2.ring.getD ((s.kStarGuess + 1) % sel1.2.2.ring.length) [])
      (sel2.2.2.sig.resp.getD ((s.kStarGuess + 1) % sel1.2.2.ring.length) [])
      (List.ofFn (ans2 j)) := by
    dsimp only [ctx] at hcommitEq ⊢; rw [← hringEq, ← hkiEq] at hcommitEq; exact hcommitEq
  obtain ⟨i₀, hi₀Eq⟩ := F.lsag_fork_witness_extract isLink s hmOrd det1.1 det1.2 hsel1 hfmt
    hringPos1 (List.ofFn (ans1 j)) (List.ofFn (ans2 j)) (by simp) (by simp)
    (fun h => hne (List.ofFn_injective h))
    (sel1.2.2.sig.resp.getD ((s.kStarGuess + 1) % sel1.2.2.ring.length) [])
    (sel2.2.2.sig.resp.getD ((s.kStarGuess + 1) % sel1.2.2.ring.length) []) hcm
  refine ⟨s, hsFirst, i₀, ?_⟩
  rw [hout1Eq, hout2Eq]
  dsimp only [lsagForkOutput]
  rw [hk1, hk2, hc1, hc2, hringEq]
  rw [hringEq] at hi₀Eq
  split_ifs with hif
  · rw [_root_.Turing.MultiTapeTM.ofBits_bits]; exact hi₀Eq
  · exact absurd ⟨Nat.succ_pos _, rfl, fun h => hne (List.ofFn_injective h)⟩ hif

/-! ### Replay query length, replication, and ideal-bank equivalence -/

private theorem queriesSatisfy_lsagReplayCore (F : DecodablePrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (ctx : WordLSAGForkContext F) (tape : List Bool) :
    (F.lsagReplayCore machine c d pubC pubD ctx tape).QueriesSatisfy
      (fun req => req.2.length ≤ c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ d) := by
  dsimp only [lsagReplayCore]
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  split_ifs with hlen
  · unfold _root_.Turing.MultiTapePTM.runCoins _root_.Turing.MultiTapePTM.runFromCoins
    rw [OracleComp.queriesSatisfy_map_iff]
    have hq := _root_.Turing.MultiTapePTM.queriesSatisfy_runConfigFromCoins machine
      (tape.take (c * (fullIn.length + 1) ^ d)) (machine.initialConfig fullIn) 0
      (by simp [_root_.Turing.MultiTapeMachine.initialConfig])
    refine hq.mono fun req hreq => ?_
    have h1 := List.length_take_le (c * (fullIn.length + 1) ^ d) tape
    have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (by omega : fullIn.length + 1 ≤ pubC * (ctx.secParam + 1) ^ pubD + 1) d)
    omega
  · exact OracleComp.QueriesSatisfy.pure []

private noncomputable def lsagIdealSignBankPMF (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) : PMF WordLSAGSignBank := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringMax
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax
  return ⟨List.ofFn fun i => (sVec i).val.bits, List.ofFn fun i => List.ofFn (cVec i)⟩

private theorem eval_replicate_sampleExp_words (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) =
      PMF.map (fun v : Fin k → ZMod (F.order d) => List.ofFn fun i => (v i).val.bits)
        (PMF.iid ((F.sampleExp n d).eval.map (Nat.cast : ℕ → ZMod (F.order d))) k) := by
  rw [ProbComp.eval_replicate_iid, ProbComp.eval_map, PMF.iid_map, PMF.iid_map,
    PMF.map_comp, PMF.map_comp]
  congr 1 with v
  simp [ZMod.val_natCast]

private theorem closeTo_lsagSampleBank_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m ringMax : ℕ) :
    CloseTo (F.lsagSampleBank n d m ringMax).eval (F.lsagIdealSignBankPMF d m ringMax)
      ((((ringMax : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hsiid := ((F.closeTo_uniform_sampleExp n d).symm.iid ringMax).bind_left
    fun sVec : Fin ringMax → ZMod (F.order d) =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) ringMax).bind fun cVec =>
        PMF.pure (⟨List.ofFn fun i => (sVec i).val.bits,
          List.ofFn fun i => List.ofFn (cVec i)⟩ : WordLSAGSignBank)
  rw [ENNReal.coe_mul, ENNReal.coe_natCast]
  simpa only [lsagSampleBank, lsagIdealSignBankPMF, ProbComp.eval_bind,
    eval_replicate_sampleExp_words, ProbComp.eval_map, ProbComp.eval_replicate_sampleList,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
    PMF.iid_uniformOfFintype, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp,
    List.map_ofFn, Function.comp_def] using hsiid

private def lsagForkEraseState (st : WordLSAGForkState) : LSAGOracleState :=
  ⟨st.table.map fun e => (e.point, e.ans), st.signedPairs, st.signedHonestKeys⟩

private theorem lookup_eraseTags (tbl : List WordLSAGForkEntry) (x : List Bool) :
    (tbl.map fun e => (e.point, e.ans)).lookup x =
      (tbl.find? fun e => e.point == x).map WordLSAGForkEntry.ans := by
  induction tbl with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    have hbeq : (x == e.point) = (e.point == x) := by
      simp [eq_comm]
    rw [hbeq]
    cases e.point == x <;> simp [ih]

private theorem lsagInsertForkTable_eraseTags (entries : List (List Bool × List Bool))
    (tbl : List WordLSAGForkEntry) :
    (lsagInsertForkTable entries tbl).map (fun e => (e.point, e.ans)) =
      lsagInsertFreshTable entries (tbl.map fun e => (e.point, e.ans)) := by
  induction entries generalizing tbl with
  | nil => rfl
  | cons kv rest ih =>
    simp only [lsagInsertForkTable, List.foldl_cons, lsagInsertFreshTable, lsagInsertForkEntry]
    have hisSome : (tbl.find? fun e => e.point == kv.1).isSome =
        ((tbl.map fun e => (e.point, e.ans)).lookup kv.1).isSome := by
      rw [lookup_eraseTags]; cases tbl.find? (fun e => e.point == kv.1) <;> rfl
    cases hlu : (tbl.map fun e => (e.point, e.ans)).lookup kv.1 with
    | some a =>
      have ht : (tbl.find? fun e => e.point == kv.1).isSome = true := by
        simp [hisSome, hlu]
      simp only [ht, ↓reduceIte]
      exact ih tbl
    | none =>
      have hf : (tbl.find? fun e => e.point == kv.1).isSome = false := by
        simp [hisSome, hlu]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih (⟨kv.1, kv.2, 0⟩ :: tbl)

private theorem lsagIdealSignBank_unenc_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans)) := by
  unfold lsagIdealSignBankPMF lsagSignIdeal lsagSignIdealWithCoins
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (ZMod (F.order d))) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  dsimp only [Function.comp_def]
  rw [← Probability.PMF.iid_map_castLE (PMF.uniformOfFintype (BitString m)) hle, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun cVec => ?_)
  have hsTake : (List.ofFn fun i : Fin ringMax => (sVec i).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits := by
    refine List.ext_getElem (by simp [hle]) fun i hi1 _ => ?_
    simp
  have hc0 : (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)).getD 0 [] =
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))).getD 0 [] := by
    simp [List.getD_eq_getElem?_getD, hpos, hpos.trans_le hle]
  have hent : F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ringMax => (sVec i).val.bits)
      (List.ofFn fun i : Fin ringMax => List.ofFn (cVec i)) =
      F.lsagIdealEntries d hWord keyImage ring msg
      (List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits)
      (List.ofFn fun i : Fin ring.length => List.ofFn (cVec (Fin.castLE hle i))) := by
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < ring.length := List.mem_range.mp ht
    have hm : (t + 1) % ring.length < ring.length := Nat.mod_lt _ hpos
    simp [List.getD_eq_getElem?_getD, ht', hm, ht'.trans_le hle, hm.trans_le hle]
  have hsLen : (List.ofFn fun i : Fin ring.length =>
      (sVec (Fin.castLE hle i)).val.bits).take ring.length =
      List.ofFn fun i : Fin ring.length => (sVec (Fin.castLE hle i)).val.bits := by
    simp
  dsimp only [Function.comp_def]
  rw [lsagInsertForkTable_eraseTags, hsTake, hsLen, hc0, hent]

private theorem lsagIdealSignBank_eq_lsagSignIdeal (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m ringMax : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List WordLSAGForkEntry)
    (hpos : 0 < ring.length) (hle : ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF d m ringMax).map (fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (encWordLSAGSig ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries table |>.map fun e => (e.point, e.ans))) =
    (F.lsagSignIdeal d m hWord keyImage ring msg (table.map fun e => (e.point, e.ans))).map
      (fun r => (encWordLSAGSig r.1, r.2)) := by
  have h := F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ringMax hWord keyImage ring msg
    table hpos hle
  have hmap := congrArg (PMF.map fun r : WordLSAGSig × List (List Bool × List Bool) =>
    (encWordLSAGSig r.1, r.2)) h
  simpa only [PMF.map_comp, Function.comp_def] using hmap

/-- Sampled ideal LSAG signing using `lsagSampleBank` and `lsagSignIdealWithCoins` in `ProbComp`,
returning a simulated word signature and updated random-oracle table. -/
noncomputable def lsagSampleIdealSign (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    ProbComp (WordLSAGSig × List (List Bool × List Bool)) := do
  let bank ← F.lsagSampleBank n d m ring.length
  return F.lsagSignIdealWithCoins d hWord keyImage ring msg bank.sWords bank.cWords table

/-- Ideal signing parameters `(secParam, desc, chalBits, tagBase, keyImage, ring, msg)`. -/
@[ext]
structure LSAGSampleIdealSignParams (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group family description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  chalBits : ℕ
  /-- Linkability tag base word `h`. -/
  tagBase : List Bool
  /-- Key-image word `I`. -/
  keyImage : List Bool
  /-- Ring public-key list. -/
  ring : List (List Bool)
  /-- Message bit word. -/
  msg : List Bool

/-- Framed encoding of `LSAGSampleIdealSignParams`. -/
enc_structure encLSAGSampleIdealSignParams (F : DecodablePrimeOrderGroupFamily) :
    LSAGSampleIdealSignParams F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary, tagBase : encBits,
  keyImage : encBits, ring : (encList encBits), msg : encBits

/-- Input `(params, table)` for `lsagSampleIdealSign`. -/
@[ext]
structure LSAGSampleIdealSignIn (F : DecodablePrimeOrderGroupFamily) where
  /-- Ideal signing parameters. -/
  params : LSAGSampleIdealSignParams F
  /-- Current random-oracle table. -/
  table : List (List Bool × List Bool)

/-- Framed encoding of `LSAGSampleIdealSignIn`. -/
enc_structure encLSAGSampleIdealSignIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGSampleIdealSignIn F where
  params : (encLSAGSampleIdealSignParams F), table : encLSAGROTable

/-- `lsagSampleIdealSign` is uniform strict PPT on encoded parameters and table. -/
theorem isPPTOn_lsagSampleIdealSign (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encLSAGSampleIdealSignIn F) (encProd encWordLSAGSig encLSAGROTable)
      (fun x => F.lsagSampleIdealSign x.params.secParam x.params.desc x.params.chalBits
        x.params.tagBase x.params.keyImage x.params.ring x.params.msg x.table) := by
  let E := encLSAGSampleIdealSignIn F
  have hbankArg : ComputableInPolyTime (fun x : LSAGSampleIdealSignIn F =>
      (x.params.secParam, x.params.desc, x.params.chalBits, x.params.ring.length))
      E (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))) := by fun_prop
  have hbank := F.isPPTOn_lsagSampleBank.preprocess hbankArg
  let E1 := encProd E encWordLSAGSignBank
  have hc0 : ComputableInPolyTime
      (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank => p.2.cWords.getD 0 []) E1 encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  have htake : ComputableInPolyTime (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank =>
      p.2.sWords.take p.1.params.ring.length) E1 (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
  have hsig : ComputableInPolyTime (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank =>
      (⟨p.1.params.keyImage, p.2.cWords.getD 0 [], p.2.sWords.take p.1.params.ring.length⟩ :
        WordLSAGSig)) E1 encWordLSAGSig := by fun_prop
  have hent := F.computableInPolyTime_lsagIdealEntries.comp (show ComputableInPolyTime
    (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank =>
      (⟨p.1.params.desc, p.1.params.tagBase, p.1.params.keyImage, p.1.params.ring,
        p.1.params.msg, p.2.sWords, p.2.cWords⟩ : LSAGEntriesIn F))
    E1 (encLSAGEntriesIn F) by fun_prop)
  have hforkTbl := computableInPolyTime_lsagInsertForkTable.comp (hent.prod
    (show ComputableInPolyTime (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank =>
      p.1.table.map fun kv => (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
      E1 (encList encWordLSAGForkEntry) by fun_prop))
  have htbl : ComputableInPolyTime (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank =>
      lsagInsertFreshTable (F.lsagIdealEntries p.1.params.desc p.1.params.tagBase
        p.1.params.keyImage p.1.params.ring p.1.params.msg p.2.sWords p.2.cWords) p.1.table)
      E1 (encList (encProd encBits encBits)) := by
    refine ComputableInPolyTime.of_enc_eq (by fun_prop : ComputableInPolyTime
      (fun p : LSAGSampleIdealSignIn F × WordLSAGSignBank =>
        (lsagInsertForkTable (F.lsagIdealEntries p.1.params.desc p.1.params.tagBase
          p.1.params.keyImage p.1.params.ring p.1.params.msg p.2.sWords p.2.cWords)
          (p.1.table.map fun kv => ⟨kv.1, kv.2, 0⟩)).map fun e => (e.point, e.ans))
      E1 (encList (encProd encBits encBits))) ?_
    intro p
    have h := lsagInsertForkTable_eraseTags (F.lsagIdealEntries p.1.params.desc
      p.1.params.tagBase p.1.params.keyImage p.1.params.ring p.1.params.msg
      p.2.sWords p.2.cWords) (p.1.table.map fun kv => ⟨kv.1, kv.2, 0⟩)
    have hmap : ((p.1.table.map fun kv : List Bool × List Bool => (⟨kv.1, kv.2, 0⟩ :
        WordLSAGForkEntry)).map fun e => (e.point, e.ans)) = p.1.table := by
      simp [List.map_map, Function.comp_def]
    rw [hmap] at h
    exact congrArg (encList (encProd encBits encBits)) h.symm
  have hcomb : IsPPTOn E (encProd encWordLSAGSig (encList (encProd encBits encBits)))
      (fun x => (fun b =>
        ((⟨x.params.keyImage, b.cWords.getD 0 [], b.sWords.take x.params.ring.length⟩ :
            WordLSAGSig),
          lsagInsertFreshTable (F.lsagIdealEntries x.params.desc x.params.tagBase
            x.params.keyImage x.params.ring x.params.msg b.sWords b.cWords) x.table)) <$>
        F.lsagSampleBank x.params.secParam x.params.desc x.params.chalBits
          x.params.ring.length) :=
    hbank.map_with (hsig.prod htbl)
  exact hcomb.congr fun x => by simp [lsagSampleIdealSign, lsagSignIdealWithCoins]

/-- Statistical closeness of `lsagSampleIdealSign` to ideal signing `lsagSignIdeal`
(`ring.length / 2 ^ n`). -/
theorem closeTo_lsagSampleIdealSign_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool) (ring : List (List Bool))
    (msg : List Bool) (table : List (List Bool × List Bool)) :
    CloseTo
      (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table))
      (F.lsagSignIdeal d m hWord keyImage ring msg table)
      (((ring.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  by_cases hpos : 0 < ring.length
  · let tblF : List WordLSAGForkEntry := table.map fun kv => ⟨kv.1, kv.2, 0⟩
    have htbl : (tblF.map fun e => (e.point, e.ans)) = table := by
      simp [tblF, List.map_map, Function.comp_def]
    let f : WordLSAGSignBank → WordLSAGSig × List (List Bool × List Bool) := fun bank =>
      let entries := F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords
      (⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take ring.length⟩,
        lsagInsertForkTable entries tblF |>.map fun e => (e.point, e.ans))
    have hbank : CloseTo ((ProbComp.eval (F.lsagSampleBank n d m ring.length)).map f)
        ((F.lsagIdealSignBankPMF d m ring.length).map f)
        ((((ring.length : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      refine ((F.closeTo_lsagSampleBank_ideal n d m ring.length).map f).mono (le_of_eq ?_)
      exact congrArg ENNReal.ofNNReal (mul_one_div _ _)
    have heq : (ProbComp.eval (F.lsagSampleBank n d m ring.length)).map f =
        ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table) := by
      simp only [lsagSampleIdealSign, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun bank => congrArg PMF.pure ?_)
      dsimp only [f, lsagSignIdealWithCoins]
      rw [lsagInsertForkTable_eraseTags _ tblF, htbl]
    rw [heq, F.lsagIdealSignBank_unenc_eq_lsagSignIdeal d m ring.length hWord keyImage ring
      msg tblF hpos le_rfl, htbl] at hbank
    exact hbank
  · have hzero : ring.length = 0 := Nat.eq_zero_of_not_pos hpos
    have hnil : ring = [] := List.eq_nil_of_length_eq_zero hzero
    subst hnil
    simp [lsagSampleIdealSign, lsagSampleBank, OracleComp.replicate, lsagSignIdeal,
      lsagSignIdealWithCoins, lsagIdealEntries, lsagInsertFreshTable, List.ofFn_zero]

private theorem lsagInsertFreshTable_len_le (entries table : List (List Bool × List Bool)) :
    (encList (encProd encBits encBits) (lsagInsertFreshTable entries table)).length ≤
      (encList (encProd encBits encBits) table).length +
        (encList (encProd encBits encBits) entries).length := by
  induction entries generalizing table with
  | nil => simp [lsagInsertFreshTable]
  | cons kv rest ih =>
    simp only [lsagInsertFreshTable, encList_cons, length_delimit, List.length_append]
    refine (ih _).trans ?_
    split
    · omega
    · simp [encList_cons, length_delimit]; omega

private theorem lsagSampleIdealSign_nat_bound {ce de cb db w bl el : ℕ}
    (hw : 1 ≤ w) (hbl : bl ≤ cb * (12 * w) ^ db)
    (hel : el + 1 ≤ 10 * w + 10 * bl) :
    ce * (el + 1) ^ de ≤
      ce * (20 * (cb + 1) * 12 ^ db) ^ de * w ^ (de * max 1 db) := by
  have hW1 : w ≤ w ^ max 1 db :=
    le_self_pow₀ hw (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  have hWdb : w ^ db ≤ w ^ max 1 db := Nat.pow_le_pow_right hw (le_max_right 1 db)
  have h12pos : 1 ≤ 12 ^ db := Nat.one_le_pow _ _ (by omega)
  have hpow : (12 * w) ^ db = 12 ^ db * w ^ db := Nat.mul_pow 12 w db
  have hel' : el + 1 ≤ 20 * (cb + 1) * 12 ^ db * w ^ max 1 db := by
    rw [hpow] at hbl
    have hcb : 10 * (cb * (12 ^ db * w ^ db)) ≤ 10 * cb * 12 ^ db * w ^ max 1 db := by
      calc 10 * (cb * (12 ^ db * w ^ db))
          = 10 * cb * 12 ^ db * w ^ db := by ring
        _ ≤ 10 * cb * 12 ^ db * w ^ max 1 db := Nat.mul_le_mul_left _ hWdb
    have hw10 : 10 * w ≤ 10 * 12 ^ db * w ^ max 1 db := by
      calc 10 * w ≤ 10 * (12 ^ db * w) := Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left _ h12pos)
        _ ≤ 10 * (12 ^ db * w ^ max 1 db) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ hW1)
        _ = 10 * 12 ^ db * w ^ max 1 db := by ring
    calc el + 1 ≤ 10 * w + 10 * bl := hel
      _ ≤ 10 * w + 10 * (cb * (12 ^ db * w ^ db)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 10 hbl) _
      _ ≤ 10 * 12 ^ db * w ^ max 1 db + 10 * cb * 12 ^ db * w ^ max 1 db :=
          Nat.add_le_add hw10 hcb
      _ ≤ 20 * (cb + 1) * 12 ^ db * w ^ max 1 db := by
          have : 10 * 12 ^ db * w ^ max 1 db + 10 * cb * 12 ^ db * w ^ max 1 db =
              (10 + 10 * cb) * 12 ^ db * w ^ max 1 db := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc ce * (el + 1) ^ de
      ≤ ce * (20 * (cb + 1) * 12 ^ db * w ^ max 1 db) ^ de :=
          Nat.mul_le_mul_left ce (Nat.pow_le_pow_left hel' de)
    _ = ce * (20 * (cb + 1) * 12 ^ db) ^ de * w ^ (de * max 1 db) := by
          rw [Nat.mul_pow, ← pow_mul]; ring

/-- Polynomial additive bound on the random-oracle table length growth across one call to
`lsagSampleIdealSign`, independent of `table`. -/
theorem length_lsagSampleIdealSign_table_le (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ n d m hWord keyImage ring msg table sig tbl',
      (sig, tbl') ∈
        (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table)).support →
        (encLSAGROTable tbl').length ≤
          (encLSAGROTable table).length +
            C * ((encLSAGSampleIdealSignParams F
              ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ D := by
  obtain ⟨cb, db, hbankL⟩ := F.isPPTOn_lsagSampleBank.length_le
  obtain ⟨ce, de, hentL⟩ := F.computableInPolyTime_lsagIdealEntries.polyBounded_length.exists_le
  refine ⟨ce * (20 * (cb + 1) * 12 ^ db) ^ de, de * max 1 db,
    fun n d m hWord keyImage ring msg table sig tbl' hmem => ?_⟩
  simp only [lsagSampleIdealSign, lsagSignIdealWithCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨bank, hbank, heq⟩
  obtain ⟨_, rfl⟩ := Prod.mk.inj heq
  have hbIn : (encProd encUnary (encProd F.encDesc (encProd encUnary encUnary))
      (n, d, m, ring.length)).length + 1 ≤
      12 * ((encLSAGSampleIdealSignParams F
        ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) := by
    have hrl : ring.length ≤ (encList encBits ring).length := length_le_length_encList encBits ring
    enc_len [encUnary_apply, encLSAGSampleIdealSignParams_apply]
  have hbl : (encWordLSAGSignBank bank).length ≤
      cb * (12 * ((encLSAGSampleIdealSignParams F
        ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1)) ^ db :=
    (hbankL (n, d, m, ring.length) bank hbank).trans
      (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left hbIn db))
  have hel : (encLSAGEntriesIn F
      ⟨d, hWord, keyImage, ring, msg, bank.sWords, bank.cWords⟩).length + 1 ≤
      10 * ((encLSAGSampleIdealSignParams F
        ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) +
        10 * (encWordLSAGSignBank bank).length := by
    enc_len [encWordLSAGSignBank_apply, encLSAGSampleIdealSignParams_apply, encLSAGEntriesIn_apply]
  have heLen : (encList (encProd encBits encBits)
      (F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords)).length ≤
      ce * (20 * (cb + 1) * 12 ^ db) ^ de *
        ((encLSAGSampleIdealSignParams F
          ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ (de * max 1 db) :=
    (hentL ⟨d, hWord, keyImage, ring, msg, bank.sWords, bank.cWords⟩).trans
      (lsagSampleIdealSign_nat_bound (by omega) hbl hel)
  exact (lsagInsertFreshTable_len_le _ table).trans (Nat.add_le_add_left heLen _)

/-- Polynomial bound on the signature encoding length produced by `lsagSampleIdealSign`,
independent of `table`. -/
theorem length_lsagSampleIdealSign_sig_le (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ n d m hWord keyImage ring msg table sig tbl',
      (sig, tbl') ∈
        (ProbComp.eval (F.lsagSampleIdealSign n d m hWord keyImage ring msg table)).support →
        (encWordLSAGSig sig).length ≤
          C * ((encLSAGSampleIdealSignParams F
            ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) ^ D := by
  obtain ⟨cs, ds, hsOut⟩ := F.isPPTOn_lsagSampleIdealSign.length_le
  refine ⟨cs * 4 ^ ds, ds, fun n d m hWord keyImage ring msg table sig tbl' hmem => ?_⟩
  simp only [lsagSampleIdealSign, lsagSignIdealWithCoins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨bank, hbank, heq⟩
  obtain ⟨hsig, _⟩ := Prod.mk.inj heq
  let res0 := F.lsagSignIdealWithCoins d hWord keyImage ring msg bank.sWords bank.cWords []
  have hmem0 : res0 ∈ (ProbComp.eval
      (F.lsagSampleIdealSign n d m hWord keyImage ring msg [])).support := by
    simp only [lsagSampleIdealSign, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
    exact ⟨bank, hbank, rfl⟩
  have h1 := hsOut ⟨⟨n, d, m, hWord, keyImage, ring, msg⟩, []⟩ res0 hmem0
  have h2 : (encWordLSAGSig sig).length ≤
      (encProd encWordLSAGSig (encList (encProd encBits encBits)) res0).length := by
    have hr0 : sig = res0.1 := by
      simpa only [res0, lsagSignIdealWithCoins] using hsig
    rw [hr0]
    enc_len
  have h3 : (encLSAGSampleIdealSignIn F ⟨⟨n, d, m, hWord, keyImage, ring, msg⟩, []⟩).length + 1 ≤
      4 * ((encLSAGSampleIdealSignParams F
        ⟨n, d, m, hWord, keyImage, ring, msg⟩).length + 1) := by
    enc_len [encLSAGSampleIdealSignIn_apply, encList_nil]
  have h4 := h2.trans (h1.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left h3 ds)))
  simpa only [mul_pow, ← mul_assoc] using h4

private def lsagTypedForkStepWithBank (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (bank : WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) :
    StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  fun st =>
  if req.1 then
    match st.table.find? (fun e => e.point == req.2) with
    | some e => pure (e.ans, { st with used := st.used + 1 })
    | none => do
      let ansBits ← OracleComp.query (spec := fun _ : List Bool => BitString m) req.2
      let ans := List.ofFn ansBits
      return (ans, ⟨⟨req.2, ans, st.hashCount + 1⟩ :: st.table,
        st.signedPairs, st.signedHonestKeys, st.simIdx, st.hashCount + 1, st.used + 1⟩)
  else
    let r := decoderWordLSAGSignReq.decode req.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase r.ring r.signerIdx then
      let pk := r.ring.getD r.signerIdx []
      if ctx.pkList.contains pk then
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          r.ring r.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take r.ring.length⟩
        pure (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries st.table, (r.ring, r.msg) :: st.signedPairs,
            pk :: st.signedHonestKeys, st.simIdx + 1, st.hashCount, st.used + 1⟩)
      else pure ([], { st with used := st.used + 1 })
    else pure ([], { st with used := st.used + 1 })

private theorem lsagTypedForkStep_eq_withBank (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (simBanks : List WordLSAGSignBank) (m : ℕ)
    (req : Bool × List Bool) (st : WordLSAGForkState) :
    (F.lsagTypedForkStep ctx simBanks m req).run st =
      (F.lsagTypedForkStepWithBank ctx (simBanks.getD st.used ⟨[], []⟩) m req).run st := by
  rcases req with ⟨_ | _, word⟩ <;> rfl

private theorem lsagTypedForkStep_bank_eq_idealRO (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) {m ringMax : ℕ} (beta : ZMod (F.order ctx.desc))
    (hbeta : ctx.beta = beta.val) (q : Bool × List Bool) (st : WordLSAGForkState)
    (hq : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :
    (F.lsagIdealSignBankPMF ctx.desc m ringMax).bind (fun y =>
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((F.lsagTypedForkStepWithBank ctx y m q).run st)).map
          (fun r => (r.1, lsagForkEraseState r.2))) =
    F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta q (lsagForkEraseState st) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagTypedForkStepWithBank, lsagIdealROHandler, StateT.run]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set req := decoderWordLSAGSignReq.decode word
    split_ifs with hpre hpk
    · have hpos : 0 < req.ring.length := by
        cases hr : req.ring with
        | nil => simp [lsagSignPrecheck, hr] at hpre
        | cons _ _ => exact Nat.succ_pos _
      have hb := F.lsagIdealSignBank_eq_lsagSignIdeal ctx.desc m ringMax ctx.tagBase
        (F.smul (ctx.desc, beta.val, req.ring.getD req.signerIdx [])) req.ring req.msg st.table
        hpos (hq rfl)
      have hb' := congrArg (PMF.map fun r => (r.1, LSAGOracleState.mk r.2
        ((req.ring, req.msg) :: st.signedPairs)
        (req.ring.getD req.signerIdx [] :: st.signedHonestKeys))) hb
      simp_rw [← PMF.bind_pure_comp] at hb'
      simpa only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
        PMF.monad_bind_eq_bind, PMF.map_comp, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, lsagForkEraseState, hbeta] using hb'
    · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const,
        lsagForkEraseState]
    · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const,
        lsagForkEraseState]
  · dsimp only [lsagTypedForkStepWithBank, lsagIdealROHandler, StateT.run, lsagHashStep,
      lsagForkEraseState]
    simp only [↓reduceIte]
    rw [lookup_eraseTags]
    cases st.table.find? (fun e => e.point == word) with
    | some e =>
      simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const]
    | none =>
      rw [PMF.bind_const]
      simp only [Option.map_none, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
        PMF.map_bind, PMF.pure_map]
      rfl

private def lsagMixBanks {Q_adv : ℕ} (u : ℕ)
    (pref v : Fin Q_adv → WordLSAGSignBank) : Fin Q_adv → WordLSAGSignBank :=
  fun i => if i.val < u then pref i else v i

private theorem lsagMixBanks_update {Q_adv u : ℕ} (hu : u < Q_adv)
    (pref v : Fin Q_adv → WordLSAGSignBank) (y : WordLSAGSignBank) :
    lsagMixBanks u pref (Function.update v ⟨u, hu⟩ y) =
      lsagMixBanks (u + 1) (Function.update pref ⟨u, hu⟩ y) v := by
  funext i
  by_cases hlt : i.val < u
  · have hne : i ≠ ⟨u, hu⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    simp [lsagMixBanks, hlt, Nat.lt_succ_of_lt hlt, Function.update_of_ne hne]
  · by_cases heq : i.val = u
    · have hi : i = ⟨u, hu⟩ := Fin.ext heq; subst hi; simp [lsagMixBanks]
    · have hgt : u + 1 ≤ i.val := by omega
      have hne : i ≠ ⟨u, hu⟩ := fun h => heq (congrArg Fin.val h)
      simp [lsagMixBanks, hlt, Nat.not_lt_of_ge hgt, Function.update_of_ne hne]

private theorem lsagTypedForkStepWithBank_used (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (y : WordLSAGSignBank) (m : ℕ)
    (q : Bool × List Bool) (st : WordLSAGForkState) (ans : List Bool) (st' : WordLSAGForkState)
    (hmem : (ans, st') ∈ (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      ((F.lsagTypedForkStepWithBank ctx y m q).run st)).support) :
    st'.used = st.used + 1 := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagTypedForkStepWithBank, StateT.run] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    split_ifs at hmem <;>
      simp only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem <;>
      cases hmem.2 <;> rfl
  · dsimp only [lsagTypedForkStepWithBank, StateT.run] at hmem
    simp only [↓reduceIte] at hmem
    cases hlu : st.table.find? (fun e => e.point == word) with
    | some e =>
      rw [hlu] at hmem
      simp only [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      cases hmem.2; rfl
    | none =>
      rw [hlu] at hmem
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, _, _, rfl⟩
      rfl

private theorem lsag_idealRO_eq_bankReplay_step (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ} (beta : ZMod (F.order ctx.desc))
    (hbeta : ctx.beta = beta.val) (req : Bool × List Bool)
    (cont : List Bool → OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)) {N : ℕ}
    (ih : ∀ (a : List Bool) (st' : WordLSAGForkState) (pref' : Fin Q_adv → WordLSAGSignBank),
      st'.used + N ≤ Q_adv →
      ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((OracleComp.interpret
            (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
            (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st'.used pref' v)) m)
            (cont a)).run st')).map (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) (cont a))
        (lsagForkEraseState st'))
    (hreq : req.1 = false → (decoderWordLSAGSignReq.decode req.2).ring.length ≤ ringMax)
    (st : WordLSAGForkState) (pref : Fin Q_adv → WordLSAGSignBank)
    (hu : st.used + (N + 1) ≤ Q_adv) :
    ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
      ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((OracleComp.interpret
          (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
          (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref v)) m)
          (OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)).run
            st)).map (Prod.map id lsagForkEraseState))) =
    ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
      (OracleComp.interpret (fun q => ProbOracleComp.query q)
        (OracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= cont))
      (lsagForkEraseState st) := by
  have hu' : st.used < Q_adv := by omega
  conv_lhs =>
    rw [← PMF.iid_bind_update (F.lsagIdealSignBankPMF ctx.desc m ringMax) ⟨st.used, hu'⟩]
    simp only [PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
  have hbody : ∀ y : WordLSAGSignBank,
      ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((OracleComp.interpret
            (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
            (F.lsagTypedForkStep ctx
              (List.ofFn (lsagMixBanks st.used pref
                (Function.update v ⟨st.used, hu'⟩ y))) m)
            (OracleComp.query
              (spec := fun _ : Bool × List Bool => List Bool) req >>= cont)).run
              st)).map (Prod.map id lsagForkEraseState))) =
      ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((F.lsagTypedForkStepWithBank ctx y m req).run st)).map
          (fun r => (r.1, lsagForkEraseState r.2))).bind fun r =>
        ProbOracleComp.runWith (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
          (OracleComp.interpret (fun q => ProbOracleComp.query q) (cont r.1)) r.2 := by
    intro y
    have hstep : ∀ v : Fin Q_adv → WordLSAGSignBank,
        (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref
          (Function.update v ⟨st.used, hu'⟩ y))) m req).run st =
        (F.lsagTypedForkStepWithBank ctx y m req).run st := fun v => by
      rw [lsagTypedForkStep_eq_withBank]
      have hget : (List.ofFn (lsagMixBanks st.used pref
          (Function.update v ⟨st.used, hu'⟩ y))).getD st.used ⟨[], []⟩ = y := by
        simp [List.getD_eq_getElem?_getD, hu', lsagMixBanks]
      rw [hget]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    simp_rw [hstep, lsagMixBanks_update hu' pref _ y]
    rw [PMF.bind_comm, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hsu := lsagTypedForkStepWithBank_used F ctx y m req st r.1 r.2 hr
    rw [← hsu]
    exact ih r.1 r.2 (Function.update pref ⟨st.used, hu'⟩ y) (by omega)
  simp_rw [hbody, ← PMF.bind_bind]
  rw [lsagTypedForkStep_bank_eq_idealRO F ctx beta hbeta req st hreq, OracleComp.interpret_bind,
    OracleComp.interpret_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

private theorem lsag_idealRO_eq_bankReplay_aux (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ} (beta : ZMod (F.order ctx.desc))
    (hbeta : ctx.beta = beta.val)
    {prog : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)} {N : ℕ}
    (hd : prog.IsQueryBounded N)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ∀ (st : WordLSAGForkState) (pref : Fin Q_adv → WordLSAGSignBank), st.used + N ≤ Q_adv →
      ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          ((OracleComp.interpret
            (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
            (F.lsagTypedForkStep ctx (List.ofFn (lsagMixBanks st.used pref v)) m)
            prog).run st)).map (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog)
        (lsagForkEraseState st) := by
  induction hd with
  | pure x N =>
    intro st pref _
    simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure, StateT.run_pure,
      PMF.pure_map, PMF.bind_const]
  | liftBind req cont N _ ih =>
    intro st pref hle
    obtain ⟨hreq, hcontQ⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
    have hu : st.used + (N + 1) ≤ Q_adv := by omega
    exact lsag_idealRO_eq_bankReplay_step F ctx beta hbeta req cont
      (fun a st' pref' hle' => ih a (hcontQ a) st' pref' hle') hreq st pref hu

private theorem lsag_idealRO_eq_bankReplay (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) {m ringMax Q_adv : ℕ} (beta : ZMod (F.order ctx.desc))
    (hbeta : ctx.beta = beta.val)
    {prog : OracleComp (fun _ : Bool × List Bool => List Bool) (List Bool)}
    (hd : prog.IsQueryBounded Q_adv)
    (hq : prog.QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    ((PMF.iid (F.lsagIdealSignBankPMF ctx.desc m ringMax) Q_adv).bind fun v =>
      ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((OracleComp.interpret
          (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
          (F.lsagTypedForkStep ctx (List.ofFn v) m) prog).run ⟨[], [], [], 0, 0, 0⟩)).map
            (Prod.map id lsagForkEraseState))) =
      ProbOracleComp.runWith
        (F.lsagIdealROHandler ctx.desc m ctx.tagBase ctx.pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q) prog) {} := by
  have h := F.lsag_idealRO_eq_bankReplay_aux (m := m) (Q_adv := Q_adv) ctx beta hbeta hd hq
    ⟨[], [], [], 0, 0, 0⟩ (fun _ => ⟨[], []⟩) (by simp)
  have hmix : lsagMixBanks 0 (fun _ : Fin Q_adv => (⟨[], []⟩ : WordLSAGSignBank)) =
      fun v => v := funext fun v => funext fun i => by simp [lsagMixBanks]
  rw [hmix] at h
  simpa [lsagForkEraseState] using h

private theorem lsagTypedVerifyStep_interpret_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (acc : LSAGVerifyAcc) (t : ℕ) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyStep d m hWord fg acc t)).map
        (fun a => ((t + 1, a.curC), a.tbl.map fun e => (e.point, e.ans))) =
    ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyStep d m hWord fg.ring fg.msg fg.sig (t, acc.curC))
      (acc.tbl.map fun e => (e.point, e.ans)) := by
  dsimp only [lsagTypedVerifyStep, lsagVerifyStep, lsagHashStep, lsagStepPt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  rw [lookup_eraseTags]
  cases acc.tbl.find? (fun e => e.point == lsagHashPointWord fg.ring fg.sig.keyImage fg.msg
      (F.lsagStepCommitWord d hWord fg.sig.keyImage (fg.ring.getD t []) (fg.sig.resp.getD t [])
        acc.curC).1
      (F.lsagStepCommitWord d hWord fg.sig.keyImage (fg.ring.getD t []) (fg.sig.resp.getD t [])
        acc.curC).2) with
  | some e =>
    simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.pure_bind]
  | none =>
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
      Option.map_none, PMF.bind_map]
    rfl

private theorem lsagTypedVerifyFold_interpret_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge) :
    ∀ (k : ℕ) (cur0 : List Bool) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        ((List.range k).foldlM (F.lsagTypedVerifyStep d m hWord fg)
          ⟨cur0, tbl0, cnt0⟩)).map
          (fun a => ((k, a.curC), a.tbl.map fun e => (e.point, e.ans))) =
      ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (OracleComp.iterate k (F.lsagVerifyStep d m hWord fg.ring fg.msg fg.sig) (0, cur0))
        (tbl0.map fun e => (e.point, e.ans)) := by
  intro k
  induction k with
  | zero =>
    intro cur0 tbl0 cnt0
    simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, OracleComp.interpret_pure,
      PMF.pure_map]
  | succ k ih =>
    intro cur0 tbl0 cnt0
    simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure,
      OracleComp.iterate_succ, OracleComp.interpret_bind, ProbOracleComp.runWith_bind,
      PMF.monad_bind_eq_bind, PMF.map_bind, ← ih cur0 tbl0 cnt0, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    exact F.lsagTypedVerifyStep_interpret_eq d m hWord fg a k

private theorem lsagTypedVerifyOne_interpret_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (ok0 : Bool)
    (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ) (fg : WordLSAGForge) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyOne d m hWord (ok0, tbl0, cnt0) fg)).map
        (fun r => (r.1, r.2.1.map fun e => (e.point, e.ans))) =
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
      (tbl0.map fun e => (e.point, e.ans))).map (fun r => (ok0 && r.1, r.2)) := by
  dsimp only [lsagTypedVerifyOne, lsagVerifyWord]
  split_ifs
  · have hfold := F.lsagTypedVerifyFold_interpret_eq d m hWord fg fg.ring.length fg.sig.c0
      tbl0 cnt0
    have hmap := congrArg
      (PMF.map fun r : (ℕ × List Bool) × _ => (ok0 && (r.1.2 == fg.sig.c0), r.2)) hfold
    simp only [PMF.map_comp, Function.comp_def] at hmap
    rw [← PMF.bind_pure_comp] at hmap
    simpa only [OracleComp.interpret_bind, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, ProbOracleComp.runWith_map,
      PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hmap
  · simp [OracleComp.interpret_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem lsagTypedVerifyList_interpret_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (sigs : List WordLSAGForge) :
    ∀ (ok0 : Bool) (tbl0 : List WordLSAGForkEntry) (cnt0 : ℕ),
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        (sigs.foldlM (F.lsagTypedVerifyOne d m hWord) (ok0, tbl0, cnt0))).map
          (fun r => (r.1, r.2.1.map fun e => (e.point, e.ans))) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (sigs.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        (tbl0.map fun e => (e.point, e.ans))).map (fun r => (ok0 && r.1.all id, r.2)) := by
  induction sigs with
  | nil =>
    intro ok0 tbl0 cnt0
    simp [ProbOracleComp.runWith_pure, OracleComp.interpret_pure, PMF.pure_map]
  | cons fg rest ih =>
    intro ok0 tbl0 cnt0
    simp only [List.foldlM_cons, List.mapM_cons, bind_pure_comp, OracleComp.interpret_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.map_bind,
      PMF.monad_bind_eq_bind]
    have hlhs :
        (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagTypedVerifyOne d m hWord (ok0, tbl0, cnt0) fg)).bind (fun r =>
          (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
            (rest.foldlM (F.lsagTypedVerifyOne d m hWord) r)).map
              (fun r2 => (r2.1, r2.2.1.map fun e => (e.point, e.ans)))) =
        ((OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagTypedVerifyOne d m hWord (ok0, tbl0, cnt0) fg)).map
            (fun r => (r.1, r.2.1.map fun e => (e.point, e.ans)))).bind fun p =>
          (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
            (rest.mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) p.2).map
              (fun r2 => (p.1 && r2.1.all id, r2.2)) := by
      rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      exact ih r.1 r.2.1 r.2.2
    rw [hlhs, F.lsagTypedVerifyOne_interpret_eq d m hWord ok0 tbl0 cnt0 fg, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun b1 => ?_)
    simp only [Function.comp_def, PMF.map_comp, Prod.map, id_eq, List.all_cons, Bool.and_assoc]

private theorem lsagAllUnlinked_nodup {sigs : List WordLSAGSig}
    (h : lsagAllUnlinked sigs = true) : (sigs.map WordLSAGSig.keyImage).Nodup := by
  induction sigs with
  | nil => simp
  | cons s rest ih =>
    simp only [lsagAllUnlinked, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨other, ho, hki⟩
    have hfalse := h.1 other ho
    simp [lsagLinkWord, hki] at hfalse

private theorem lsag_exists_unaccounted_of_allUnlinked (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (out : WordLSAGLinkOut) (st : LSAGOracleState)
    (hunl : lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) = true)
    (hlt : out.corruptKeys.length + st.signedHonestKeys.dedup.length < out.sigs.length) :
    let knownKI := (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))
    (out.sigs.find? fun fg => !knownKI.contains fg.sig.keyImage).isSome = true := by
  classical
  intro knownKI
  by_contra hnone
  have hfn : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) = none := by
    cases h : out.sigs.find? (fun fg => !knownKI.contains fg.sig.keyImage) with
    | none => rfl
    | some _ => rw [h] at hnone; exact False.elim (hnone rfl)
  have hsub : (out.sigs.map fun fg => fg.sig.keyImage).toFinset ⊆ knownKI.toFinset := by
    intro ki hmem
    rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨fg, hfg, rfl⟩
    have hf := List.find?_eq_none.mp hfn fg hfg
    simpa [List.mem_toFinset, List.contains_iff_mem] using hf
  have hnodup : (out.sigs.map fun fg => fg.sig.keyImage).Nodup := by
    simpa [List.map_map, Function.comp_def] using lsagAllUnlinked_nodup hunl
  have hcard1 : out.sigs.length ≤ knownKI.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnodup, List.length_map] at this
  have hmap : (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset.card ≤
      st.signedHonestKeys.dedup.length := by
    have h1 : (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset =
        st.signedHonestKeys.toFinset.image (fun pk => F.smul (ctx.desc, ctx.beta, pk)) := by
      ext x; simp
    have h2 : st.signedHonestKeys.toFinset.card = st.signedHonestKeys.dedup.length := by
      simpa [List.toFinset_dedup] using
        List.toFinset_card_of_nodup (List.nodup_dedup st.signedHonestKeys)
    exact h2 ▸ h1 ▸ Finset.card_image_le
  have hcard2 : knownKI.toFinset.card ≤
      out.corruptKeys.length + st.signedHonestKeys.dedup.length := by
    have hU : knownKI.toFinset =
        (out.corruptKeys.map fun p => F.smul (ctx.desc, ofBits p.2, ctx.tagBase)).toFinset ∪
        (st.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk)).toFinset := by
      ext x; simp [knownKI]
    rw [hU]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hmap)
    exact (List.toFinset_card_le _).trans (by simp)
  omega

private theorem lsagSelectTarget_of_eufCmaAccept (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (fg : WordLSAGForge) (forkSt : WordLSAGForkState)
    (hver : F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true)
    (hacc : lsagEufCmaAccept ctx.pkList fg (lsagForkEraseState forkSt) true = true) :
    let sel := F.lsagSelectTarget false ctx (encWordLSAGForge fg) forkSt
    sel.1 = true ∧ sel.2 = ([fg], fg) ∧ 0 < sel.2.2.ring.length := by
  simp only [lsagEufCmaAccept, Bool.true_and, Bool.and_eq_true, lsagForkEraseState] at hacc
  have hdec : decoderWordLSAGForge.decode (encWordLSAGForge fg) = fg :=
    decoderWordLSAGForge.decode_enc fg
  have hpos : 0 < fg.ring.length := by
    cases hr : fg.ring with
    | nil => simp [lsagVerifyFormat, hr] at hver
    | cons _ _ => exact Nat.succ_pos _
  simp only [lsagSelectTarget, Bool.false_eq_true, ↓reduceIte, hdec, beq_self_eq_true,
    Bool.true_and, Bool.and_eq_true]
  exact ⟨hacc, trivial, hpos⟩

private theorem lsagSelectTarget_of_linkAccept (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (out : WordLSAGLinkOut) (forkSt : WordLSAGForkState)
    (hfmt : ∀ fg ∈ out.sigs,
      F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true)
    (hacc : F.lsagLinkabilityAccept ctx.desc ctx.pkList out
      (lsagForkEraseState forkSt) (out.sigs.map fun _ => true) = true) :
    let sel := F.lsagSelectTarget true ctx (encWordLSAGLinkOut out) forkSt
    sel.1 = true ∧ sel.2.1 = out.sigs ∧ 0 < sel.2.2.ring.length := by
  simp only [lsagLinkabilityAccept, Bool.and_eq_true, lsagForkEraseState] at hacc
  rcases hacc with ⟨⟨⟨⟨⟨hcor, _⟩, _⟩, hring⟩, hunl⟩, hlt⟩
  have hdec : decoderWordLSAGLinkOut.decode (encWordLSAGLinkOut out) = out :=
    decoderWordLSAGLinkOut.decode_enc out
  have hopt := F.lsag_exists_unaccounted_of_allUnlinked ctx out (lsagForkEraseState forkSt) hunl
    (of_decide_eq_true hlt)
  simp only [lsagSelectTarget, ↓reduceIte, hdec, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true]
  cases hf : out.sigs.find? (fun fg => !((out.corruptKeys.map fun p =>
      F.smul (ctx.desc, ofBits p.2, ctx.tagBase)) ++
      (forkSt.signedHonestKeys.map fun pk => F.smul (ctx.desc, ctx.beta, pk))).contains
        fg.sig.keyImage) with
  | none => rw [lsagForkEraseState] at hopt; dsimp only at hopt; rw [hf] at hopt; contradiction
  | some tfg =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpos : 0 < tfg.ring.length := by
      have hf1 := hfmt tfg hmem
      cases hr : tfg.ring with
      | nil => simp [lsagVerifyFormat, hr] at hf1
      | cons _ _ => exact Nat.succ_pos _
    exact ⟨⟨⟨hcor, hring⟩, rfl⟩, trivial, hpos⟩

/-! ### Polynomial public-input bounds and saved-coin replay adapter -/

private theorem length_encList_bits_map_fst_le (l : List (List Bool × List Bool)) :
    (encList encBits (l.map Prod.fst)).length ≤
      (encList (encProd encBits encBits) l).length := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, Cslib.Encoding.length_encList, List.sum_cons,
      List.length_cons, List.length_map] at ih ⊢
    have hp : (encBits p.1).length ≤ (encProd encBits encBits p).length :=
      length_le_encProd_left encBits encBits p
    omega

private theorem exists_length_encWordLSAGPublicInput_real_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD := by
  obtain ⟨dc, dk, hdescB⟩ := hdesc
  obtain ⟨rc, rk, hringB⟩ := hring.polyBounded_length.exists_le
  obtain ⟨tc, tk, htagB⟩ := F.isPPTOn_lsagTagBaseGen.length_le
  obtain ⟨kc, kk, hkeyB⟩ := F.isPPTOn_lsagKeysGen.length_le
  have hpoly : PolynomiallyBounded (fun n =>
      let dl := dc * (n + 1) ^ dk
      let rl := rc * (n + 1) ^ rk
      let tl := tc * (2 * n + 2 * dl + 4) ^ tk
      let kl := kc * (2 * rl + 4 * n + 4 * dl + 7) ^ kk
      2 * n + 2 * dl + 2 * tl + 2 * kl + 12) := by
    dsimp only
    fun_prop
  obtain ⟨pubC, pubD, hpubB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨pubC, pubD, fun n d hd hWord hh kp hkp => ?_⟩
  have hdn : (F.encDesc d).length ≤ dc * (n + 1) ^ dk := hdescB n d hd
  have hrn : ringSize n ≤ rc * (n + 1) ^ rk := by simpa using hringB n
  have h1 := htagB (n, d) hWord hh
  have h2 := hkeyB (ringSize n, n, d) kp hkp
  have h1' : (encProd encUnary F.encDesc (n, d)).length + 1 ≤
      2 * n + 2 * (dc * (n + 1) ^ dk) + 4 := by
    enc_len
  have h2' : (encLSAGKeysGenInput F (ringSize n, n, d)).length + 1 ≤
      2 * (rc * (n + 1) ^ rk) + 4 * n + 4 * (dc * (n + 1) ^ dk) + 7 := by
    rw [encLSAGKeysGenInput]
    enc_len
  have hh' : hWord.length ≤ tc * (2 * n + 2 * (dc * (n + 1) ^ dk) + 4) ^ tk :=
    h1.trans (Nat.mul_le_mul_left tc (Nat.pow_le_pow_left h1' tk))
  rw [encLSAGKeysGenOutput] at h2
  have hkp' : (encList encBits (kp.map Prod.fst)).length ≤
      kc * (2 * (rc * (n + 1) ^ rk) + 4 * n + 4 * (dc * (n + 1) ^ dk) + 7) ^ kk :=
    (length_encList_bits_map_fst_le kp).trans
      (h2.trans (Nat.mul_le_mul_left kc (Nat.pow_le_pow_left h2' kk)))
  have htot : (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤
      2 * n + 2 * (dc * (n + 1) ^ dk) +
      2 * (tc * (2 * n + 2 * (dc * (n + 1) ^ dk) + 4) ^ tk) +
      2 * (kc * (2 * (rc * (n + 1) ^ rk) + 4 * n + 4 * (dc * (n + 1) ^ dk) + 7) ^ kk) + 12 := by
    rw [length_encProd, encWordLSAGPublicInput_apply]
    enc_len
  exact htot.trans (hpubB n)

private theorem exists_length_encWordLSAGPublicInput_ideal_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, F.encode d (beta • F.generator d),
            List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD := by
  obtain ⟨dc, dk, hdescB⟩ := hdesc
  obtain ⟨rc, rk, hringB⟩ := hring.polyBounded_length.exists_le
  obtain ⟨ec, ek, hencB⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  have hpoly : PolynomiallyBounded (fun n =>
      let dl := dc * (n + 1) ^ dk
      let rl := rc * (n + 1) ^ rk
      let el := ec * (dl + 1) ^ ek
      let kl := rl * (2 * el + 3)
      2 * n + 2 * dl + 2 * el + 2 * kl + 12) := by
    dsimp only
    fun_prop
  obtain ⟨pubC, pubD, hpubB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨pubC, pubD, fun n d hd beta sks => ?_⟩
  have hdn : (F.encDesc d).length ≤ dc * (n + 1) ^ dk := hdescB n d hd
  have hrn : ringSize n ≤ rc * (n + 1) ^ rk := by simpa using hringB n
  have hel : ∀ x : F.Carrier d, (F.encode d x).length ≤ ec * (dc * (n + 1) ^ dk + 1) ^ ek :=
    fun x => (hencB d x).trans (Nat.mul_le_mul_left ec (Nat.pow_le_pow_left (by omega) ek))
  have hpkL : (encList encBits (List.ofFn fun i : Fin (ringSize n) =>
      F.encode d (sks i • F.generator d))).length ≤
      rc * (n + 1) ^ rk * (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3) := by
    rw [length_encList]
    have hsum : (List.map (fun a => 2 * (encBits a).length + 1)
        (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d))).sum ≤
        (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)).length *
          (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3) := by
      refine (List.sum_le_length_nsmul _ (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3)
        fun w hw => ?_).trans_eq ?_
      · rcases List.mem_map.mp hw with ⟨pk, hpk, rfl⟩
        rcases List.mem_ofFn.mp hpk with ⟨i, rfl⟩
        have hi := hel (sks i • F.generator d)
        simp only [encBits_apply]
        omega
      · rw [List.length_map, smul_eq_mul]
    rw [List.length_ofFn] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hrn)
  have hh := hel (beta • F.generator d)
  have htot : (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
      2 * n + 2 * (dc * (n + 1) ^ dk) + 2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) +
      2 * (rc * (n + 1) ^ rk * (2 * (ec * (dc * (n + 1) ^ dk + 1) ^ ek) + 3)) + 12 := by
    rw [length_encProd, encWordLSAGPublicInput_apply]
    enc_len
  exact htot.trans (hpubB n)

/-- Common polynomial bit-length bound on `n` and `WordLSAGPublicInput F` pairs across both the
real setup (`lsagTagBaseGen`, `lsagKeysGen`) and the ideal discrete-log simulator input. -/
theorem exists_length_encWordLSAGPublicInput_both_le
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {ringSize : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary) :
    ∃ pubC pubD : ℕ,
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
        ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) ∧
      (∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
          (encProd encUnary (encWordLSAGPublicInput F)
            (n, ⟨d, F.encode d (beta • F.generator d),
              List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
            pubC * (n + 1) ^ pubD) := by
  obtain ⟨c1, d1, h1⟩ := F.exists_length_encWordLSAGPublicInput_real_le setup hdesc hring
  obtain ⟨c2, d2, h2⟩ := F.exists_length_encWordLSAGPublicInput_ideal_le setup hdesc hring
  refine ⟨c1 + c2, max d1 d2, ?_, ?_⟩
  · intro n d hd hWord hh kp hkp
    have hpow := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d1 d2)
    have hmul := Nat.mul_le_mul (by omega : c1 ≤ c1 + c2) hpow
    exact (h1 n d hd hWord hh kp hkp).trans hmul
  · intro n d hd beta sks
    have hpow := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d1 d2)
    have hmul := Nat.mul_le_mul (by omega : c2 ≤ c1 + c2) hpow
    exact (h2 n d hd beta sks).trans hmul

private noncomputable def lsagReplayGuardProg (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (pubC pubD : ℕ) (x : ℕ × WordLSAGPublicInput F) : FunctionOracleComp Bool Out :=
  if (encProd encUnary (encWordLSAGPublicInput F) x).length ≤ pubC * (x.1 + 1) ^ pubD then
    program x
  else
    pure (decOut.decode [])

private theorem lsagReplayGuardProg_query_bounds (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program)
    (pubC pubD : ℕ) :
    ∃ (Q_real ringMaxReal : ℕ → ℕ),
      ComputableInPolyTime Q_real encUnary encUnary ∧
      ComputableInPolyTime ringMaxReal encUnary encUnary ∧
      ∀ n (d : F.Desc) (hWord : List Bool) (pkList : List (List Bool)),
        (F.lsagReplayGuardProg decOut program pubC pubD
          (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
        (F.lsagReplayGuardProg decOut program pubC pubD
          (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
          (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤
            ringMaxReal n) := by
  obtain ⟨qc, qd, hqb⟩ := hprog.query_bounds
  obtain ⟨dc, dd, hringB⟩ := length_decoderWordLSAGSignReq_ring_le
  let Q_real : ℕ → ℕ := fun n => qc * (pubC * (n + 1) ^ pubD + 1) ^ qd
  let ringMaxReal : ℕ → ℕ := fun n => dc * (Q_real n + 1) ^ dd
  refine ⟨Q_real, ringMaxReal, by dsimp only [Q_real]; fun_prop,
    by dsimp only [ringMaxReal, Q_real]; fun_prop, fun n d hWord pkList => ?_⟩
  dsimp only [lsagReplayGuardProg]
  split_ifs with hlen
  · obtain ⟨h1, h2⟩ := hqb (n, ⟨d, hWord, pkList⟩)
    have hpow : qc * ((encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length + 1) ^ qd ≤ Q_real n :=
      Nat.mul_le_mul_left qc (Nat.pow_le_pow_left (by omega) qd)
    refine ⟨h1.mono hpow, h2.mono fun req hreq _ => ?_⟩
    exact (hringB req.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left
      (by omega : req.2.length + 1 ≤ Q_real n + 1) dd))
  · exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

private theorem lsagReplayGuardProg_query_bounds_of_bounded (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (pubC pubD : ℕ) (setup : ℕ → PMF F.Desc) (Q_real ringMaxReal : ℕ → ℕ) (n : ℕ)
    (hqb : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n)) :
    ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false →
          (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n) := by
  intro d hd hWord pkList
  dsimp only [lsagReplayGuardProg]
  split_ifs with hlen
  · exact hqb d hd hWord pkList hlen
  · exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.QueriesSatisfy.pure _⟩

private theorem lsagGenericGameReal_guard_eq (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (pubC pubD : ℕ) (n : ℕ)
    (hlen : ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD) :
    F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n =
      F.lsagGenericGameReal setup ringSize chalBits
        (F.lsagReplayGuardProg decOut program pubC pubD) verifyProg accept n := by
  unfold lsagGenericGameReal
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun hWord hh => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
  simp only [lsagReplayGuardProg, hlen d hd hWord hh kp hkp, ↓reduceIte]

private theorem lsagReplayCore_guard_eq_program (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F)
    (hrun : ∀ (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      let a : ℕ × WordLSAGPublicInput F := (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        (BitString.uniformList (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
          1) ^ dm)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      pubC * (ctx.secParam + 1) ^ pubD) :
    let Q_adv := c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ dm
    ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
        (ctx.beta : ZMod (F.order ctx.desc)))
      (program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} =
      (BitString.uniformList Q_adv).bind fun tape =>
        (ProbOracleComp.runWith
          (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
            (ctx.beta : ZMod (F.order ctx.desc)))
          (OracleComp.interpret (fun q => ProbOracleComp.query q)
            (F.lsagReplayCore machine c dm pubC pubD ctx tape)) {}).map
          (Prod.map decOut.decode id) := by
  intro Q_adv
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  set oracle := F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
    (ctx.beta : ZMod (F.order ctx.desc))
  have hdec : (fun a => decOut.decode (encOut a)) = id := funext decOut.decode_enc
  have hprog : ProbOracleComp.runWith oracle
      (program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} =
      (ProbOracleComp.runWith oracle
        (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {}).map
        (Prod.map decOut.decode id) := by
    rw [ProbOracleComp.runWith_map, PMF.map_comp]
    have hm : Prod.map decOut.decode (id : LSAGOracleState → LSAGOracleState) ∘
        Prod.map encOut id = id := by
      ext ⟨o, st⟩ <;> simp [decOut.decode_enc]
    rw [hm, PMF.map_id]
  rw [hprog, hrun LSAGOracleState oracle {}]
  have hck : c * (fullIn.length + 1) ^ dm ≤ Q_adv :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) dm)
  rw [← BitString.uniformList_take hck, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun tape => ?_)
  rw [← F.lsagSavedReplay_eq_interpret_lift machine c dm pubC pubD ctx tape]
  dsimp only [lsagSavedReplay]
  split_ifs
  · rfl
  · contradiction

private theorem lsagReplayCore_ideal_support_enc (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ)
    (ctx : WordLSAGForkContext F)
    (hrun : ∀ (Store : Type)
      (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      let a : ℕ × WordLSAGPublicInput F := (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        (BitString.uniformList (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
          1) ^ dm)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hlen : (encProd encUnary (encWordLSAGPublicInput F)
      (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)).length ≤
      pubC * (ctx.secParam + 1) ^ pubD)
    (tape : List Bool) (htape : tape ∈ (BitString.uniformList
      (c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ dm)).support)
    (rawOut : List Bool) (st : LSAGOracleState)
    (hmem : (rawOut, st) ∈ (ProbOracleComp.runWith
      (F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
        (ctx.beta : ZMod (F.order ctx.desc)))
      (OracleComp.interpret (fun q => ProbOracleComp.query q)
        (F.lsagReplayCore machine c dm pubC pubD ctx tape)) {}).support) :
    rawOut = encOut (decOut.decode rawOut) ∧
      rawOut.length ≤ c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ dm := by
  set Q_adv := c * (pubC * (ctx.secParam + 1) ^ pubD + 1) ^ dm
  set fullIn := encProd encUnary (encWordLSAGPublicInput F)
    (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)
  set oracle := F.lsagIdealROHandler ctx.desc ctx.chalBits ctx.tagBase ctx.pkList
    (ctx.beta : ZMod (F.order ctx.desc))
  have hck : c * (fullIn.length + 1) ^ dm ≤ Q_adv :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) dm)
  have hrep : (BitString.uniformList Q_adv).bind (fun t =>
      ProbOracleComp.runWith oracle
        (OracleComp.interpret (fun q => ProbOracleComp.query q)
          (F.lsagReplayCore machine c dm pubC pubD ctx t)) {}) =
      ProbOracleComp.runWith oracle
        (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {} := by
    rw [hrun LSAGOracleState oracle {},
      ← BitString.uniformList_take hck, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    rw [← F.lsagSavedReplay_eq_interpret_lift machine c dm pubC pubD ctx t]
    dsimp only [lsagSavedReplay]
    split_ifs
    · rfl
    · contradiction
  have hmemAll : (rawOut, st) ∈ (ProbOracleComp.runWith oracle
      (encOut <$> program (ctx.secParam, ⟨ctx.desc, ctx.tagBase, ctx.pkList⟩)) {}).support := by
    rw [← hrep]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨tape, htape, hmem⟩
  rw [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hmemAll
  obtain ⟨⟨out, st'⟩, _, heq⟩ := hmemAll
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨congrArg encOut (decOut.decode_enc out).symm, ?_⟩
  have hrunEq : ProbOracleComp.runWith oracle
      (OracleComp.interpret (fun q => ProbOracleComp.query q)
        (F.lsagReplayCore machine c dm pubC pubD ctx tape)) {} =
      (OracleComp.interpret (m := StateT LSAGOracleState PMF) oracle
        (F.lsagReplayCore machine c dm pubC pubD ctx tape)).run {} := by
    rw [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
    exact congrArg (fun f => (OracleComp.interpret (m := StateT LSAGOracleState PMF) f
      (F.lsagReplayCore machine c dm pubC pubD ctx tape)).run {})
      (funext fun q => ProbOracleComp.interpret_query _ _ (q.1, q.2))
  rw [hrunEq] at hmem
  dsimp only [lsagReplayCore] at hmem
  split_ifs at hmem with hcond
  · have hlenOut := machine.length_output_runCoins_le (fun op word => OracleComp.query (op, word))
      oracle (tape.take (c * (fullIn.length + 1) ^ dm)) fullIn (encOut out) {} st' hmem
    exact hlenOut.trans ((List.length_take_le _ _).trans hck)
  · exact absurd hlen hcond

/-! ### Game-to-fork reduction and DiscreteLog conclusion -/

private theorem ring_length_le_lsagTotalVerifyLen_of_mem {sigs : List WordLSAGForge}
    {fg : WordLSAGForge} (hmem : fg ∈ sigs) :
    fg.ring.length ≤ lsagTotalVerifyLen sigs := by
  induction sigs with
  | nil => cases hmem
  | cons hd rest ih =>
    have hsum : lsagTotalVerifyLen (hd :: rest) = hd.ring.length + lsagTotalVerifyLen rest := by
      simp [lsagTotalVerifyLen_eq_sum]
    rw [hsum]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact (ih hrest).trans (Nat.le_add_left _ _)

private theorem mul_dyadic_inv_le_bind {bound t : ℕ} (ht : t < bound)
    (f : ℕ → PMF Bool) :
    (dyadicSize bound : ℝ≥0∞)⁻¹ * f t true ≤
      ((ProbComp.eval (ProbComp.sampleDyadicIndex bound)).bind f) true := by
  rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (⟨t, lt_trans ht (Probability.lt_dyadicSize bound)⟩ :
    Fin (dyadicSize bound)))
  simp [PMF.uniformOfFintype_apply]

private theorem bind_apply_le_const_mul {α : Type} (μ : PMF α) (f g : α → PMF Bool)
    (C : ℝ≥0∞) (h : ∀ a ∈ μ.support, f a true ≤ C * g a true) :
    (μ.bind f) true ≤ C * (μ.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : μ a = 0
  · simp [ha]
  · have hm : a ∈ μ.support := ha
    calc μ a * f a true ≤ μ a * (C * g a true) := mul_le_mul_of_nonneg_left (h a hm) (by positivity)
      _ = C * (μ a * g a true) := mul_left_comm _ _ _

private theorem lsagVerifyWord_mapM_singleton_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (fg : WordLSAGForge)
    (tbl : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) tbl).map (fun r => (r.1, r.2)) =
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      ([fg].mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) tbl).map
      (fun r => (r.1.all id, r.2)) := by
  have hm : ([fg].mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig) =
      (fun b => [b]) <$> F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig := by
    simp [List.mapM_cons, List.mapM_nil, bind_pure_comp]
  rw [hm, ProbOracleComp.runWith_map, PMF.map_comp]
  dsimp only [Function.comp_def, Prod.map]
  simp only [id_eq, List.all_cons, List.all_nil, Bool.and_true]

private theorem lsagTypedVerifyList_accept_eq (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} (sigsOf : Out → List WordLSAGForge)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (verOkOf : Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (haccEq : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver))
    (hverEq : ∀ out m d hWord tbl,
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        tbl).map (fun r => (r.1.all id, r.2)))
    (d : F.Desc) (m : ℕ) (hWord : List Bool) (pkList : List (List Bool))
    (out : Out) (runSt : WordLSAGForkState) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
      (verifyProg out m d hWord) (lsagForkEraseState runSt).table).bind
        (fun ver => PMF.pure (accept d pkList out (lsagForkEraseState runSt) ver.1)) =
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
      (F.lsagTypedVerifyList d m hWord runSt.table runSt.hashCount (sigsOf out))).bind
        (fun ver => PMF.pure (acceptBool d pkList out (lsagForkEraseState runSt) ver.1)) := by
  have hver := F.lsagTypedVerifyList_interpret_eq d m hWord (sigsOf out)
    true runSt.table runSt.hashCount
  have hver2 := (hverEq out m d hWord (runSt.table.map fun e => (e.point, e.ans))).symm
  have htab : (lsagForkEraseState runSt).table = runSt.table.map (fun e => (e.point, e.ans)) :=
    rfl
  have hmap1 :
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) (lsagForkEraseState runSt).table).bind
        (fun ver => PMF.pure (accept d pkList out (lsagForkEraseState runSt) ver.1)) =
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) (lsagForkEraseState runSt).table).map
          (fun r => (verOkOf r.1, r.2))).bind
        (fun ver => PMF.pure (acceptBool d pkList out (lsagForkEraseState runSt) ver.1)) := by
    simp only [PMF.bind_map, Function.comp_def, haccEq]
  have hrhs :
      (PMF.map (fun r => (true && r.1.all id, r.2))
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
          (runSt.table.map fun e => (e.point, e.ans)))).bind
        (fun ver => PMF.pure (acceptBool d pkList out (lsagForkEraseState runSt) ver.1)) =
      (OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
        (F.lsagTypedVerifyList d m hWord runSt.table runSt.hashCount (sigsOf out))).bind
          (fun ver => PMF.pure (acceptBool d pkList out (lsagForkEraseState runSt) ver.1)) := by
    dsimp only [lsagTypedVerifyList]
    rw [← hver, PMF.bind_map]
    rfl
  simp only [Bool.true_and] at hrhs
  rw [hmap1, htab, ← hver2, hrhs]

private def lsagGameCoreProg (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify : ℕ)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    OracleComp (fun _ : List Bool => BitString m) Bool := do
  let ctx := F.lsagTypedSeedCtx n maxVerify s
  let run ← (OracleComp.interpret
    (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
    (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
    (F.lsagReplayCore machine c dm pubC pubD ctx s.tape)).run ⟨[], [], [], 0, 0, 0⟩
  let out := decOut.decode run.1
  let sigs := sigsOf out
  if decide (run.1 = encOut out) && decide (lsagTotalVerifyLen sigs ≤ maxVerify) then
    let ver ← F.lsagTypedVerifyList ctx.desc m ctx.tagBase run.2.table run.2.hashCount sigs
    return acceptBool ctx.desc ctx.pkList out (lsagForkEraseState run.2) ver.1
  else
    return false

private theorem isQueryBounded_lsagGameCoreProg (F : DecodablePrimeOrderGroupFamily)
    {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv maxVerify : ℕ)
    (hadv : c * (pubC * (n + 1) ^ pubD + 1) ^ dm ≤ Q_adv)
    (s : LSAGTypedSeed F m ringSize Q_adv) :
    (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n m ringSize
      Q_adv maxVerify s).IsQueryBounded (Q_adv + maxVerify) := by
  unfold lsagGameCoreProg
  set ctx := F.lsagTypedSeedCtx n maxVerify s
  have hrep : ((OracleComp.interpret
        (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
        (F.lsagTypedForkStep ctx (List.ofFn s.simBanks) m)
        (F.lsagReplayCore machine c dm pubC pubD ctx s.tape)).run
      ⟨[], [], [], 0, 0, 0⟩).IsQueryBounded Q_adv :=
    ((F.isQueryBounded_lsagReplayCore machine c dm pubC pubD ctx s.tape).mono hadv).run_interpret
      (fun q st => F.isQueryBounded_lsagTypedForkStep ctx (List.ofFn s.simBanks) m q st)
      ⟨[], [], [], 0, 0, 0⟩
  refine hrep.bind fun run => ?_
  dsimp only
  split_ifs with hguard
  · have hle : lsagTotalVerifyLen (sigsOf (decOut.decode run.1)) ≤ maxVerify := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      exact hguard.2
    exact ((F.isQueryBounded_lsagTypedVerifyList _ m _ run.2.table run.2.hashCount _).mono
      hle).bind fun _ => .pure _ 0
  · exact .pure _ maxVerify

private theorem lsag_interpret_gameCoreProg_eq (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (verOkOf : Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (haccEq : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver))
    (hverEq : ∀ out m d hWord tbl,
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        tbl).map (fun r => (r.1.all id, r.2)))
    (hlenVer : ∀ out, lsagTotalVerifyLen (sigsOf out) ≤ (encOut out).length)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (n m ringSize ringMax : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        (BitString.uniformList (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
          1) ^ dm)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (d : F.Desc) (beta : ZMod (F.order d))
    (sks : Fin ringSize → ZMod (F.order d))
    (hlen : (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
      List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubC * (n + 1) ^ pubD)
    (hqSat : ∀ tape, (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
        (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
          LSAGTypedSeed F m ringSize (c * (pubC * (n + 1) ^ pubD + 1) ^ dm))) tape).QueriesSatisfy
      (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let hWord := F.encode d (beta • F.generator d)
    let pkList := List.ofFn fun i : Fin ringSize => F.encode d (sks i • F.generator d)
    ((ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind fun res =>
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg res.1 m d hWord) res.2.table).bind fun ver =>
        PMF.pure (accept d pkList res.1 res.2 ver.1)) =
    ((BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
        OracleComp.interpret (fun _ => PMF.uniformOfFintype (BitString m))
          (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n m ringSize
            Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, 0, 0⟩)) := by
  intro Q_adv hWord pkList
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let ctx0 := F.lsagTypedSeedCtx n Q_adv
    (⟨d, beta, sks, [], fun _ => ⟨[], []⟩, 0, 0⟩ : LSAGTypedSeed F m ringSize Q_adv)
  have hbetaEq : (beta.val : ZMod (F.order d)) = beta := ZMod.natCast_zmod_val beta
  have hcore' := F.lsagReplayCore_guard_eq_program decOut machine c dm pubC pubD ctx0
    (fun Store oracle s => hrun _ rfl (by
      simpa [ctx0, lsagTypedSeedCtx, hWord, pkList, hbetaEq] using hlen) Store oracle s)
    (by simpa [ctx0, lsagTypedSeedCtx, hWord, pkList, hbetaEq] using hlen)
  have htbEq : ctx0.tagBase = hWord := rfl
  have hpkEq : ctx0.pkList = pkList := rfl
  have hroEq :
      F.lsagIdealROHandler ctx0.desc ctx0.chalBits ctx0.tagBase ctx0.pkList
        (ctx0.beta : ZMod (F.order ctx0.desc)) =
      F.lsagIdealROHandler d m hWord pkList beta := by
    dsimp only [ctx0, lsagTypedSeedCtx] at htbEq hpkEq ⊢
    rw [htbEq, hpkEq]
    congr 1
  rw [hroEq] at hcore'
  dsimp only [ctx0, lsagTypedSeedCtx] at hcore'
  change ((ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta)
      (program (n, ⟨d, hWord, pkList⟩)) {}).bind _) = _
  rw [hcore', PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Prod.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
  have hbank := F.lsag_idealRO_eq_bankReplay (m := m) ctx0 beta
    (by simp [ctx0, lsagTypedSeedCtx])
    (F.isQueryBounded_lsagReplayCore machine c dm pubC pubD ctx0 tape) (hqSat tape)
  simp only [ctx0, lsagTypedSeedCtx] at hbank
  rw [← hbank, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Prod.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun simBanks hsim => ?_
  simp only [lsagGameCoreProg, lsagTypedSeedCtx, OracleComp.interpret_bind,
    PMF.monad_bind_eq_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun run hrunRun => ?_
  have hmemRun : (run.1, lsagForkEraseState run.2) ∈
      (ProbOracleComp.runWith (F.lsagIdealROHandler d m hWord pkList beta)
        (OracleComp.interpret (fun q => ProbOracleComp.query q)
          (F.lsagReplayCore machine c dm pubC pubD ctx0 tape)) {}).support := by
    dsimp only [ctx0, lsagTypedSeedCtx, hWord, pkList]
    rw [← hbank]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨simBanks, hsim,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨run, hrunRun, rfl⟩⟩
  obtain ⟨hrawEq, hrawLen⟩ := F.lsagReplayCore_ideal_support_enc decOut machine c dm pubC pubD
    ctx0
    (fun Store oracle s => hrun _ rfl
      (by simpa [ctx0, lsagTypedSeedCtx, hWord, pkList, ZMod.natCast_zmod_val] using hlen)
      Store oracle s)
    (by simpa [ctx0, lsagTypedSeedCtx, hWord, pkList, ZMod.natCast_zmod_val] using hlen)
    tape htape run.1 (lsagForkEraseState run.2) (by rwa [hroEq])
  have hguardTrue : (decide (run.1 = encOut (decOut.decode run.1)) &&
      decide (lsagTotalVerifyLen (sigsOf (decOut.decode run.1)) ≤ Q_adv)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [ctx0, lsagTypedSeedCtx] at hrawLen
    exact ⟨hrawEq, (hlenVer (decOut.decode run.1)).trans (by simpa [← hrawEq] using hrawLen)⟩
  simp only [hguardTrue, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  dsimp only [id_eq, hWord, pkList]
  exact F.lsagTypedVerifyList_accept_eq sigsOf verifyProg verOkOf accept acceptBool haccEq
    hverEq d m hWord pkList (decOut.decode run.1) run.2

private noncomputable def lsagTypedForkSeedPMF (F : DecodablePrimeOrderGroupFamily)
    (setup : PMF F.Desc) (m ringSize Q_adv ringMax maxVerify Q_fork : ℕ) :
    PMF (LSAGTypedSeed F m ringSize Q_adv) := do
  let d ← setup
  let beta ← PMF.uniformOfFintype (ZMod (F.order d))
  let sks ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize
  let tape ← BitString.uniformList Q_adv
  let simBanks ← PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv
  let kStarGuess ← ProbComp.eval (ProbComp.sampleDyadicIndex maxVerify)
  let qNextGuess ← ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)
  return ⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩

private theorem lsagForkStep_congr_guess (F : DecodablePrimeOrderGroupFamily)
    {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (banks : WordLSAGForkBanks) (req : Bool × List Bool) (st : WordLSAGForkState) :
    F.lsagForkStep ctx1 banks req st = F.lsagForkStep ctx2 banks req st := by
  cases ctx1; cases ctx2; dsimp only at hd ht hp hb; subst hd ht hp hb
  unfold lsagForkStep; rfl

private theorem lsagDetRun_congr_guess (F : DecodablePrimeOrderGroupFamily)
    {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (banks : WordLSAGForkBanks) {α : Type}
    (prog : OracleComp (fun _ : Bool × List Bool => List Bool) α) (st : WordLSAGForkState) :
    F.lsagDetRun ctx1 banks prog st = F.lsagDetRun ctx2 banks prog st := by
  induction prog generalizing st with
  | pure a => rfl
  | liftBind q cont ih =>
    simp only [lsagDetRun]
    rw [F.lsagForkStep_congr_guess hd ht hp hb]
    exact ih _ _

private theorem lsagSelectTarget_congr_guess (F : DecodablePrimeOrderGroupFamily) (isLink : Bool)
    {ctx1 ctx2 : WordLSAGForkContext F}
    (hd : ctx1.desc = ctx2.desc) (ht : ctx1.tagBase = ctx2.tagBase)
    (hp : ctx1.pkList = ctx2.pkList) (hb : ctx1.beta = ctx2.beta)
    (rawOut : List Bool) (st : WordLSAGForkState) :
    F.lsagSelectTarget isLink ctx1 rawOut st = F.lsagSelectTarget isLink ctx2 rawOut st := by
  cases ctx1; cases ctx2; dsimp only at hd ht hp hb; subst hd ht hp hb
  unfold lsagSelectTarget; rfl

private theorem lsag_gameCoreProg_det_sel (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (hselAcc : ∀ ctx out st,
      (∀ fg ∈ sigsOf out,
        F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
      acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
      let sel := F.lsagSelectTarget isLink ctx (encOut out) st
      sel.1 = true ∧ sel.2.1 = sigsOf out ∧ 0 < sel.2.2.ring.length)
    (haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ) (hqFork : Q_adv + Q_adv + 1 = Q_fork)
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin ringSize → ZMod (F.order d))
    (tape : List Bool) (simBanks : Fin Q_adv → WordLSAGSignBank)
    (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv
        (⟨d, beta, sks, tape, simBanks, 0, 0⟩ : LSAGTypedSeed F m ringSize Q_adv))
      tape).IsQueryBounded Q_adv)
    (hcore : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n m ringSize
        Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, 0, 0⟩)
      (List.ofFn ansVec)).1 = true) :
    let defaultAns : BitString m := fun _ => false
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let ctx0 := F.lsagTypedSeedCtx n Q_adv
      (⟨d, beta, sks, tape, simBanks, 0, 0⟩ : LSAGTypedSeed F m ringSize Q_adv)
    let detRun := F.lsagDetRun ctx0 ⟨List.ofFn simBanks, answers⟩
      (F.lsagReplayCore machine c dm pubC pubD ctx0 tape) ⟨[], [], [], 0, 0, 0⟩
    let ver := F.lsagVerifyListDet ctx0.desc m ctx0.tagBase answers
      detRun.2.table detRun.2.hashCount (sigsOf (decOut.decode detRun.1))
    let sel := F.lsagSelectTarget isLink ctx0 detRun.1 detRun.2
    let r0 := OracleComp.runWithAnswers defaultAns ((OracleComp.interpret
      (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
      (F.lsagTypedForkStep ctx0 (List.ofFn simBanks) m)
      (F.lsagReplayCore machine c dm pubC pubD ctx0 tape)).run ⟨[], [], [], 0, 0, 0⟩)
      (List.ofFn ansVec)
    let rv := OracleComp.runWithAnswers defaultAns
      (List.foldlM (F.lsagTypedVerifyOne ctx0.desc m ctx0.tagBase)
        (true, detRun.2.table, detRun.2.hashCount) (sigsOf (decOut.decode detRun.1)))
      (List.drop r0.2.length (List.ofFn ansVec))
    detRun.1 = encOut (decOut.decode detRun.1) ∧
      lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) ≤ Q_adv ∧
      detRun.2.hashCount ≤ 0 + Q_adv ∧ ver.1 = true ∧ sel.1 = true ∧
      sel.2.1 = sigsOf (decOut.decode detRun.1) ∧ 0 < sel.2.2.ring.length ∧ rv.1 = ver ∧
      LSAGTableQuerySpec (r0.2 ++ rv.2) answers rv.1.2.1 rv.1.2.2 ∧
      rv.1.2.2 ≤ detRun.2.hashCount + lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) := by
  intro defaultAns answers ctx0 detRun ver sel r0 rv
  obtain ⟨hr1Eq, _, hr1Cnt⟩ := F.lsagReplayCore_runWithAnswers ctx0 (List.ofFn simBanks)
    ansVec (F.lsagReplayCore machine c dm pubC pubD ctx0 tape) Q_adv hadv
    ⟨[], [], [], 0, 0, 0⟩ [] ⟨rfl, Nat.zero_le _, fun _ h _ => by cases h⟩
    (by change 0 + Q_adv ≤ Q_fork; omega)
  simp only [List.length_nil, List.drop_zero] at hr1Eq
  dsimp only [lsagGameCoreProg] at hcore
  rw [OracleComp.runWithAnswers_bind] at hcore
  change (OracleComp.runWithAnswers defaultAns (let run := r0.1; let out := decOut.decode run.1
    let sigs := sigsOf out
    if decide (run.1 = encOut out) && decide (lsagTotalVerifyLen sigs ≤ Q_adv) then do
      let ver ← F.lsagTypedVerifyList ctx0.desc m ctx0.tagBase run.2.table run.2.hashCount sigs
      return acceptBool ctx0.desc ctx0.pkList out (lsagForkEraseState run.2) ver.1
    else return false) _).1 = true at hcore
  have hr0Eq : r0.1 = detRun := hr1Eq
  have hr1Cnt' : detRun.2.hashCount ≤ 0 + Q_adv := hr0Eq ▸ hr1Cnt
  rw [hr0Eq] at hcore
  dsimp only at hcore
  split_ifs at hcore with hguard
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    rcases hguard with ⟨hrawEq, hlenVer⟩
    rw [OracleComp.runWithAnswers_bind] at hcore
    obtain ⟨hvEq, hvSpec, hvCnt⟩ := F.lsagTypedVerifyList_runWithAnswers ctx0.desc ctx0.tagBase
      ansVec (sigsOf (decOut.decode detRun.1)) true detRun.2.table detRun.2.hashCount r0.2
      (hr0Eq ▸ (F.lsagReplayCore_runWithAnswers ctx0 (List.ofFn simBanks) ansVec
        (F.lsagReplayCore machine c dm pubC pubD ctx0 tape) Q_adv hadv ⟨[], [], [], 0, 0, 0⟩ []
        ⟨rfl, Nat.zero_le _, fun _ h _ => by cases h⟩
        (by change 0 + Q_adv ≤ Q_fork; omega)).2.1) (by omega)
    simp only [lsagTypedVerifyList] at hcore; rw [hvEq] at hcore
    rw [OracleComp.runWithAnswers_pure] at hcore; dsimp only at hcore
    have hcoreVer : acceptBool ctx0.desc ctx0.pkList (decOut.decode detRun.1)
        (lsagForkEraseState detRun.2) ver.1 = true := by
      simpa only [ver, lsagVerifyListDet, answers] using hcore
    have hver1 : ver.1 = true := by
      cases h : ver.1
      · rw [h, haccFalse] at hcoreVer; exact absurd hcoreVer Bool.false_ne_true
      · rfl
    have hacc1 : acceptBool ctx0.desc ctx0.pkList (decOut.decode detRun.1)
        (lsagForkEraseState detRun.2) true = true := by simpa only [hver1] using hcoreVer
    have hfmt : ∀ fg ∈ sigsOf (decOut.decode detRun.1),
        F.lsagVerifyFormat ctx0.desc m ctx0.tagBase fg.ring fg.sig = true := fun fg hfg =>
      (F.lsagVerifyListDet_mem_spec ctx0.desc m ctx0.tagBase answers
        (sigsOf (decOut.decode detRun.1)) detRun.2.table detRun.2.hashCount
        (by simp [answers, List.length_ofFn]; omega) hver1 hfg).1
    have hselAll := hselAcc ctx0 (decOut.decode detRun.1) detRun.2 hfmt hacc1
    rw [← hrawEq] at hselAll
    exact ⟨hrawEq, hlenVer, hr1Cnt', hver1, hselAll.1, hselAll.2.1, hselAll.2.2,
      by simpa [ver, lsagTypedVerifyList, lsagVerifyListDet, defaultAns, answers] using hvEq,
      hvSpec, hvCnt⟩
  · rw [OracleComp.runWithAnswers_pure] at hcore; exact False.elim (Bool.false_ne_true hcore)

private theorem lsag_gameCoreProg_argmax_witness (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ) (hqFork : Q_adv + Q_adv + 1 = Q_fork)
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin ringSize → ZMod (F.order d))
    (tape : List Bool) (simBanks : Fin Q_adv → WordLSAGSignBank)
    (ansVec : Fin Q_fork → BitString m) :
    let ctx0 := F.lsagTypedSeedCtx n Q_adv
      (⟨d, beta, sks, tape, simBanks, 0, 0⟩ : LSAGTypedSeed F m ringSize Q_adv)
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let detRun := F.lsagDetRun ctx0 ⟨List.ofFn simBanks, answers⟩
      (F.lsagReplayCore machine c dm pubC pubD ctx0 tape) ⟨[], [], [], 0, 0, 0⟩
    let ver := F.lsagVerifyListDet ctx0.desc m ctx0.tagBase answers detRun.2.table
      detRun.2.hashCount (sigsOf (decOut.decode detRun.1))
    let sel := F.lsagSelectTarget isLink ctx0 detRun.1 detRun.2
    ∀ (r0Len : ℕ),
      detRun.2.hashCount ≤ 0 + Q_adv →
      lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) ≤ Q_adv →
      ver.1 = true → sel.1 = true →
      sel.2.1 = sigsOf (decOut.decode detRun.1) → 0 < sel.2.2.ring.length →
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (List.foldlM (F.lsagTypedVerifyOne ctx0.desc m ctx0.tagBase)
          (true, detRun.2.table, detRun.2.hashCount) (sigsOf (decOut.decode detRun.1)))
        (List.drop r0Len (List.ofFn ansVec))).1 = ver →
      LSAGTableQuerySpec ((OracleComp.runWithAnswers (fun _ : Fin m => false)
        ((OracleComp.interpret
          (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
          (F.lsagTypedForkStep ctx0 (List.ofFn simBanks) m)
          (F.lsagReplayCore machine c dm pubC pubD ctx0 tape)).run ⟨[], [], [], 0, 0, 0⟩)
        (List.ofFn ansVec)).2 ++ (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (List.foldlM (F.lsagTypedVerifyOne ctx0.desc m ctx0.tagBase)
          (true, detRun.2.table, detRun.2.hashCount) (sigsOf (decOut.decode detRun.1)))
        (List.drop r0Len (List.ofFn ansVec))).2) answers ver.2.1 ver.2.2 →
      ver.2.2 ≤ detRun.2.hashCount + lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) →
      let wc := F.lsagWalkTags ver.2.1 ctx0.desc m ctx0.tagBase sel.2.2
      let kStar := lsagArgmaxTag wc.1
      let maxTag := wc.1.getD kStar 0
      let qNextTag := wc.1.getD ((kStar + 1) % sel.2.2.ring.length) 0
      kStar < Q_adv ∧ qNextTag - 1 < Q_fork ∧ 0 < maxTag ∧ 0 < qNextTag ∧
        qNextTag ≤ maxTag ∧ maxTag ≤ ver.2.2 := by
  intro ctx0 answers detRun ver sel r0Len _hr1Cnt hlenVer hver1 hsel1 hsel2 hringPos hvEq'
    hvSpec _hvCnt
  have hmem := F.lsagVerifyListDet_mem_spec ctx0.desc m ctx0.tagBase answers
    (sigsOf (decOut.decode detRun.1)) detRun.2.table detRun.2.hashCount
    (by simp [answers, List.length_ofFn]; omega) hver1
    (by rw [← hsel2]; exact F.lsagSelectTarget_mem isLink ctx0 detRun.1 detRun.2 hsel1)
  set wc := F.lsagWalkTags ver.2.1 ctx0.desc m ctx0.tagBase sel.2.2
  set kStar := lsagArgmaxTag wc.1
  set maxTag := wc.1.getD kStar 0
  set nextIdx := (kStar + 1) % sel.2.2.ring.length
  set qNextTag := wc.1.getD nextIdx 0
  have hwcLen : wc.1.length = sel.2.2.ring.length := hmem.2.1
  have hklt : kStar < sel.2.2.ring.length := hwcLen ▸ lsagArgmaxTag_lt (by omega)
  have hkAdv : kStar < Q_adv := hklt.trans_le
    ((ring_length_le_lsagTotalVerifyLen_of_mem (F.lsagSelectTarget_mem isLink ctx0 detRun.1
      detRun.2 hsel1)).trans (by rw [hsel2]; exact hlenVer))
  have hinv : F.LSAGZeroTagInv ctx0 detRun.2 :=
    F.lsagDetRun_zeroTagInv ctx0 ⟨List.ofFn simBanks, answers⟩ _ ⟨[], [], [], 0, 0, 0⟩
      (fun _ h _ => by cases h)
  obtain ⟨eMax, heMaxF, heMaxTag, _⟩ := hmem.2.2.2 kStar hklt
  obtain ⟨eNext, heNextF, heNextTag, _⟩ := hmem.2.2.2 nextIdx (Nat.mod_lt _ hringPos)
  have hcb : ctx0.chalBits = m := rfl
  have hposTag : ∀ {idx : ℕ} {e : WordLSAGForkEntry},
      List.find? (fun y => y.point == F.lsagStepPt ctx0.desc ctx0.tagBase sel.2.2
        (wc.2.getD idx []) idx) ver.2.1 = some e → wc.1.getD idx 0 = e.tag → 0 < e.tag := by
    intro idx e heF heTag
    have hf := List.find?_some heF
    rw [beq_iff_eq] at hf
    exact F.lsag_entry_tag_pos_of_sel isLink ctx0 detRun.1 detRun.2 hinv answers hsel1
      (by simpa [ver, sel, hsel2, hcb] using List.mem_of_find?_eq_some heF)
      (by simpa [wc, ver, sel, hsel2, hcb] using hf)
  have hposMax : 0 < maxTag := by
    rw [show maxTag = eMax.tag from heMaxTag]
    exact hposTag heMaxF heMaxTag
  have hposNext : 0 < qNextTag := by
    rw [show qNextTag = eNext.tag from heNextTag]
    exact hposTag heNextF heNextTag
  have hqnLe : qNextTag ≤ maxTag :=
    lsagArgmaxTag_getD_ge nextIdx (by rw [hwcLen]; exact Nat.mod_lt _ hringPos)
  have hmaxVer : maxTag ≤ ver.2.2 := by
    dsimp only [maxTag, wc, ver] at hposMax ⊢
    rw [heMaxTag]
    have heMaxM' : eMax ∈ (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (List.foldlM (F.lsagTypedVerifyOne ctx0.desc m ctx0.tagBase)
          (true, detRun.2.table, detRun.2.hashCount) (sigsOf (decOut.decode detRun.1)))
        (List.drop r0Len (List.ofFn ansVec))).1.2.1 := by
      simpa [hvEq'] using List.mem_of_find?_eq_some heMaxF
    rw [hvEq'] at heMaxM'
    have hspecMax := (hvSpec.2.2 eMax heMaxM' (by rwa [heMaxTag] at hposMax)).2.1
    rw [← hvSpec.1] at hspecMax
    simpa [hvEq'] using hspecMax
  have hqnFork : (wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) 0) - 1 < Q_fork := by
    dsimp only [qNextTag, nextIdx, kStar, maxTag] at hposNext hqnLe hmaxVer ⊢
    omega
  exact ⟨hkAdv, hqnFork, hposMax, hposNext, hqnLe, hmaxVer⟩

private theorem lsag_forkProg_valid_of_argmax (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ) (hqFork : Q_adv + Q_adv + 1 = Q_fork)
    (d : F.Desc) (beta : ZMod (F.order d)) (sks : Fin ringSize → ZMod (F.order d))
    (tape : List Bool) (simBanks : Fin Q_adv → WordLSAGSignBank)
    (ansVec : Fin Q_fork → BitString m) :
    let s0 : LSAGTypedSeed F m ringSize Q_adv := ⟨d, beta, sks, tape, simBanks, 0, 0⟩
    let ctx0 := F.lsagTypedSeedCtx n Q_adv s0
    let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
    let detRun := F.lsagDetRun ctx0 ⟨List.ofFn simBanks, answers⟩
      (F.lsagReplayCore machine c dm pubC pubD ctx0 tape) ⟨[], [], [], 0, 0, 0⟩
    let ver := F.lsagVerifyListDet ctx0.desc m ctx0.tagBase answers detRun.2.table
      detRun.2.hashCount (sigsOf (decOut.decode detRun.1))
    let sel := F.lsagSelectTarget isLink ctx0 detRun.1 detRun.2
    let wc := F.lsagWalkTags ver.2.1 ctx0.desc m ctx0.tagBase sel.2.2
    let kStar := lsagArgmaxTag wc.1
    let maxTag := wc.1.getD kStar 0
    let nextIdx := (kStar + 1) % sel.2.2.ring.length
    let qNextTag := wc.1.getD nextIdx 0
    (F.lsagReplayCore machine c dm pubC pubD ctx0 tape).IsQueryBounded Q_adv →
    lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) ≤ Q_adv →
    detRun.2.hashCount ≤ 0 + Q_adv →
    ver.2.2 ≤ detRun.2.hashCount + lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) →
    ver.1 = true → sel.1 = true →
    sel.2.1 = sigsOf (decOut.decode detRun.1) → 0 < sel.2.2.ring.length →
    0 < maxTag → 0 < qNextTag → qNextTag ≤ maxTag → maxTag ≤ ver.2.2 →
    let s : LSAGTypedSeed F m ringSize Q_adv :=
      ⟨d, beta, sks, tape, simBanks, kStar, qNextTag - 1⟩
    let rw := OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
      (List.ofFn ansVec)
    (OracleComp.validIndex Q_fork rw.2.length (OracleComp.forkNamedPosition rw)).isSome =
      true := by
  intro s0 ctx0 answers detRun ver sel wc kStar maxTag nextIdx qNextTag hadv hlenVer hr1Cnt
    hvCnt hver1 hsel1 hsel2 hringPos hposMax hposNext _hqnLe hmaxVer
  let defaultAns : BitString m := fun _ => false
  set s : LSAGTypedSeed F m ringSize Q_adv := ⟨d, beta, sks, tape, simBanks, kStar, qNextTag - 1⟩
  have hadv' : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv s) tape).IsQueryBounded Q_adv := by
    dsimp only [lsagReplayCore, lsagTypedSeedCtx, ctx0, s0, s] at hadv ⊢; exact hadv
  obtain ⟨_, _, hcoreBody⟩ := F.lsagTypedForkCore_runWithAnswers isLink machine c dm pubC pubD n m
    ringSize Q_adv Q_adv Q_fork s ansVec hadv' (by omega)
  have hselSame : F.lsagSelectTarget isLink (F.lsagTypedSeedCtx n Q_adv s) detRun.1 detRun.2 =
      sel :=
    F.lsagSelectTarget_congr_guess isLink (ctx1 := F.lsagTypedSeedCtx n Q_adv s) (ctx2 := ctx0)
      rfl rfl rfl rfl detRun.1 detRun.2
  have hdetSame : F.lsagDetRun (F.lsagTypedSeedCtx n Q_adv s) ⟨List.ofFn simBanks, answers⟩
      (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n Q_adv s) tape)
      ⟨[], [], [], 0, 0, 0⟩ = detRun :=
    F.lsagDetRun_congr_guess (ctx1 := F.lsagTypedSeedCtx n Q_adv s) (ctx2 := ctx0)
      rfl rfl rfl rfl _ _ _
  have hguardS : (sel.1 && decide (0 < sel.2.2.ring.length) &&
      decide (lsagTotalVerifyLen sel.2.1 ≤ Q_adv)) = true := by
    simp [hsel1, hringPos, hsel2, hlenVer]
  rw [hdetSame, hselSame] at hcoreBody
  simp only [hguardS, ↓reduceIte] at hcoreBody
  rcases hcoreBody with ⟨hcore1, hverEqCnt⟩
  have hverEqCnt' : ver.2.2 = (OracleComp.runWithAnswers defaultAns
      (F.lsagTypedForkCore isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
      (List.ofFn ansVec)).2.length := by
    simpa only [ver, answers, hsel2, s, ctx0, lsagTypedSeedCtx] using hverEqCnt
  dsimp only [lsagTypedForkProg]; rw [OracleComp.runWithAnswers_bind, hcore1]
  have hcond : (ver.1 && decide (kStar == kStar) && decide (0 < maxTag) &&
      decide (0 < qNextTag) && decide (qNextTag - 1 == qNextTag - 1)) = true := by
    simp [hver1, hposMax, hposNext]
  dsimp only; split_ifs with hif
  · simp only [OracleComp.runWithAnswers_pure, List.append_nil,
      OracleComp.forkNamedPosition, OracleComp.validIndex, Option.bind_some]
    split_ifs with hlt
    · rfl
    · exfalso; apply hlt
      exact ⟨by simpa only [maxTag, kStar, wc, ver, answers, hsel2, s, ctx0, s0,
          lsagTypedSeedCtx] using (by omega : maxTag - 1 < Q_fork),
        by simpa only [maxTag, kStar, wc, ver, answers, hsel2, s, ctx0, s0, lsagTypedSeedCtx,
            defaultAns] using
          (by omega : maxTag - 1 < (OracleComp.runWithAnswers defaultAns
            (F.lsagTypedForkCore isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
            (List.ofFn ansVec)).2.length)⟩
  · exfalso; apply hif
    simpa only [maxTag, qNextTag, kStar, nextIdx, wc, ver, answers, hsel2, s, ctx0, s0,
      lsagTypedSeedCtx] using hcond

private theorem lsag_gameCoreProg_runWithAnswers_to_fork (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (hselAcc : ∀ ctx out st,
      (∀ fg ∈ sigsOf out,
        F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
      acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
      let sel := F.lsagSelectTarget isLink ctx (encOut out) st
      sel.1 = true ∧ sel.2.1 = sigsOf out ∧ 0 < sel.2.2.ring.length)
    (haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ)
    (hqFork : Q_adv + Q_adv + 1 = Q_fork)
    (d : F.Desc) (_hmOrd : 2 ^ m ≤ F.order d)
    (beta : ZMod (F.order d)) (sks : Fin ringSize → ZMod (F.order d))
    (tape : List Bool) (simBanks : Fin Q_adv → WordLSAGSignBank)
    (ansVec : Fin Q_fork → BitString m)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv
        (⟨d, beta, sks, tape, simBanks, 0, 0⟩ : LSAGTypedSeed F m ringSize Q_adv))
      tape).IsQueryBounded Q_adv)
    (hcore : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n m ringSize
        Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, 0, 0⟩)
      (List.ofFn ansVec)).1 = true) :
    ∃ (kStar qNextIdx : ℕ), kStar < Q_adv ∧ qNextIdx < Q_fork ∧
      let s : LSAGTypedSeed F m ringSize Q_adv := ⟨d, beta, sks, tape, simBanks, kStar, qNextIdx⟩
      let rw := OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
        (List.ofFn ansVec)
      (OracleComp.validIndex Q_fork rw.2.length (OracleComp.forkNamedPosition rw)).isSome =
        true := by
  let defaultAns : BitString m := fun _ => false
  let answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ansVec i)
  let s0 : LSAGTypedSeed F m ringSize Q_adv := ⟨d, beta, sks, tape, simBanks, 0, 0⟩
  let ctx0 := F.lsagTypedSeedCtx n Q_adv s0
  let detRun := F.lsagDetRun ctx0 ⟨List.ofFn simBanks, answers⟩
    (F.lsagReplayCore machine c dm pubC pubD ctx0 tape) ⟨[], [], [], 0, 0, 0⟩
  let ver := F.lsagVerifyListDet ctx0.desc m ctx0.tagBase answers
    detRun.2.table detRun.2.hashCount (sigsOf (decOut.decode detRun.1))
  let sel := F.lsagSelectTarget isLink ctx0 detRun.1 detRun.2
  let r0 := OracleComp.runWithAnswers defaultAns ((OracleComp.interpret
    (m := StateT WordLSAGForkState (OracleComp (fun _ : List Bool => BitString m)))
    (F.lsagTypedForkStep ctx0 (List.ofFn s0.simBanks) m)
    (F.lsagReplayCore machine c dm pubC pubD ctx0 tape)).run ⟨[], [], [], 0, 0, 0⟩)
    (List.ofFn ansVec)
  obtain ⟨_, hlenVer, hr1Cnt', hver1, hsel1, hsel2, hringPos, hvEq', hvSpec, hvCnt⟩ :=
    F.lsag_gameCoreProg_det_sel isLink decOut sigsOf acceptBool hselAcc haccFalse machine c dm
      pubC pubD n m ringSize Q_adv Q_fork hqFork d beta sks tape simBanks ansVec hadv hcore
  have hvSpec' : LSAGTableQuerySpec (r0.2 ++ (OracleComp.runWithAnswers defaultAns
      (List.foldlM (F.lsagTypedVerifyOne ctx0.desc m ctx0.tagBase)
        (true, detRun.2.table, detRun.2.hashCount) (sigsOf (decOut.decode detRun.1)))
      (List.drop r0.2.length (List.ofFn ansVec))).2) answers ver.2.1 ver.2.2 := by
    dsimp only [r0, ctx0, detRun, answers, lsagTypedSeedCtx, s0, ver, defaultAns] at hvEq' ⊢
    rw [← hvEq']
    exact hvSpec
  have hvCnt' : ver.2.2 ≤
      detRun.2.hashCount + lsagTotalVerifyLen (sigsOf (decOut.decode detRun.1)) := by
    simpa only [hvEq'] using hvCnt
  obtain ⟨hkAdv, hqnFork, hposMax, hposNext, hqnLe, hmaxVer⟩ :=
    F.lsag_gameCoreProg_argmax_witness isLink decOut sigsOf machine c dm pubC pubD n m ringSize
      Q_adv Q_fork hqFork d beta sks tape simBanks ansVec r0.2.length hr1Cnt' hlenVer hver1 hsel1
      hsel2 hringPos hvEq' hvSpec' hvCnt'
  set wc := F.lsagWalkTags ver.2.1 ctx0.desc m ctx0.tagBase sel.2.2
  set kStar := lsagArgmaxTag wc.1
  set qNextTag := wc.1.getD ((kStar + 1) % sel.2.2.ring.length) 0
  exact ⟨kStar, qNextTag - 1, hkAdv, hqnFork,
    F.lsag_forkProg_valid_of_argmax isLink decOut sigsOf machine c dm pubC pubD n m ringSize Q_adv
      Q_fork hqFork d beta sks tape simBanks ansVec hadv hlenVer hr1Cnt' hvCnt' hver1 hsel1 hsel2
      hringPos hposMax hposNext hqnLe hmaxVer⟩

private theorem lsag_idealGame_eq_runWithAnswers (F : DecodablePrimeOrderGroupFamily)
    {Out Ver : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (verOkOf : Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (haccEq : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver))
    (hverEq : ∀ out m d hWord tbl,
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        tbl).map (fun r => (r.1.all id, r.2)))
    (hlenVer : ∀ out, lsagTotalVerifyLen (sigsOf out) ≤ (encOut out).length)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (n : ℕ) {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        (BitString.uniformList (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
          1) ^ dm)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits ringMax : ℕ → ℕ)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD)
    (hqSat : ∀ d ∈ (setup n).support, ∀ (beta : ZMod (F.order d))
      (sks : Fin (ringSize n) → ZMod (F.order d)) (tape : List Bool),
      (F.lsagReplayCore machine c dm pubC pubD
        (F.lsagTypedSeedCtx n (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
            LSAGTypedSeed F (chalBits n) (ringSize n) (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)))
        tape).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax n)) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let Q_fork := Q_adv + Q_adv + 1
    let defaultAns : BitString (chalBits n) := fun _ => false
    (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n) true =
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
        (BitString.uniformList Q_adv).bind fun tape =>
        (PMF.iid (F.lsagIdealSignBankPMF d (chalBits n) (ringMax n)) Q_adv).bind fun simBanks =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString (chalBits n))).bind fun ansVec =>
          PMF.pure (OracleComp.runWithAnswers defaultAns
            (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n (chalBits n)
              (ringSize n) Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, 0, 0⟩)
            (List.ofFn ansVec)).1) true := by
  intro Q_adv Q_fork defaultAns
  unfold lsagGenericGameIdeal
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg (· true) (Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun beta _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sks _ => ?_
  rw [F.lsag_interpret_gameCoreProg_eq decOut sigsOf verifyProg verOkOf accept acceptBool
    haccEq hverEq hlenVer machine c dm pubC pubD n (chalBits n) (ringSize n) (ringMax n) hrun
    d beta sks (hlenIdeal d hd beta sks) (hqSat d hd beta sks)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tape _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun simBanks _ => ?_
  have hqb := F.isQueryBounded_lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD
    n (chalBits n) (ringSize n) Q_adv Q_adv le_rfl ⟨d, beta, sks, tape, simBanks, 0, 0⟩
  rw [OracleComp.interpret_uniform_eq defaultAns _ (hqb.mono (by omega : Q_adv + Q_adv ≤ Q_fork)),
    ← PMF.bind_pure_comp]
  rfl

private theorem lsag_idealGame_runWithAnswers_le_fork (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (hselAcc : ∀ ctx out st,
      (∀ fg ∈ sigsOf out,
        F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
      acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
      let sel := F.lsagSelectTarget isLink ctx (encOut out) st
      sel.1 = true ∧ sel.2.1 = sigsOf out ∧ 0 < sel.2.2.ring.length)
    (haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (setup : ℕ → PMF F.Desc) (ringSize chalBits ringMax : ℕ → ℕ) (n : ℕ)
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let Q_fork := Q_adv + Q_adv + 1
    let defaultAns : BitString (chalBits n) := fun _ => false
    ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d (chalBits n) (ringMax n)) Q_adv).bind fun simBanks =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString (chalBits n))).bind fun ansVec =>
        PMF.pure (OracleComp.runWithAnswers defaultAns
          (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n (chalBits n)
            (ringSize n) Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, 0, 0⟩)
          (List.ofFn ansVec)).1) true ≤
      (dyadicSize Q_adv * dyadicSize Q_fork : ℕ) *
        ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks =>
        (BitString.uniformList Q_adv).bind fun tape =>
        (PMF.iid (F.lsagIdealSignBankPMF d (chalBits n) (ringMax n)) Q_adv).bind fun simBanks =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString (chalBits n))).bind fun ansVec =>
          let s : LSAGTypedSeed F (chalBits n) (ringSize n) Q_adv :=
            ⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩
          let rw := OracleComp.runWithAnswers defaultAns
            (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
              Q_adv Q_adv s) (List.ofFn ansVec)
          PMF.pure (OracleComp.validIndex Q_fork rw.2.length
            (OracleComp.forkNamedPosition rw)).isSome) true := by
  intro Q_adv Q_fork defaultAns
  refine bind_apply_le_const_mul _ _ _ _ fun d hd =>
    bind_apply_le_const_mul _ _ _ _ fun beta _ =>
    bind_apply_le_const_mul _ _ _ _ fun sks _ =>
    bind_apply_le_const_mul _ _ _ _ fun tape _ =>
    bind_apply_le_const_mul _ _ _ _ fun simBanks _ => ?_
  conv_rhs =>
    simp only [PMF.bind_comm _ (PMF.uniformOfFintype (Fin Q_fork → BitString (chalBits n)))]
  refine bind_apply_le_const_mul _ _ _ _ fun ansVec _ => ?_
  cases hval : (OracleComp.runWithAnswers defaultAns
      (F.lsagGameCoreProg decOut sigsOf acceptBool machine c dm pubC pubD n (chalBits n)
        (ringSize n) Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, 0, 0⟩)
      (List.ofFn ansVec)).1 with
  | false => simp
  | true =>
    have hadv := F.isQueryBounded_lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n Q_adv
      (⟨d, beta, sks, tape, simBanks, 0, 0⟩ : LSAGTypedSeed F (chalBits n) (ringSize n) Q_adv)) tape
    obtain ⟨kStar, qNextIdx, hk, hq, hvalid⟩ := F.lsag_gameCoreProg_runWithAnswers_to_fork
      isLink decOut sigsOf acceptBool hselAcc haccFalse machine c dm pubC pubD n (chalBits n)
      (ringSize n) Q_adv Q_fork rfl d (hord d hd) beta sks tape simBanks ansVec hadv hval
    have hk' := mul_dyadic_inv_le_bind hk fun k =>
      ((ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun q =>
        let rw := OracleComp.runWithAnswers defaultAns
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
            Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, k, q⟩) (List.ofFn ansVec)
        PMF.pure
          (OracleComp.validIndex Q_fork rw.2.length (OracleComp.forkNamedPosition rw)).isSome)
    have hq' := mul_dyadic_inv_le_bind hq fun q =>
      PMF.pure (OracleComp.validIndex Q_fork
        (OracleComp.runWithAnswers defaultAns (F.lsagTypedForkProg isLink machine c dm pubC pubD
          n (chalBits n) (ringSize n) Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, kStar, q⟩)
          (List.ofFn ansVec)).2.length
        (OracleComp.forkNamedPosition (OracleComp.runWithAnswers defaultAns
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
            Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, kStar, q⟩) (List.ofFn ansVec)))).isSome
    have hpmf1 : (PMF.pure true : PMF Bool) true = 1 := by simp
    have hvalid' : (OracleComp.validIndex Q_fork
        (OracleComp.runWithAnswers defaultAns (F.lsagTypedForkProg isLink machine c dm pubC pubD
          n (chalBits n) (ringSize n) Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, kStar, qNextIdx⟩)
          (List.ofFn ansVec)).2.length
        (OracleComp.forkNamedPosition (OracleComp.runWithAnswers defaultAns
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
            Q_adv Q_adv ⟨d, beta, sks, tape, simBanks, kStar, qNextIdx⟩)
          (List.ofFn ansVec)))).isSome = true := hvalid
    rw [hvalid', hpmf1, mul_one] at hq'
    have hmul := le_trans (mul_le_mul_of_nonneg_left hq'
      (by positivity : (0 : ℝ≥0∞) ≤ (dyadicSize Q_adv : ℝ≥0∞)⁻¹)) hk'
    have hinv : (dyadicSize Q_adv * dyadicSize Q_fork : ℕ) *
        ((dyadicSize Q_adv : ℝ≥0∞)⁻¹ * (dyadicSize Q_fork : ℝ≥0∞)⁻¹) = 1 := by
      rw [Nat.cast_mul, mul_mul_mul_comm,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q_adv).ne')
          (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q_fork).ne')
          (ENNReal.natCast_ne_top _), mul_one]
    simpa only [PMF.pure_apply, ↓reduceIte, hinv] using
      le_trans hinv.symm.le (mul_le_mul_of_nonneg_left hmul (by positivity))

private theorem lsag_idealGame_toReal_le_fork (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out Ver : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (verOkOf : Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (haccEq : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver))
    (hverEq : ∀ out m d hWord tbl,
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        tbl).map (fun r => (r.1.all id, r.2)))
    (hselAcc : ∀ ctx out st,
      (∀ fg ∈ sigsOf out,
        F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
      acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
      let sel := F.lsagSelectTarget isLink ctx (encOut out) st
      sel.1 = true ∧ sel.2.1 = sigsOf out ∧ 0 < sel.2.2.ring.length)
    (haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false)
    (hlenVer : ∀ out, lsagTotalVerifyLen (sigsOf out) ≤ (encOut out).length)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        (BitString.uniformList (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
          1) ^ dm)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    (ringMax : ℕ → ℕ)
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD)
    (hqSat : ∀ d ∈ (setup n).support, ∀ (beta : ZMod (F.order d))
      (sks : Fin (ringSize n) → ZMod (F.order d)) (tape : List Bool),
      (F.lsagReplayCore machine c dm pubC pubD
        (F.lsagTypedSeedCtx n (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
          (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
            LSAGTypedSeed F (chalBits n) (ringSize n) (c * (pubC * (n + 1) ^ pubD + 1) ^ dm)))
        tape).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax n)) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let Q_fork := Q_adv + Q_adv + 1
    let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) Q_adv
      (ringMax n) Q_adv Q_fork
    (Game.succProbability
      (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n) : ℝ≥0∞) ≤
      (dyadicSize Q_adv * dyadicSize Q_fork : ℕ) *
        (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
            Q_adv Q_adv s)).run 0).bind fun run =>
          PMF.pure (OracleComp.validIndex Q_fork run.2
            (OracleComp.forkNamedPosition run)).isSome) true := by
  intro Q_adv Q_fork first
  rw [Game.coe_succProbability_ennreal]
  let defaultAns : BitString (chalBits n) := fun _ => false
  rw [F.lsag_idealGame_eq_runWithAnswers decOut sigsOf verifyProg verOkOf accept acceptBool
    haccEq hverEq hlenVer machine c dm pubC pubD n hrun setup ringSize chalBits ringMax hlenIdeal
    hqSat]
  have hpoint := F.lsag_idealGame_runWithAnswers_le_fork isLink decOut sigsOf acceptBool hselAcc
    haccFalse machine c dm pubC pubD setup ringSize chalBits ringMax n hord
  refine hpoint.trans_eq ?_
  refine congrArg (fun p : PMF Bool => ((dyadicSize Q_adv * dyadicSize Q_fork : ℕ) : ℝ≥0∞) * p true)
    ?_
  simp only [first, lsagTypedForkSeedPMF, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun beta =>
    congrArg (PMF.bind _) (funext fun sks => congrArg (PMF.bind _) (funext fun tape =>
    congrArg (PMF.bind _) (funext fun simBanks => congrArg (PMF.bind _) (funext fun kStar =>
    congrArg (PMF.bind _) (funext fun qNext => ?_)))))))
  have hqb := F.isQueryBounded_lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n)
    (ringSize n) Q_adv Q_adv le_rfl ⟨d, beta, sks, tape, simBanks, kStar, qNext⟩
  rw [OracleComp.run_interpret_countingUniform_eq defaultAns _ hqb 0, PMF.bind_map]
  simp only [zero_add]; rfl

private theorem lsag_mem_support_sampleExp_lt (n : ℕ) (d : F.Desc) {b : ℕ}
    (hb : b ∈ (ProbComp.eval (F.sampleExp n d)).support) : b < F.order d := by
  rw [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hb
  rcases hb with ⟨x, _, rfl⟩
  exact Nat.mod_lt x.val (F.prime_order d).pos

private theorem lsag_closeTo_sampleExp_val (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.sampleExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (1 / 2 ^ n : ℝ≥0) := by
  have hc := (F.closeTo_uniform_sampleExp n d).symm.map ZMod.val
  have hself : (ProbComp.eval (F.sampleExp n d)).map (fun b : ℕ => (b : ZMod (F.order d)).val) =
      ProbComp.eval (F.sampleExp n d) := by
    rw [← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (F.sampleExp n d))]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun b hb =>
      congrArg PMF.pure (ZMod.val_natCast_of_lt (F.lsag_mem_support_sampleExp_lt n d hb))
  simpa only [PMF.map_comp, Function.comp_def, hself] using hc

private theorem lsagGenericForkFinish_of_forkProg (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (ans : Fin Q_fork → BitString m) {j : ℕ}
    (ho : (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
      (List.ofFn ans)).1.1 = some j) :
    F.lsagGenericForkFinish isLink ⟨F.lsagTypedSeedCtx n Q_adv s, s.tape,
      ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩⟩
      (F.lsagDetRun (F.lsagTypedSeedCtx n Q_adv s)
        ⟨List.ofFn s.simBanks, List.ofFn fun i => List.ofFn (ans i)⟩
        (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n Q_adv s) s.tape)
        ⟨[], [], [], 0, 0, 0⟩) =
    (OracleComp.runWithAnswers (fun _ : Fin m => false)
      (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
      (List.ofFn ans)).1.2 := by
  have hspec := (F.lsagTypedForkProg_runWithAnswers isLink machine c dm pubC pubD n m ringSize
    Q_adv Q_adv Q_fork s ans hadv hle).1 j ho
  rcases hspec with ⟨hjlt, hlenQ, hsel1, hringPos, hlenVer, hver1, hk, hmax, hqPos, hqn, _, _,
    _, houtEq⟩
  set ctx := F.lsagTypedSeedCtx n Q_adv s
  set answers := List.ofFn fun i : Fin Q_fork => List.ofFn (ans i)
  set detRun := F.lsagDetRun ctx ⟨List.ofFn s.simBanks, answers⟩
    (F.lsagReplayCore machine c dm pubC pubD ctx s.tape) ⟨[], [], [], 0, 0, 0⟩
  set sel := F.lsagSelectTarget isLink ctx detRun.1 detRun.2
  set ver := F.lsagVerifyListDet ctx.desc m ctx.tagBase answers detRun.2.table
    detRun.2.hashCount sel.2.1
  set wc := F.lsagWalkTags ver.2.1 ctx.desc m ctx.tagBase sel.2.2
  have hmaxLe : wc.1.getD (lsagArgmaxTag wc.1) 0 ≤ answers.length := by
    dsimp only [answers] at hmax ⊢; rw [hmax]; simp only [List.length_ofFn]; omega
  have hcondFin : (sel.1 && decide (0 < sel.2.2.ring.length) &&
      decide (lsagTotalVerifyLen sel.2.1 ≤ Q_adv) && ver.1 &&
      decide (lsagArgmaxTag wc.1 == s.kStarGuess) &&
      decide (0 < wc.1.getD (lsagArgmaxTag wc.1) 0) &&
      decide (0 < wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) 0) &&
      decide (wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) 0 - 1 ==
        s.qNextGuess) &&
      decide (wc.1.getD (lsagArgmaxTag wc.1) 0 ≤ answers.length)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hsel1, hringPos⟩, hlenVer⟩, hver1⟩, hk⟩, by omega⟩, hqPos⟩, hqn⟩, hmaxLe⟩
  rw [houtEq]
  dsimp only [lsagGenericForkFinish, lsagFinWalk]
  change (if sel.1 && decide (0 < sel.2.2.ring.length) &&
      decide (lsagTotalVerifyLen sel.2.1 ≤ Q_adv) && ver.1 &&
      decide (lsagArgmaxTag wc.1 == s.kStarGuess) &&
      decide (0 < wc.1.getD (lsagArgmaxTag wc.1) 0) &&
      decide (0 < wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) 0) &&
      decide (wc.1.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) 0 - 1 ==
        s.qNextGuess) &&
      decide (wc.1.getD (lsagArgmaxTag wc.1) 0 ≤ answers.length) then
    WordLSAGForkOut.mk (wc.1.getD (lsagArgmaxTag wc.1) 0)
      (sel.2.2.ring.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) [])
      sel.2.2.sig.keyImage
      (sel.2.2.sig.resp.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) [])
      (wc.2.getD ((lsagArgmaxTag wc.1 + 1) % sel.2.2.ring.length) [])
  else WordLSAGForkOut.mk 0 [] [] [] []) = _
  rw [hcondFin]; simp only [↓reduceIte, hmax]

private theorem lsagTwoForkPasses_eq_onTapes_of_fork (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ)
    (hle : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv)
    (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork) (out1 out2 : (Option ℕ × WordLSAGForkOut) × List (List Bool))
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, out1, out2)) :
    ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape (List.ofFn s.simBanks)
      (List.ofFn fun i => List.ofFn (ans1 i))
      (List.ofFn fun i => List.ofFn (ans2 i))) =
      PMF.pure (F.lsagForkOutput s.desc out1.1.2 out2.1.2) := by
  dsimp only [Probability.Forking.onTapes, OracleComp.forkingAlgorithm] at hon
  cases h1 : OracleComp.validIndex Q_fork
      (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
        (List.ofFn ans1)).2.length
      (OracleComp.forkNamedPosition
        (OracleComp.runWithAnswers (fun _ : Fin m => false)
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
          (List.ofFn ans1))) with
  | none => rw [h1] at hon; simp at hon
  | some j1 =>
    rw [h1] at hon; dsimp only at hon; split_ifs at hon with hcond
    rcases Option.some.inj hon with hprod
    obtain ⟨hj1, hout1, hout2⟩ : j1 = j ∧
        out1 = OracleComp.runWithAnswers (fun _ : Fin m => false)
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
          (List.ofFn ans1) ∧
        out2 = OracleComp.runWithAnswers (fun _ : Fin m => false)
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
          (List.ofFn (Probability.Forking.splice j1 ans1 ans2)) :=
      ⟨congrArg Prod.fst hprod, (congrArg (Prod.fst ∘ Prod.snd) hprod).symm,
        (congrArg (Prod.snd ∘ Prod.snd) hprod).symm⟩
    subst hj1
    obtain ⟨ho1, _⟩ := OracleComp.validIndex_eq_some h1
    rcases hcond with ⟨hcond1, _⟩
    have ho2 : (OracleComp.runWithAnswers (fun _ : Fin m => false)
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv s)
        (List.ofFn (Probability.Forking.splice j1 ans1 ans2))).1.1 = some j1.val := by
      simpa only [OracleComp.forkNamedPosition] using
        (OracleComp.validIndex_eq_some hcond1).1
    have hp1 := F.lsagGenericForkFinish_of_forkProg isLink machine c dm pubC pubD n m ringSize
      Q_adv Q_fork hle s hadv ans1 ho1
    have hp2 := F.lsagGenericForkFinish_of_forkProg isLink machine c dm pubC pubD n m ringSize
      Q_adv Q_fork hle s hadv (Probability.Forking.splice j1 ans1 ans2) ho2
    have hsp : (List.ofFn fun i : Fin Q_fork => List.ofFn (ans1 i)).take (out1.1.2.forkCode - 1) ++
        (List.ofFn fun i : Fin Q_fork => List.ofFn (ans2 i)).drop (out1.1.2.forkCode - 1) =
        List.ofFn fun i : Fin Q_fork =>
          List.ofFn (Probability.Forking.splice j1 ans1 ans2 i) := by
      have hfcode : out1.1.2.forkCode = j1.val + 1 := by
        rw [hout1]
        exact congrArg WordLSAGForkOut.forkCode
          ((F.lsagTypedForkProg_runWithAnswers isLink machine c dm pubC pubD n m ringSize Q_adv
            Q_adv Q_fork s ans1 hadv hle).1 j1.val ho1).2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hfcode, Nat.add_sub_cancel]
      have hl := Probability.Forking.ofFn_splice j1 ans1 ans2
      simpa only [List.map_append, List.map_take, List.map_drop, List.map_ofFn,
        Function.comp_def] using (congrArg (List.map (List.ofFn (n := m))) hl).symm
    dsimp only [lsagTwoForkPasses, lsagGenericForkPass]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, F.lsagForkRun_eq_pure_lsagDetRun,
      ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    rw [hp1, ← hout1, hsp, hp2, ← hout2]; rfl

private theorem lsagBuildForkContext_update_eq (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (α beta : ZMod (F.order d)) {ringSize : ℕ}
    (sks0 : Fin ringSize → ZMod (F.order d)) {iTarget : ℕ} (hi : iTarget < ringSize)
    (maxVer kStarGuess qNextGuess Q_adv : ℕ) (tape : List Bool)
    (simBanks : Fin Q_adv → WordLSAGSignBank) :
    F.lsagBuildForkContext n d m (F.encode d (α • F.generator d)) beta.val iTarget maxVer
      kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val) =
      F.lsagTypedSeedCtx n maxVer
        (⟨d, beta, Function.update sks0 ⟨iTarget, hi⟩ α, tape, simBanks, kStarGuess, qNextGuess⟩ :
          LSAGTypedSeed F m ringSize Q_adv) := by
  dsimp only [lsagBuildForkContext, lsagTypedSeedCtx]
  have hlen : (List.ofFn fun i : Fin ringSize => (sks0 i).val).length = ringSize :=
    List.length_ofFn
  have hlt : iTarget < (List.ofFn fun i : Fin ringSize => (sks0 i).val).length := by
    rw [hlen]; exact hi
  simp only [hlt, ↓reduceIte]
  have htb : F.smul (d, beta.val, F.encode d (F.generator d)) =
      F.encode d (beta • F.generator d) := by
    rw [F.smul_encode, ZMod.natCast_zmod_val]
  have hpk : (List.ofFn fun i : Fin ringSize => (sks0 i).val).map
      (fun s => F.smul (d, s, F.encode d (F.generator d))) =
      List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    dsimp only [Function.comp_def]
    rw [F.smul_encode, ZMod.natCast_zmod_val]
  rw [htb, hpk]
  simp only [WordLSAGForkContext.mk.injEq, true_and, and_true]
  have hset : (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).set iTarget
      (F.encode d (α • F.generator d)) =
      (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).take iTarget ++
        F.encode d (α • F.generator d) ::
          (List.ofFn fun i : Fin ringSize => F.encode d (sks0 i • F.generator d)).drop
            (iTarget + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp [hi])]
  rw [← hset]
  refine List.ext_getElem (by simp) fun i hi' _ => ?_
  by_cases h : i = iTarget <;> simp [h, Fin.ext_iff, Ne.symm]

private theorem lsag_extractNat_of_onTapes (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ)
    (hq : Q_adv + Q_adv ≤ Q_fork)
    (s : LSAGTypedSeed F m ringSize Q_adv) (hmOrd : 2 ^ m ≤ F.order s.desc)
    (hadv : (F.lsagReplayCore machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded Q_adv)
    (ans1 ans2 : Fin Q_fork → BitString m)
    (j : Fin Q_fork) (out1 out2 : (Option ℕ × WordLSAGForkOut) × List (List Bool))
    (hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv))
      s ans1 ans2 = some (j, out1, out2)) :
    ∃ i₀ : Fin ringSize,
      (ofBits (F.lsagForkOutput s.desc out1.1.2 out2.1.2) : ZMod (F.order s.desc)) = s.sks i₀ := by
  have hmem : some (j, out1, out2) ∈ (Probability.Forking.fork (PMF.pure s)
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv))).support := by
    dsimp only [Probability.Forking.fork, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    rw [PMF.pure_bind]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨ans1, by simp, ?_⟩
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨ans2, by simp, by simp [hon]⟩
  obtain ⟨s', hs', i₀, hi₀⟩ := F.lsag_extractNat_of_fork isLink machine c dm pubC pubD n m
    ringSize Q_adv Q_adv Q_fork (PMF.pure s) hq (fun s' hs' => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'
      subst hs'
      exact ⟨fun _ hd => (List.mem_singleton.mp hd) ▸ hmOrd, hadv⟩) hmem
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hs'
  subst hs'
  exact ⟨i₀, hi₀⟩

private noncomputable def lsagTwoPassDLTargetInner (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n : ℕ) (d : F.Desc) (uWord : List Bool) (iTarget : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
  (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (ringSize n)).bind fun sks0 =>
  (BitString.uniformList (coinBudget n)).bind fun tape =>
  (PMF.iid (F.lsagIdealSignBankPMF d (chalBits n) (ringMax n)) (Q_adv n)).bind fun simBanks =>
  (PMF.uniformOfFintype (Fin (Q_fork n) → BitString (chalBits n))).bind fun ans1 =>
  (PMF.uniformOfFintype (Fin (Q_fork n) → BitString (chalBits n))).bind fun ans2 =>
  (ProbComp.eval (ProbComp.sampleDyadicIndex (maxVerify n))).bind fun kStarGuess =>
  (ProbComp.eval (ProbComp.sampleDyadicIndex (Q_fork n))).bind fun qNextGuess =>
    ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
      (F.lsagBuildForkContext n d (chalBits n) uWord beta.val iTarget (maxVerify n)
        kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val))
      tape (List.ofFn simBanks)
      (List.ofFn fun i => List.ofFn (ans1 i))
      (List.ofFn fun i => List.ofFn (ans2 i)))

private theorem closeTo_lsagGenericDLAdversary_ideal (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) (ringSize chalBits Q_adv ringMax maxVerify Q_fork coinBudget : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n : ℕ) (d : F.Desc) (uWord : List Bool) :
    CloseTo
      (ProbComp.eval (F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax
        maxVerify Q_fork coinBudget machine c dm pubC pubD n (d, uWord)))
      ((ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
        F.lsagTwoPassDLTargetInner isLink ringSize chalBits Q_adv ringMax maxVerify Q_fork
          coinBudget machine c dm pubC pubD n d uWord iTarget)
      (((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
  have hbeta := F.lsag_closeTo_sampleExp_val n d
  have hsks0 : CloseTo (PMF.iid (ProbComp.eval (F.sampleExp n d)) (ringSize n))
      (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (ringSize n))
      (((ringSize n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    exact hbeta.iid (ringSize n)
  have hbanks0 : CloseTo
      (PMF.iid (ProbComp.eval (F.lsagSampleBank n d (chalBits n) (ringMax n))) (Q_adv n))
      (PMF.iid (F.lsagIdealSignBankPMF d (chalBits n) (ringMax n)) (Q_adv n))
      (((Q_adv n : ℕ) : ℝ≥0) * (((ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    exact (F.closeTo_lsagSampleBank_ideal n d (chalBits n) (ringMax n)).iid (Q_adv n)
  have hans : PMF.iid (BitString.uniformList (chalBits n)) (Q_fork n) =
      (PMF.uniformOfFintype (Fin (Q_fork n) → BitString (chalBits n))).map
        fun ans i => List.ofFn (ans i) := by
    rw [BitString.uniformList, PMF.iid_map, PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype]
  simp only [lsagGenericDLAdversary, lsagSampleKeys, lsagSampleBanks, ProbComp.eval_bind,
    ProbComp.eval_map, BitString.eval_sampleList, ProbComp.eval_replicate_iid, hans, pmf_norm]
  have herr : ((((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) :
      ℝ≥0∞) = (1 / 2 ^ n : ℝ≥0) + ((((ringSize n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) +
        (((Q_adv n : ℕ) : ℝ≥0) * (((ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0)) := by
    push_cast; ring
  have hrhs : ((ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
      F.lsagTwoPassDLTargetInner isLink ringSize chalBits Q_adv ringMax maxVerify Q_fork
        coinBudget machine c dm pubC pubD n d uWord iTarget) =
      (ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val).bind fun betaVal =>
      (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val) (ringSize n)).bind
        fun sks =>
      (BitString.uniformList (coinBudget n)).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d (chalBits n) (ringMax n)) (Q_adv n)).bind fun simBanks =>
      (PMF.uniformOfFintype (Fin (Q_fork n) → BitString (chalBits n))).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin (Q_fork n) → BitString (chalBits n))).bind fun ans2 =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex (maxVerify n))).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex (Q_fork n))).bind fun qNextGuess =>
        ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
          (F.lsagBuildForkContext n d (chalBits n) uWord betaVal iTarget (maxVerify n)
            kStarGuess qNextGuess (List.ofFn sks))
          tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
          (List.ofFn fun i => List.ofFn (ans2 i))) := by
    simp only [lsagTwoPassDLTargetInner, PMF.iid_map, PMF.bind_map, Function.comp_def]
  rw [hrhs, herr]
  refine CloseTo.bind_right _ fun iTarget _ => CloseTo.bind hbeta fun beta _ =>
    CloseTo.bind hsks0 fun sks _ => CloseTo.bind_right _ fun tape _ => ?_
  simpa only [add_zero] using CloseTo.bind hbanks0 (fun simBanks _ => CloseTo.refl _)

private theorem lsag_fork_dl_per_iTarget (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv ringMax Q_fork : ℕ)
    (d : F.Desc) (iTarget : ℕ) (hi : iTarget < ringSize) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
          (F.lsagTypedSeedCtx n Q_adv
            (⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩ :
              LSAGTypedSeed F m ringSize Q_adv))
          tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
          (List.ofFn fun i => List.ofFn (ans2 i)))).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = sks ⟨iTarget, hi⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks0 =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
      (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
        (F.lsagBuildForkContext n d m (F.encode d (α • F.generator d))
          beta.val iTarget Q_adv kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val))
        tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
        (List.ofFn fun i => List.ofFn (ans2 i)))).map
        fun guess => decide ((ofBits guess : ZMod (F.order d)) = α) := by
  have h1 : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
          (F.lsagTypedSeedCtx n Q_adv
            (⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩ :
              LSAGTypedSeed F m ringSize Q_adv))
          tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
          (List.ofFn fun i => List.ofFn (ans2 i)))).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = sks ⟨iTarget, hi⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks0 =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
          (F.lsagBuildForkContext n d m (F.encode d (α • F.generator d))
            beta.val iTarget Q_adv kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val))
          tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
          (List.ofFn fun i => List.ofFn (ans2 i)))).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = α) := by
    refine congrArg (PMF.bind _) (funext fun beta => ?_)
    conv_lhs =>
      rw [← PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (F.order d))) ⟨iTarget, hi⟩]
    simp only [pmf_norm, Function.update_self]
    rw [PMF.bind_comm (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize)]
    refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun sks0 => ?_))
    refine congrArg (PMF.bind _) (funext fun tape => congrArg (PMF.bind _) (funext fun simBanks =>
      congrArg (PMF.bind _) (funext fun kStar => congrArg (PMF.bind _) (funext fun qNext =>
      congrArg (PMF.bind _) (funext fun ans1 => congrArg (PMF.bind _) (funext fun ans2 => ?_))))))
    rw [F.lsagBuildForkContext_update_eq n d m α beta sks0 hi Q_adv kStar qNext Q_adv tape simBanks]
  rw [h1, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun beta =>
    congrArg (PMF.bind _) (funext fun sks0 => congrArg (PMF.bind _) (funext fun tape =>
    congrArg (PMF.bind _) (funext fun simBanks => ?_)))))
  pmf_swap with ans1 ans2 kStarGuess qNextGuess
  rfl

private noncomputable def lsagForkHitPMF (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv Q_fork : ℕ) (d : F.Desc)
    (beta : ZMod (F.order d)) (sks : Fin ringSize → ZMod (F.order d)) (tape : List Bool)
    (simBanks : Fin Q_adv → WordLSAGSignBank) (kStarGuess qNextGuess : ℕ)
    (ans1 ans2 : Fin Q_fork → BitString m) (iTarget : ℕ) : PMF Bool :=
  if hi : iTarget < ringSize then
    (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv
        (⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩ : LSAGTypedSeed F m ringSize Q_adv))
      tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
      (List.ofFn fun i => List.ofFn (ans2 i)))).map
      fun guess => decide ((ofBits guess : ZMod (F.order d)) = sks ⟨iTarget, hi⟩)
  else PMF.pure false

private theorem lsag_fork_onTapes_le_hit (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv ringMax Q_fork : ℕ) (hle : Q_adv + Q_adv ≤ Q_fork)
    (d : F.Desc) (hmOrd : 2 ^ m ≤ F.order d)
    (hadv : ∀ (s : LSAGTypedSeed F m ringSize Q_adv), s.desc = d →
      (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded
        Q_adv) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        PMF.pure (Probability.Forking.onTapes
          (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
            (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv))
          ⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩ ans1 ans2).isSome) true ≤
      (dyadicSize ringSize : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks =>
        (BitString.uniformList Q_adv).bind fun tape =>
        (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex ringSize)).bind
          (F.lsagForkHitPMF isLink machine c dm pubC pubD n m ringSize Q_adv Q_fork d
            beta sks tape simBanks kStarGuess qNextGuess ans1 ans2)) true := by
  refine bind_apply_le_const_mul _ _ _ _ fun beta _ =>
    bind_apply_le_const_mul _ _ _ _ fun sks _ =>
    bind_apply_le_const_mul _ _ _ _ fun tape _ =>
    bind_apply_le_const_mul _ _ _ _ fun simBanks _ =>
    bind_apply_le_const_mul _ _ _ _ fun kStar _ =>
    bind_apply_le_const_mul _ _ _ _ fun qNext _ =>
    bind_apply_le_const_mul _ _ _ _ fun ans1 _ =>
    bind_apply_le_const_mul _ _ _ _ fun ans2 _ => ?_
  let s : LSAGTypedSeed F m ringSize Q_adv := ⟨d, beta, sks, tape, simBanks, kStar, qNext⟩
  cases hon : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv))
      s ans1 ans2 with
  | none => simp
  | some val =>
    rcases val with ⟨j, out1, out2⟩
    obtain ⟨i₀, hi₀⟩ := F.lsag_extractNat_of_onTapes isLink machine c dm pubC pubD n m ringSize
      Q_adv Q_fork hle s hmOrd (hadv s rfl) ans1 ans2 j out1 out2 hon
    have hpass := F.lsagTwoForkPasses_eq_onTapes_of_fork isLink machine c dm pubC pubD n m
      ringSize Q_adv Q_fork hle s ans1 ans2 j out1 out2 (hadv s rfl) hon
    have hmul := mul_dyadic_inv_le_bind i₀.isLt
      (F.lsagForkHitPMF isLink machine c dm pubC pubD n m ringSize Q_adv Q_fork d
        beta sks tape simBanks kStar qNext ans1 ans2)
    have hhit : F.lsagForkHitPMF isLink machine c dm pubC pubD n m ringSize Q_adv Q_fork d
        beta sks tape simBanks kStar qNext ans1 ans2 i₀.val true = 1 := by
      simp only [lsagForkHitPMF, i₀.isLt, ↓reduceDIte]
      change (PMF.map (fun guess => decide ((ofBits guess : ZMod (F.order d)) = s.sks i₀))
        (F.lsagTwoForkPasses isLink machine c dm pubC pubD
          (F.lsagTypedSeedCtx n Q_adv s) s.tape (List.ofFn s.simBanks)
          (List.ofFn fun i => List.ofFn (ans1 i))
          (List.ofFn fun i => List.ofFn (ans2 i))).eval) true = 1
      rw [hpass, PMF.pure_map, hi₀]
      simp
    rw [hhit, mul_one] at hmul
    have hle' := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ≥0∞) ≤ dyadicSize ringSize)
    rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos ringSize).ne')
      (ENNReal.natCast_ne_top _)] at hle'
    simpa only [s, Option.isSome_some, PMF.pure_apply, ↓reduceIte] using hle'

private theorem lsag_fork_hit_pull_iTarget {α β : Type} {orderd ringSize Q_adv : ℕ}
    (μB : PMF (ZMod orderd)) (μS : PMF (Fin ringSize → ZMod orderd))
    (μT : PMF (List Bool)) (μSB : PMF (Fin Q_adv → WordLSAGSignBank))
    (μK μQ μI : PMF ℕ) (μA1 μA2 : PMF α)
    (f : ZMod orderd → (Fin ringSize → ZMod orderd) → List Bool →
      (Fin Q_adv → WordLSAGSignBank) → ℕ → ℕ → α → α → ℕ → PMF β) :
    (μB.bind fun b => μS.bind fun s => μT.bind fun t => μSB.bind fun sb =>
      μK.bind fun k => μQ.bind fun q => μA1.bind fun a1 => μA2.bind fun a2 =>
        μI.bind (f b s t sb k q a1 a2)) =
      μI.bind fun i => μB.bind fun b => μS.bind fun s => μT.bind fun t =>
        μSB.bind fun sb => μK.bind fun k => μQ.bind fun q => μA1.bind fun a1 =>
          μA2.bind fun a2 => f b s t sb k q a1 a2 i := by
  pmf_swap with i
  rfl

private theorem lsag_fork_dl_per_d (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD n m ringSize Q_adv ringMax Q_fork : ℕ)
    (hle : Q_adv + Q_adv ≤ Q_fork) (d : F.Desc) (hmOrd : 2 ^ m ≤ F.order d)
    (hadv : ∀ (s : LSAGTypedSeed F m ringSize Q_adv), s.desc = d →
      (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n Q_adv s) s.tape).IsQueryBounded
        Q_adv) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks =>
      (BitString.uniformList Q_adv).bind fun tape =>
      (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
      (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        PMF.pure (Probability.Forking.onTapes
          (OracleComp.forkingAlgorithm (fun _ : Fin m => false) Q_fork
            (F.lsagTypedForkProg isLink machine c dm pubC pubD n m ringSize Q_adv Q_adv))
          ⟨d, beta, sks, tape, simBanks, kStarGuess, qNextGuess⟩ ans1 ans2).isSome) true ≤
      (dyadicSize ringSize : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex ringSize)).bind fun iTarget =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun beta =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ringSize).bind fun sks0 =>
        (BitString.uniformList Q_adv).bind fun tape =>
        (PMF.iid (F.lsagIdealSignBankPMF d m ringMax) Q_adv).bind fun simBanks =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans1 =>
        (PMF.uniformOfFintype (Fin Q_fork → BitString m)).bind fun ans2 =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex Q_adv)).bind fun kStarGuess =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex Q_fork)).bind fun qNextGuess =>
        (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
          (F.lsagBuildForkContext n d m (F.encode d (α • F.generator d))
            beta.val iTarget Q_adv kStarGuess qNextGuess (List.ofFn fun i => (sks0 i).val))
          tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
          (List.ofFn fun i => List.ofFn (ans2 i)))).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = α)) true := by
  have hpoint := F.lsag_fork_onTapes_le_hit isLink machine c dm pubC pubD n m ringSize Q_adv
    ringMax Q_fork hle d hmOrd hadv
  refine hpoint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [lsag_fork_hit_pull_iTarget]
  conv_rhs => rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun iTarget _ => ?_
  by_cases hi : iTarget < ringSize
  · have hhit : ∀ beta sks tape simBanks kStar qNext ans1 ans2,
        F.lsagForkHitPMF isLink machine c dm pubC pubD n m ringSize Q_adv Q_fork d
          beta sks tape simBanks kStar qNext ans1 ans2 iTarget =
          (ProbComp.eval (F.lsagTwoForkPasses isLink machine c dm pubC pubD
            (F.lsagTypedSeedCtx n Q_adv
              (⟨d, beta, sks, tape, simBanks, kStar, qNext⟩ : LSAGTypedSeed F m ringSize Q_adv))
            tape (List.ofFn simBanks) (List.ofFn fun i => List.ofFn (ans1 i))
            (List.ofFn fun i => List.ofFn (ans2 i)))).map
            fun guess => decide ((ofBits guess : ZMod (F.order d)) = sks ⟨iTarget, hi⟩) :=
      fun _ _ _ _ _ _ _ _ => by simp only [lsagForkHitPMF, hi, ↓reduceDIte]
    simp_rw [hhit]
    rw [F.lsag_fork_dl_per_iTarget isLink machine c dm pubC pubD n m ringSize Q_adv ringMax Q_fork
      d iTarget hi]
  · simp only [lsagForkHitPMF, hi, ↓reduceDIte, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, zero_le]

private theorem lsag_forkSucc_ringZero_eq_zero (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (setup : ℕ → PMF F.Desc)
    (ringSize chalBits Q_adv ringMax : ℕ → ℕ) (n : ℕ)
    (hqAdv : Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hringZero : ringSize n = 0) :
    let Q_fork := Q_adv n + Q_adv n + 1
    let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) (Q_adv n)
      (ringMax n) (Q_adv n) Q_fork
    ((Probability.Forking.fork first (OracleComp.forkingAlgorithm
        (fun _ : Fin (chalBits n) => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
          (Q_adv n) (Q_adv n)))).map Option.isSome true) = 0 := by
  intro Q_fork first
  rw [PMF.map_apply, tsum_eq_zero_iff]
  rintro (_ | ⟨j, out1, out2⟩)
  · simp
  · by_cases hmem : some (j, out1, out2) ∈ (Probability.Forking.fork first
        (OracleComp.forkingAlgorithm (fun _ : Fin (chalBits n) => false) Q_fork
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
            (Q_adv n) (Q_adv n)))).support
    · obtain ⟨s, _, i₀, _⟩ := F.lsag_extractNat_of_fork isLink machine c dm pubC pubD n (chalBits n)
        (ringSize n) (Q_adv n) (Q_adv n) Q_fork first (by omega)
        (fun s hs => by
          simp only [first, lsagTypedForkSeedPMF, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
            PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hs
          rcases hs with ⟨d, hd, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
          exact ⟨fun _ hm => (List.mem_singleton.mp hm) ▸ hord d hd,
            (F.isQueryBounded_lsagReplayCore machine c dm pubC pubD
              (F.lsagTypedSeedCtx n (Q_adv n) _) _).mono
              (by dsimp only [lsagTypedSeedCtx]; exact hqAdv.symm.le)⟩) hmem
      rw [hringZero] at i₀; exact Fin.elim0 i₀
    · have hz : (Probability.Forking.fork first (OracleComp.forkingAlgorithm
          (fun _ : Fin (chalBits n) => false) Q_fork
          (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
            (Q_adv n) (Q_adv n)))) (some (j, out1, out2)) = 0 := by
        by_contra hne; exact hmem ((_root_.PMF.mem_support_iff _ _).mpr hne)
      simp [hz]

private theorem closeTo_discreteLogGame_lsagTwoPass (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (setup : ℕ → PMF F.Desc)
    (ringSize chalBits Q_adv ringMax : ℕ → ℕ) (n : ℕ) :
    let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv
      (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD
    let errDL : ℝ≥0 := ((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)
    CloseTo
      (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n)
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
        (F.lsagTwoPassDLTargetInner isLink ringSize chalBits Q_adv ringMax Q_adv
          (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD n d
          (F.encode d (α • F.generator d)) iTarget).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = α))
      (errDL : ℝ≥0∞) := by
  intro dlAdv errDL
  unfold PrimeOrderGroupFamily.discreteLogGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
    Function.comp_def]
  refine CloseTo.bind_right _ fun d _ => CloseTo.bind_right _ fun α _ => ?_
  dsimp only [dlAdv, errDL]
  have hdl := (F.closeTo_lsagGenericDLAdversary_ideal isLink ringSize chalBits Q_adv ringMax Q_adv
    (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD n d
    (F.encode d (α • F.generator d))).bind_left
    fun guess => PMF.pure (decide ((ofBits guess : ZMod (F.order d)) = α))
  simpa only [PMF.bind_bind] using hdl

private theorem lsag_forkSucc_le_discreteLogGame (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD : ℕ) (setup : ℕ → PMF F.Desc)
    (ringSize chalBits Q_adv ringMax : ℕ → ℕ)
    (n : ℕ) (hqAdv : Q_adv n = c * (pubC * (n + 1) ^ pubD + 1) ^ dm)
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d) :
    let Q_fork := Q_adv n + Q_adv n + 1
    let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) (Q_adv n)
      (ringMax n) (Q_adv n) Q_fork
    let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv
      (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD
    let errDL : ℝ≥0 := ((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)
    ((Probability.Forking.fork first (OracleComp.forkingAlgorithm
        (fun _ : Fin (chalBits n) => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
          (Q_adv n) (Q_adv n)))).map Option.isSome true) ≤
      (dyadicSize (ringSize n) : ℝ≥0∞) *
        (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) +
          (errDL : ℝ≥0∞)) := by
  intro Q_fork first dlAdv errDL
  by_cases hringZero : ringSize n = 0
  · rw [F.lsag_forkSucc_ringZero_eq_zero isLink machine c dm pubC pubD setup ringSize chalBits
      Q_adv ringMax n hqAdv hord hringZero]
    exact bot_le
  · have hcloseDL := F.closeTo_discreteLogGame_lsagTwoPass isLink machine c dm pubC pubD setup
      ringSize chalBits Q_adv ringMax n
    have hleIdeal : ((Probability.Forking.fork first (OracleComp.forkingAlgorithm
        (fun _ : Fin (chalBits n) => false) Q_fork
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
          (Q_adv n) (Q_adv n)))).map Option.isSome true) ≤
        (dyadicSize (ringSize n) : ℝ≥0∞) *
          (((setup n).bind fun d =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
            (F.lsagTwoPassDLTargetInner isLink ringSize chalBits Q_adv ringMax Q_adv
              (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD n d
              (F.encode d (α • F.generator d)) iTarget).map
              fun guess => decide ((ofBits guess : ZMod (F.order d)) = α)) true) := by
      simp only [Probability.Forking.fork, first, lsagTypedForkSeedPMF, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
        lsagTwoPassDLTargetInner]
      refine bind_apply_le_const_mul _ _ _ _ fun d hd => ?_
      exact F.lsag_fork_dl_per_d isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
        (Q_adv n) (ringMax n) Q_fork (by omega) d (hord d hd) fun s _ =>
        (F.isQueryBounded_lsagReplayCore machine c dm pubC pubD
          (F.lsagTypedSeedCtx n (Q_adv n) s) s.tape).mono
          (by dsimp only [lsagTypedSeedCtx]; exact hqAdv.symm.le)
    have hadv : (((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex (ringSize n))).bind fun iTarget =>
        (F.lsagTwoPassDLTargetInner isLink ringSize chalBits Q_adv ringMax Q_adv
          (fun m => Q_adv m + Q_adv m + 1) Q_adv machine c dm pubC pubD n d
          (F.encode d (α • F.generator d)) iTarget).map
          fun guess => decide ((ofBits guess : ZMod (F.order d)) = α)) true) ≤
        (Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
          ℝ≥0∞) + (errDL : ℝ≥0∞) := by
      have h1 := Game.coe_succProbability_le_add_of_advantage_le
        (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcloseDL.symm))
      rw [← NNReal.coe_add, NNReal.coe_le_coe] at h1
      simpa only [Game.coe_succProbability_ennreal, ENNReal.coe_add] using ENNReal.coe_le_coe.mpr h1
    exact hleIdeal.trans (mul_le_mul_of_nonneg_left hadv (by positivity))

private theorem lsag_realGame_succProb_arith
    (n ringSizeN chalBitsN Q_realN ringMaxRealN Q_adv ringMax Q_fork : ℕ)
    (pReal pIdeal pDL : ℝ≥0)
    (hworld : (pReal : ℝ) ≤ (pIdeal : ℝ) + ((((1 + ringSizeN : ℕ) : ℝ≥0) / 2 ^ n +
      (Q_realN : ℝ≥0) * (((ringMaxRealN + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMaxRealN * (Q_realN * max 1 ringMaxRealN + ringMaxRealN) : ℕ) : ℝ≥0) /
          ((2 ^ chalBitsN : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ))
    (htr : ((pIdeal : ℝ≥0∞) / (dyadicSize Q_adv * dyadicSize Q_fork : ℕ)).toReal ≤
      (Q_fork : ℝ) / (Fintype.card (Fin chalBitsN → Bool) : ℝ) +
        √((Q_fork : ℝ) * (((dyadicSize ringSizeN : ℝ≥0∞) *
          ((pDL : ℝ≥0∞) + ((((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ≥0) *
            (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞))).toReal)) + (0 : ℝ≥0∞).toReal) :
    (pReal : ℝ) ≤ ((1 + ringSizeN : ℕ) : ℝ) / 2 ^ n +
      (Q_realN : ℝ) * (((ringMaxRealN + 1 : ℕ) : ℝ) / 2 ^ n +
        ((ringMaxRealN * (Q_realN * max 1 ringMaxRealN + ringMaxRealN) : ℕ) : ℝ) /
          2 ^ chalBitsN) +
      (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) * ((Q_fork : ℝ) / 2 ^ chalBitsN +
        √((Q_fork : ℝ) * (dyadicSize ringSizeN : ℝ) *
          ((pDL : ℝ) + ((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  have hKmul := mul_le_mul_of_nonneg_left htr
    (by positivity : (0 : ℝ) ≤ (dyadicSize Q_adv * dyadicSize Q_fork : ℕ))
  have hpDiv : (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
      ((pIdeal : ℝ≥0∞) / (dyadicSize Q_adv * dyadicSize Q_fork : ℕ)).toReal = (pIdeal : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.toReal_natCast, Nat.cast_mul,
      mul_div_cancel₀ _ (mul_ne_zero
        (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q_adv).ne')
        (Nat.cast_ne_zero.mpr (Probability.dyadicSize_pos Q_fork).ne'))]
  have hsucc : (((dyadicSize ringSizeN : ℝ≥0∞) * ((pDL : ℝ≥0∞) +
      ((((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) :
        ℝ≥0∞))).toReal) =
      (dyadicSize ringSizeN : ℝ) *
        ((pDL : ℝ) + ((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n) := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top, ENNReal.coe_toReal]
    push_cast; ring
  have hcard : (Fintype.card (Fin chalBitsN → Bool) : ℝ) = 2 ^ chalBitsN := by
    simp [Fintype.card_bool]
  rw [Nat.cast_mul, hpDiv, hsucc, hcard, ENNReal.toReal_zero, add_zero] at hKmul
  have herrCast : ((((1 + ringSizeN : ℕ) : ℝ≥0) / 2 ^ n +
      (Q_realN : ℝ≥0) * (((ringMaxRealN + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ringMaxRealN * (Q_realN * max 1 ringMaxRealN + ringMaxRealN) : ℕ) : ℝ≥0) /
          ((2 ^ chalBitsN : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ) =
      ((1 + ringSizeN : ℕ) : ℝ) / 2 ^ n + (Q_realN : ℝ) * (((ringMaxRealN + 1 : ℕ) : ℝ) / 2 ^ n +
        ((ringMaxRealN * (Q_realN * max 1 ringMaxRealN + ringMaxRealN) : ℕ) : ℝ) /
          2 ^ chalBitsN) := by push_cast; ring
  have hreassoc : (dyadicSize Q_adv : ℝ) * (dyadicSize Q_fork : ℝ) *
      ((Q_fork : ℝ) / 2 ^ chalBitsN + √((Q_fork : ℝ) * ((dyadicSize ringSizeN : ℝ) *
        ((pDL : ℝ) + ((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n)))) =
      (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) * ((Q_fork : ℝ) / 2 ^ chalBitsN +
        √((Q_fork : ℝ) * (dyadicSize ringSizeN : ℝ) *
          ((pDL : ℝ) + ((1 + ringSizeN + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
    rw [← mul_assoc (Q_fork : ℝ) (dyadicSize ringSizeN : ℝ)]
  calc (pReal : ℝ)
      ≤ (pIdeal : ℝ) + _ := by simpa only [herrCast] using hworld
    _ ≤ _ + _ := add_le_add (hKmul.trans_eq hreassoc) le_rfl
    _ = _ := by ring

private theorem lsag_realGame_succProb_le (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out Ver : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (verOkOf : Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (haccFunc : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver)
    (haccEq : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver))
    (hverEq : ∀ out m d hWord tbl,
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        tbl).map (fun r => (r.1.all id, r.2)))
    (hselAcc : ∀ ctx out st,
      (∀ fg ∈ sigsOf out,
        F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
      acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
      let sel := F.lsagSelectTarget isLink ctx (encOut out) st
      sel.1 = true ∧ sel.2.1 = sigsOf out ∧ 0 < sel.2.2.ring.length)
    (haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false)
    (hlenVer : ∀ out, lsagTotalVerifyLen (sigsOf out) ≤ (encOut out).length)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD dc dd : ℕ) (n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encOut <$> program a) s =
        (BitString.uniformList (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length +
          1) ^ dm)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd)
    (Q_real ringMaxReal : ℕ → ℕ)
    (hqbReal : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (F.lsagReplayGuardProg decOut program pubC pubD
        (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenReal : ∀ d ∈ (setup n).support,
      ∀ hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support,
      ∀ kp ∈ (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).support,
        (encProd encUnary (encWordLSAGPublicInput F)
          (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubC * (n + 1) ^ pubD)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let ringMax := dc * (Q_adv + 1) ^ dd
    let Q_fork := Q_adv + Q_adv + 1
    let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => dc * (c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
        c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      machine c dm pubC pubD
    (Game.succProbability
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
          ((Q_fork : ℝ) / 2 ^ chalBits n +
            √((Q_fork : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  intro Q_adv ringMax Q_fork dlAdv
  let Q_advFn : ℕ → ℕ := fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm
  let ringMaxFn : ℕ → ℕ := fun m => dc * (Q_advFn m + 1) ^ dd
  let Q_forkFn : ℕ → ℕ := fun m => Q_advFn m + Q_advFn m + 1
  have hrealEq := F.lsagGenericGameReal_guard_eq decOut setup ringSize chalBits program
    verifyProg accept pubC pubD n hlenReal
  have hclose := F.closeTo_lsagGenericGame_ideal setup ringSize chalBits
    (F.lsagReplayGuardProg decOut program pubC pubD) verifyProg acceptFunc accept haccFunc
    n (Q_real n) (ringMaxReal n) hqbReal (2 ^ chalBits n) hord (pow_pos (by decide) _)
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  rw [← hrealEq] at hworld
  have hqSat : ∀ d ∈ (setup n).support, ∀ (beta : ZMod (F.order d))
      (sks : Fin (ringSize n) → ZMod (F.order d)) (tape : List Bool),
      (F.lsagReplayCore machine c dm pubC pubD (F.lsagTypedSeedCtx n Q_adv
        (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
          LSAGTypedSeed F (chalBits n) (ringSize n) Q_adv)) tape).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax) :=
    fun d _ beta sks tape => (queriesSatisfy_lsagReplayCore F machine c dm pubC pubD
      (F.lsagTypedSeedCtx n Q_adv (⟨d, beta, sks, tape, fun _ => ⟨[], []⟩, 0, 0⟩ :
        LSAGTypedSeed F (chalBits n) (ringSize n) Q_adv)) tape).mono fun q hql _ => by
      dsimp only [lsagTypedSeedCtx] at hql
      exact (hreqLen q.2).trans (Nat.mul_le_mul_left dc (Nat.pow_le_pow_left (by omega) dd))
  have hideal := F.lsag_idealGame_toReal_le_fork isLink decOut sigsOf verifyProg verOkOf
    accept acceptBool haccEq hverEq hselAcc haccFalse hlenVer machine c dm pubC pubD n hrun setup
    ringSize chalBits ringMaxFn hord hlenIdeal hqSat
  have hforkSuc := F.lsag_forkSucc_le_discreteLogGame isLink machine c dm pubC pubD setup
    ringSize chalBits Q_advFn ringMaxFn n rfl hord
  let first := F.lsagTypedForkSeedPMF (setup n) (chalBits n) (ringSize n) Q_adv
    ringMax Q_adv Q_fork
  have haccDiv : (Game.succProbability
      (F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n) : ℝ≥0∞) /
      (dyadicSize Q_adv * dyadicSize Q_fork : ℕ) ≤
      (first.bind fun s => ((OracleComp.interpret OracleComp.countingUniform
        (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n)
          Q_adv Q_adv s)).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex Q_fork run.2
          (OracleComp.forkNamedPosition run)).isSome) true + 0 := by
    rw [add_zero]
    exact ENNReal.div_le_of_le_mul' (by
      simpa only [first, Q_adv, Q_fork, ringMax, Q_advFn, ringMaxFn] using hideal)
  have htr := OracleComp.toReal_le_add_sqrt_fork_of_le first
    (F.lsagTypedForkProg isLink machine c dm pubC pubD n (chalBits n) (ringSize n) Q_adv Q_adv)
    (fun _ => false) (fun s => F.isQueryBounded_lsagTypedForkProg isLink machine c dm pubC pubD n
      (chalBits n) (ringSize n) Q_adv Q_adv le_rfl s) (ε := 0) (by simp) haccDiv
    (by simpa only [Q_advFn, ringMaxFn, Q_forkFn, dlAdv] using hforkSuc)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩))
  have hidealG : F.lsagGenericGameIdeal setup ringSize chalBits
      (F.lsagReplayGuardProg decOut program pubC pubD) verifyProg accept n =
      F.lsagGenericGameIdeal setup ringSize chalBits program verifyProg accept n := by
    unfold lsagGenericGameIdeal
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
      Probability.PMF.bind_congr_on_support _ _ _ fun beta _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun sks _ => ?_
    simp only [lsagReplayGuardProg, hlenIdeal d hd beta sks, ↓reduceIte]
  rw [hidealG] at hworld
  exact lsag_realGame_succProb_arith n (ringSize n) (chalBits n) (Q_real n) (ringMaxReal n)
    Q_adv ringMax Q_fork _ _ _ hworld htr

private theorem discreteLog_lsagGenericSecure (F : DecodablePrimeOrderGroupFamily)
    (isLink : Bool) {Out Ver : Type} {encOut : Out ↪ List Bool} (decOut : Decoder encOut)
    (sigsOf : Out → List WordLSAGForge)
    (verifyProg : Out → ℕ → F.Desc → List Bool → FunctionOracleComp Bool Ver)
    (verOkOf : Ver → Bool)
    (accept : F.Desc → List (List Bool) → Out → LSAGOracleState → Ver → Bool)
    (acceptBool : F.Desc → List (List Bool) → Out → LSAGOracleState → Bool → Bool)
    (acceptFunc : F.Desc → List (List Bool) → Out → LSAGFuncState → Ver → Bool)
    (haccFunc : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptFunc d pkList out (lsagStateToFunc st) ver)
    (haccEq : ∀ d pkList out st ver,
      accept d pkList out st ver = acceptBool d pkList out st (verOkOf ver))
    (hverEq : ∀ out m d hWord tbl,
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (verifyProg out m d hWord) tbl).map (fun r => (verOkOf r.1, r.2)) =
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        ((sigsOf out).mapM fun fg => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
        tbl).map (fun r => (r.1.all id, r.2)))
    (hselAcc : ∀ ctx out st,
      (∀ fg ∈ sigsOf out,
        F.lsagVerifyFormat ctx.desc ctx.chalBits ctx.tagBase fg.ring fg.sig = true) →
      acceptBool ctx.desc ctx.pkList out (lsagForkEraseState st) true = true →
      let sel := F.lsagSelectTarget isLink ctx (encOut out) st
      sel.1 = true ∧ sel.2.1 = sigsOf out ∧ 0 < sel.2.2.ring.length)
    (haccFalse : ∀ d pkList out st, acceptBool d pkList out st false = false)
    (hlenVer : ∀ out, lsagTotalVerifyLen (sigsOf out) ≤ (encOut out).length)
    (setup : ℕ → PMF F.Desc)
    (hDL : F.toPrimeOrderGroupFamily.DiscreteLog setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool Out}
    (hprog : IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encOut program) :
    Negligible fun n => Game.succProbability
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n) := by
  obtain ⟨pubC, pubD, hlenReal, hlenIdeal⟩ :=
    F.exists_length_encWordLSAGPublicInput_both_le setup hdesc hring
  obtain ⟨Q_real, ringMaxReal, hQrealP, hrmRealP, hqbReal⟩ :=
    F.lsagReplayGuardProg_query_bounds decOut hprog pubC pubD
  obtain ⟨k, Control, _, machine, c, dm, _, hrun⟩ := hprog.exists_savedCoins
  obtain ⟨dc, dd, hreqLen⟩ := length_decoderWordLSAGSignReq_ring_le
  let Q_adv : ℕ → ℕ := fun n => c * (pubC * (n + 1) ^ pubD + 1) ^ dm
  let ringMax : ℕ → ℕ := fun n => dc * (Q_adv n + 1) ^ dd
  let Q_fork : ℕ → ℕ := fun n => Q_adv n + Q_adv n + 1
  let dlAdv := F.lsagGenericDLAdversary isLink ringSize chalBits Q_adv ringMax Q_adv Q_fork
    Q_adv machine c dm pubC pubD
  have hQadvP : ComputableInPolyTime Q_adv encUnary encUnary := by dsimp only [Q_adv]; fun_prop
  have hrmP : ComputableInPolyTime ringMax encUnary encUnary := by dsimp only [ringMax]; fun_prop
  have hQforkP : ComputableInPolyTime Q_fork encUnary encUnary := by dsimp only [Q_fork]; fun_prop
  have hdlPPT : IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => dlAdv input.1 input.2) :=
    F.isPPTOn_lsagGenericDLAdversary isLink hring hchal hQadvP hrmP hQadvP hQforkP hQadvP
      machine c dm pubC pubD
  have hdlNeg := hDL dlAdv hdlPPT
  have hbound : ∀ n, (Game.succProbability
      (F.lsagGenericGameReal setup ringSize chalBits program verifyProg accept n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize (Q_adv n) * dyadicSize (Q_adv n + Q_adv n + 1) : ℝ) *
          ((Q_adv n + Q_adv n + 1 : ℝ) / 2 ^ chalBits n +
            √((Q_adv n + Q_adv n + 1 : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv n * ringMax n : ℕ) : ℝ) / 2 ^ n))) := fun n => by
    have h := F.lsag_realGame_succProb_le isLink decOut sigsOf verifyProg verOkOf accept acceptBool
      acceptFunc haccFunc haccEq hverEq hselAcc haccFalse hlenVer setup ringSize chalBits machine
      c dm pubC pubD dc dd n (fun _ _ _ Store oracle s => hrun _ Store oracle s) hreqLen
      Q_real ringMaxReal (fun d _ => hqbReal n d) (hchal_ord n)
      (hlenReal n) (hlenIdeal n)
    dsimp only at h
    dsimp only [Q_adv, ringMax, Q_fork, dlAdv]
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hQrealPB : PolynomiallyBounded Q_real := hQrealP.polynomiallyBounded
  have hrmRealPB : PolynomiallyBounded ringMaxReal := hrmRealP.polynomiallyBounded
  have hringPB : PolynomiallyBounded ringSize := hring.polynomiallyBounded
  have hQadvPB : PolynomiallyBounded Q_adv := hQadvP.polynomiallyBounded
  have hrmPB : PolynomiallyBounded ringMax := hrmP.polynomiallyBounded
  negligible using hbound

private theorem encWordLSAGPublicInput_real_length_le_of_ideal
    (F : DecodablePrimeOrderGroupFamily) {n ringLen pubBound : ℕ} {d : F.Desc}
    (hlenIdeal : ∀ (beta : ZMod (F.order d)) (sks : Fin ringLen → ZMod (F.order d)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤ pubBound)
    {hWord : List Bool} (hh : hWord ∈ (ProbComp.eval (F.lsagTagBaseGen n d)).support)
    {kp : List (List Bool × List Bool)}
    (hkp : kp ∈ (ProbComp.eval (F.lsagKeysGen ringLen n d)).support) :
    (encProd encUnary (encWordLSAGPublicInput F)
      (n, ⟨d, hWord, kp.map Prod.fst⟩)).length ≤ pubBound := by
  rw [lsagTagBaseGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hh
  obtain ⟨βRaw, _, hβeq⟩ := hh
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hβeq
  subst hβeq
  rw [F.smul_encode]
  have hmem := (ProbComp.mem_support_replicate_iff ringLen (F.schnorrSigKeyGen n d) kp).mp hkp
  have hlen := hmem.1
  have hex : ∀ i : Fin ringLen, ∃ α : ZMod (F.order d),
      (kp[i.val]'(by omega)).1 = F.encode d (α • F.generator d) := by
    intro i
    have hi := hmem.2 (kp[i.val]'(by omega)) (List.getElem_mem (by omega))
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hi
    obtain ⟨α, _, hα⟩ := hi
    exact ⟨α, congrArg Prod.fst hα.symm⟩
  choose sks hsks using hex
  have hpkList : kp.map Prod.fst =
      List.ofFn fun i : Fin ringLen => F.encode d (sks i • F.generator d) :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by
      have hi' : i < ringLen := by simpa [hlen] using hi
      simpa [List.getElem_map, List.getElem_ofFn] using hsks ⟨i, hi'⟩
  rw [hpkList]
  exact hlenIdeal (βRaw : ZMod (F.order d)) sks

/-- Intermediate non-asymptotic fixed-tag-base honest-ring EUF-CMA reduction bound (step toward
Liu–Wei–Wong, ACISP 2004, tracked in `#5293`, `#640`; with explicit `MultiTapePTM.runOracle`
realization hypothesis `hrun` rather than `IsPPT`, tracked in `#5285`): bounds the success
probability of `lsagEufCmaGame` at security parameter `n` on bounded-length ideal public inputs
(`≤ pubC * (n + 1) ^ pubD`) via the two-pass forking extractor `lsagGenericDLAdversary false`. -/
theorem lsagEufCmaGame_succProb_le (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD dc dd n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encWordLSAGForge <$> program a) s =
        ProbOracleComp.runWith oracle
          (_root_.Turing.MultiTapePTM.runOracle machine
            (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
            (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd)
    (Q_real ringMaxReal : ℕ → ℕ)
    (hqbReal : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let ringMax := dc * (Q_adv + 1) ^ dd
    let Q_fork := Q_adv + Q_adv + 1
    let dlAdv := F.lsagGenericDLAdversary false ringSize chalBits
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => dc * (c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
        c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      machine c dm pubC pubD
    (Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
          ((Q_fork : ℝ) / 2 ^ chalBits n +
            √((Q_fork : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  have hguard := F.lsagReplayGuardProg_query_bounds_of_bounded decoderWordLSAGForge pubC pubD setup
    Q_real ringMaxReal n hqbReal
  have h := F.lsag_realGame_succProb_le false decoderWordLSAGForge
    (fun fg => [fg]) (fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
    id (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok)
    (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok)
    (fun _ => lsagEufCmaAcceptFunc) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun fg m d hWord tbl => F.lsagVerifyWord_mapM_singleton_eq d m hWord fg tbl)
    (fun ctx fg st hfmt hacc => by
      have h1 := F.lsagSelectTarget_of_eufCmaAccept ctx fg st
        (hfmt fg (List.mem_singleton_self _)) hacc
      exact ⟨h1.1, congrArg Prod.fst h1.2.1, h1.2.2⟩)
    (fun _ _ _ _ => rfl)
    lsagTotalVerifyLen_le_encForge setup ringSize chalBits machine c dm pubC pubD dc dd n
    (fun a ha1 hlen Store oracle s =>
      (hrun a ha1 hlen Store oracle s).trans (machine.runOracle_eq_bind_runCoins oracle _ _ s))
    hreqLen Q_real ringMaxReal hguard hord
    (fun d hd _ hh kp hkp => F.encWordLSAGPublicInput_real_length_le_of_ideal (hlenIdeal d hd) hh
      hkp)
    hlenIdeal
  simpa only [F.lsagEufCmaGame_eq_genericReal setup ringSize chalBits program] using h

/-- Intermediate non-asymptotic fixed-tag-base witnessed `t`-linkability reduction bound (step
toward Liu–Wei–Wong, ACISP 2004, tracked in `#5293`, `#640`; with explicit `MultiTapePTM.runOracle`
realization hypothesis `hrun` rather than `IsPPT`, tracked in `#5285`): bounds the success
probability of `lsagLinkabilityGame` at security parameter `n` on bounded-length ideal public
inputs (`≤ pubC * (n + 1) ^ pubD`) via the two-pass forking extractor
`lsagGenericDLAdversary true`. -/
theorem lsagLinkabilityGame_succProb_le (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ringSize chalBits : ℕ → ℕ)
    {program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c dm pubC pubD dc dd n : ℕ)
    (hrun : ∀ a : ℕ × WordLSAGPublicInput F,
      a.1 = n → (encProd encUnary (encWordLSAGPublicInput F) a).length ≤ pubC * (a.1 + 1) ^ pubD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encWordLSAGLinkOut <$> program a) s =
        ProbOracleComp.runWith oracle
          (_root_.Turing.MultiTapePTM.runOracle machine
            (c * ((encProd encUnary (encWordLSAGPublicInput F) a).length + 1) ^ dm)
            (encProd encUnary (encWordLSAGPublicInput F) a)) s)
    (hreqLen : ∀ w : List Bool,
      (decoderWordLSAGSignReq.decode w).ring.length ≤ dc * (w.length + 1) ^ dd)
    (Q_real ringMaxReal : ℕ → ℕ)
    (hqbReal : ∀ d ∈ (setup n).support, ∀ (hWord : List Bool) (pkList : List (List Bool)),
      (encProd encUnary (encWordLSAGPublicInput F)
        (n, ⟨d, hWord, pkList⟩)).length ≤ pubC * (n + 1) ^ pubD →
      (program (n, ⟨d, hWord, pkList⟩)).IsQueryBounded (Q_real n) ∧
      (program (n, ⟨d, hWord, pkList⟩)).QueriesSatisfy
        (fun q => q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMaxReal n))
    (hord : ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hlenIdeal : ∀ d ∈ (setup n).support,
      ∀ (beta : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d)),
        (encProd encUnary (encWordLSAGPublicInput F) (n, ⟨d, F.encode d (beta • F.generator d),
          List.ofFn fun i => F.encode d (sks i • F.generator d)⟩)).length ≤
          pubC * (n + 1) ^ pubD) :
    let Q_adv := c * (pubC * (n + 1) ^ pubD + 1) ^ dm
    let ringMax := dc * (Q_adv + 1) ^ dd
    let Q_fork := Q_adv + Q_adv + 1
    let dlAdv := F.lsagGenericDLAdversary true ringSize chalBits
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => dc * (c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1) ^ dd)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm +
        c * (pubC * (m + 1) ^ pubD + 1) ^ dm + 1)
      (fun m => c * (pubC * (m + 1) ^ pubD + 1) ^ dm)
      machine c dm pubC pubD
    (Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n) : ℝ) ≤
      ((1 + ringSize n : ℕ) : ℝ) / 2 ^ n +
        (Q_real n : ℝ) * (((ringMaxReal n + 1 : ℕ) : ℝ) / 2 ^ n +
          ((ringMaxReal n * (Q_real n * max 1 (ringMaxReal n) + ringMaxReal n) : ℕ) : ℝ) /
            2 ^ chalBits n) +
        (dyadicSize Q_adv * dyadicSize Q_fork : ℝ) *
          ((Q_fork : ℝ) / 2 ^ chalBits n +
            √((Q_fork : ℝ) * (dyadicSize (ringSize n) : ℝ) *
              ((Game.succProbability (F.toPrimeOrderGroupFamily.discreteLogGame setup dlAdv n) :
                ℝ) + ((1 + ringSize n + Q_adv * ringMax : ℕ) : ℝ) / 2 ^ n))) := by
  have hguard := F.lsagReplayGuardProg_query_bounds_of_bounded decoderWordLSAGLinkOut pubC pubD
    setup Q_real ringMaxReal n hqbReal
  have h := F.lsag_realGame_succProb_le true decoderWordLSAGLinkOut
    WordLSAGLinkOut.sigs F.lsagVerifyListProg (fun v => v.all id)
    (fun d pkList out st ver => F.lsagLinkabilityAcceptOk d pkList out st (ver.all id))
    (fun d pkList out st ok => F.lsagLinkabilityAcceptOk d pkList out st ok)
    (fun d pkList out st (ver : List Bool) =>
      F.lsagLinkabilityAcceptFunc d pkList out st (ver.all id))
    (fun d pkList out st ver => F.lsagLinkabilityAcceptOk_eq_func d pkList out st (ver.all id))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun ctx out st hfmt hacc => by
      have hall : (out.sigs.all fun _ : WordLSAGForge => true) = true :=
        List.all_eq_true.mpr fun _ _ => rfl
      exact F.lsagSelectTarget_of_linkAccept ctx out st hfmt
        (by simpa only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, List.length_map,
          beq_self_eq_true, Bool.and_true, List.all_map, Function.comp_def, id_eq, hall]
          using hacc))
    (fun d _ out st => by simp [lsagLinkabilityAcceptOk])
    lsagTotalVerifyLen_le_encLinkOut setup ringSize chalBits machine c dm pubC pubD dc dd n
    (fun a ha1 hlen Store oracle s =>
      (hrun a ha1 hlen Store oracle s).trans (machine.runOracle_eq_bind_runCoins oracle _ _ s))
    hreqLen Q_real ringMaxReal hguard hord
    (fun d hd _ hh kp hkp => F.encWordLSAGPublicInput_real_length_le_of_ideal (hlenIdeal d hd) hh
      hkp)
    hlenIdeal
  simpa only [F.lsagLinkabilityGame_eq_genericReal setup ringSize chalBits program] using h

end DecodablePrimeOrderGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePrimeOrderGroupFamily

/-- **Intermediate step toward Liu–Wei–Wong (ACISP 2004, `#5293`, `#640`): word-level LSAG
signatures are honest-ring, fixed-tag-base EUF-CMA secure in the random-oracle model under
`DiscreteLog`.** Any uniform oracle-PPT forger making adaptive `Hash` and `Sign` queries against
`lsagKeysGen` and fixed `lsagTagBaseGen` (without a `Corrupt` oracle) produces a fresh forgery
over a ring of honest setup keys `pkList` with negligible probability. -/
theorem DiscreteLog.lsagFixedBaseHonestRingEufCmaSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.toPrimeOrderGroupFamily.DiscreteLog setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseHonestRingEufCmaSecure setup ringSize chalBits := by
  intro program hprog
  have hgen := F.discreteLog_lsagGenericSecure false decoderWordLSAGForge
    (fun fg => [fg]) (fun fg m d hWord => F.lsagVerifyWord d m hWord fg.ring fg.msg fg.sig)
    id (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok)
    (fun _ pkList fg st ok => lsagEufCmaAccept pkList fg st ok)
    (fun _ => lsagEufCmaAcceptFunc) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun fg m d hWord tbl => F.lsagVerifyWord_mapM_singleton_eq d m hWord fg tbl)
    (fun ctx fg st hfmt hacc => by
      have h1 := F.lsagSelectTarget_of_eufCmaAccept ctx fg st
        (hfmt fg (List.mem_singleton_self _)) hacc
      exact ⟨h1.1, congrArg Prod.fst h1.2.1, h1.2.2⟩)
    (fun _ _ _ _ => rfl)
    lsagTotalVerifyLen_le_encForge setup hDL hring hchal hchal_ord hchal_neg hdesc hprog
  simpa only [F.lsagEufCmaGame_eq_genericReal setup ringSize chalBits program] using hgen

/-- **Intermediate step toward Liu–Wei–Wong (ACISP 2004, `#5293`, `#640`): word-level LSAG
signatures are fixed-tag-base computationally `t`-linkable against adversary-supplied witnessed
`(pk, sk)` pairs in the random-oracle model under `DiscreteLog`.** Any uniform oracle-PPT adversary
returning valid witnessed `(pk, sk)` pairs chosen at game end (`lsagValidCorruptPairs`) and strictly
more valid pairwise-unlinked signatures over `pkList ∪ corruptPks` than `#corrupt + #signedHonest`
succeeds with negligible probability (against fixed setup tag base `h` vs. `H₂(ring)`). -/
theorem DiscreteLog.lsagFixedBaseWitnessedLinkableSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.toPrimeOrderGroupFamily.DiscreteLog setup)
    {ringSize chalBits : ℕ → ℕ}
    (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hchal_ord : ∀ n, ∀ d ∈ (setup n).support, 2 ^ chalBits n ≤ F.order d)
    (hchal_neg : Negligible fun n => (1 / 2 ^ chalBits n : ℝ≥0))
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    F.LSAGFixedBaseWitnessedLinkableSecure setup ringSize chalBits := by
  intro program hprog
  have hgen := F.discreteLog_lsagGenericSecure true decoderWordLSAGLinkOut
    WordLSAGLinkOut.sigs F.lsagVerifyListProg (fun v => v.all id)
    (fun d pkList out st ver => F.lsagLinkabilityAcceptOk d pkList out st (ver.all id))
    (fun d pkList out st ok => F.lsagLinkabilityAcceptOk d pkList out st ok)
    (fun d pkList out st (ver : List Bool) =>
      F.lsagLinkabilityAcceptFunc d pkList out st (ver.all id))
    (fun d pkList out st ver => F.lsagLinkabilityAcceptOk_eq_func d pkList out st (ver.all id))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun ctx out st hfmt hacc => by
      have hall : (out.sigs.all fun _ : WordLSAGForge => true) = true :=
        List.all_eq_true.mpr fun _ _ => rfl
      exact F.lsagSelectTarget_of_linkAccept ctx out st hfmt
        (by simpa only [lsagLinkabilityAccept, lsagLinkabilityAcceptOk, List.length_map,
          beq_self_eq_true, Bool.and_true, List.all_map, Function.comp_def, id_eq, hall]
          using hacc))
    (fun d _ out st => by simp [lsagLinkabilityAcceptOk])
    lsagTotalVerifyLen_le_encLinkOut setup hDL hring hchal hchal_ord hchal_neg hdesc hprog
  simpa only [F.lsagLinkabilityGame_eq_genericReal setup ringSize chalBits program] using hgen

end PrimeOrderGroupFamily
end Cslib.Crypto
