/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Commitment.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
public import CslibFrontier.Languages.Probabilistic.Memoize
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.QueryHit
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified lazy-`H5` strict-PPT reductions for CRT witness-reuse decoupling

This module certifies word-level uniform strict-PPT lazy-`H5` realizations of the two finite
`BadH5` reductions in `Cslib.Crypto.AnonymousToken.CRTDecoupling` (`#7068`, `#5293`), replacing
exponential full-`H5`-table sampling with association-list memoization (`Cslib.memoize`) and
dyadic target-slot sampling (`ProbComp.sampleDyadicIndex`).

This is an original intermediate step for the standalone non-black-box `G8 → G8.5` batch model
(`G8` following `[BaumEtAl2026FAEST]` §10.10 Theorem 10.42 and `G8.5` being this library's
intermediate hop), not the full end-to-end VOLE-ACT unlinkability theorem or composition with
`G1–G8`, which remain open under `#7068`.

Out-of-range word `H5` queries (`q.gate ≥ nMult n`) are ignored (returning `[]` without modifying
the memoization cache or querying the typed `H5` oracle). In-range queries normalize `q.iv` to
width `ivLen n` and `q.label` to width `lam n` via `BitString.listRow`, padding short words with
`false` and truncating overlong words.

## Main definitions

* `WordCRTToken`, `WordCRTInput`, `WordH5Query`, their generated structure encodings
  (`encWordH5Query` with unary `gate`), and the total decoder `wordH5QueryDecoder`.
* `WordCRTAdversary`, `WordCRTAdversary.toTyped`, `WordG85Setup`, `WordG85Setup.toTyped`,
  `openingCommitmentZMod`.
* `badH5HidingReductionWord`, `badH5BindingReductionWord`: uniform strict-PPT lazy-`H5` hiding
  and binding reductions reusing `Unlinkability.WordOpeningCommitment.toCommitmentScheme`.
* `g8WordGame`, `g85WordGame`, `ivCollisionWordGame`: word-level batch and IV-collision games.

## Main results

* `isPPT_badH5HidingReductionWord`, `isPPTOn_badH5BindingReductionWord`: uniform strict-PPT
  certificates for the lazy-`H5` hiding and binding reductions.
* `advantage_hidingGame_badH5HidingReductionWord_eq`: exact dyadic-scaled hiding-advantage
  equality with `CRTDecoupling.badH5HidingReduction`.
* `succProbability_bindingGame_badH5BindingReductionWord_eq`: exact dyadic-scaled binding
  success-probability equality with `CRTDecoupling.badH5BindingReduction`.
* `g85IvCollisionProb_toTyped_eq`: exact equality between `g85IvCollisionProb` and
  `ivCollisionWordGame`.
* `crtDecoupleWordGame_advantage_le`: concrete word-level `G8 → G8.5` advantage bound.
* `negligible_crtDecoupleWordGame_of_hiding_binding`: asymptotic `G8 → G8.5` decoupling under
  standard `CommitmentScheme.ComputationalHiding`, `CommitmentScheme.Binding`
  (`[BonehShoup2023]`, Section 8.12, Definition 8.8, p. 344), and negligible IV-collision
  probability.

## Implementation notes

* Both `badH5HidingReductionWord` and `badH5BindingReductionWord` directly wrap the typed
  `CRTDecoupling` reductions and certify uniform strict PPT via law equivalence against lazy
  word-level realizations. Lazy `H5` simulation (`lazyH5HandlerWord` for hiding and
  `lazyH5LogHandlerWord` for order-preserving binding-log extraction) normalizes in-range queries
  with `canonicalizeWordH5Query` and stores answers in `WordH5Cache`, maintaining
  `CanonicalH5Entry` width/range invariants so `repH5Cache` / `repH5Log` commute with
  `Cslib.memoize` lookup (`lookup_repH5Cache`, `lazyH5HandlerWord_step_sim`,
  `lazyH5LogHandlerWord_step_sim`) and link to eager `H5` query logging via
  `RandomOracle.eager_log_any_eq_memoize_any` and `RandomOracle.eager_log_eq_memoize_log`.
* Target-slot sampling uses `ProbComp.sampleDyadicIndex` padded to `dyadicSize (setup.qTok n)`
  with inactive padding slots outputting `false`; `mul_uniform_eq_padded_ite` scales the typed
  `Fin (qTok n)` experiments to the dyadic word experiments.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], §10.10 Theorem 10.42
  (`G6`–`G11`, pp. 115–121).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.12 (Definition 8.8, p. 344).
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`) and Proof status
  (`#proof-status`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.CRTDecoupling

open Probability Turing.MultiTapeTM
open Cslib.BitString (bitsToZMod zmodToBits length_zmodToBits bitsToZMod_zmodToBits
  zmodToBits_bitsToZMod zmodToBits_bitsToZMod_eq_listRow bitsToZMod_replicate_false)
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTHazard
open scoped BigOperators ENNReal NNReal Encryption

/-! ### 1. Bit-list sampling and `samplePi` bridge -/

private theorem zmodToBits_add3 {k : ℕ} (a b c : List Bool) :
    zmodToBits (bitsToZMod k a + bitsToZMod k b + bitsToZMod k c) =
      BitString.listXor k [a, b, c] := by
  have hsum : BitString.ofList k a + BitString.ofList k b + BitString.ofList k c =
      ∑ i : Fin 3, BitString.ofList k (![a, b, c] i) := by
    simp [Fin.sum_univ_three]
  have hlist : List.ofFn ![a, b, c] = [a, b, c] := by
    simp [List.ofFn_succ]
  rw [← hlist, BitString.listXor_eq_ofFn_sum, ← hsum]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp [zmodToBits, bitsToZMod, BitString.ofList]

private theorem eval_map_bitsToZMod_sampleList (k : ℕ) :
    (ProbComp.eval (BitString.sampleList k)).map (bitsToZMod k) =
      PMF.uniformOfFintype (Fin k → ZMod 2) := by
  rw [BitString.eval_sampleList]
  change ((PMF.uniformOfFintype (BitString k)).map List.ofFn).map (bitsToZMod k) = _
  rw [PMF.map_comp]
  have hcomp : bitsToZMod k ∘ List.ofFn =
      (Equiv.piCongrRight fun _ : Fin k => BitString.bitEquiv.symm.toEquiv) :=
    funext fun b => funext fun i => by simp [bitsToZMod]
  rw [hcomp, Probability.PMF.uniformOfFintype_map_equiv]

private theorem samplePi_eq_pi {α : Type} :
    ∀ (k : ℕ) (f : Fin k → ProbComp α), samplePi k f = OracleComp.pi f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [samplePi, OracleComp.pi_succ, samplePi_eq_pi k, bind_pure_comp]
    rfl

private theorem eval_mapM_range_eq_pi_map {α : Type} (k : ℕ) (f : ℕ → ProbComp α) :
    ProbComp.eval ((List.range k).mapM f) =
      (ProbComp.eval (OracleComp.pi fun i : Fin k => f i.val)).map List.ofFn := by
  have hrange : List.range k = (List.finRange k).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hrange, List.mapM_map, ProbComp.eval_pi_map_ofFn]
  rfl

/-! ### 2. Word-level encodings, total decoders, and protocol interface -/

/-- Framed compound encoding for `(n, ck, j)` with unary `n`, raw `ck`, and unary `j`. -/
abbrev encSecKeyIdx : (ℕ × List Bool × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encBits encUnary)

/-- Framed compound encoding for `(n, ck, j, e)` with unary `n`, raw `ck`, and unary `j, e`. -/
abbrev encSecKeyIdxPair : (ℕ × List Bool × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encUnary encUnary))

/-- Word-level binding collision tuple `(c, (m₀, o₀), (m₁, o₁))` matching
`CommitmentScheme.bindingGame`. -/
abbrev WordBindingCollision : Type :=
  List Bool × (List Bool × List Bool) × (List Bool × List Bool)

/-- Framed encoding of `WordBindingCollision` matching `CommitmentScheme.Binding`: framed `c`,
then framed `(m₀, o₀)` (with framed `m₀`), then `(m₁, o₁)` (with framed `m₁`). -/
abbrev encWordBindingCollision : WordBindingCollision ↪ List Bool :=
  encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))

/-- Framed encoding of a list of raw bit strings (`cmult` rows). -/
abbrev encWordGateTable : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Word-level CRT proof token `(com, iv, d, cmult)`. -/
structure WordCRTToken where
  /-- Note commitment word `c`. -/
  com : List Bool
  /-- Per-proof initialization vector word `iv`. -/
  iv : List Bool
  /-- Verifier mask delta word `d`. -/
  d : List Bool
  /-- Garbled gate multiplier rows `cmult`. -/
  cmult : List (List Bool)
  deriving @[expose] DecidableEq

/-- Framed layout encoding of `WordCRTToken` (`com`, `iv`, `d` framed as `encBits`, followed by
`cmult` as `encWordGateTable`). -/
enc_structure encWordCRTToken : WordCRTToken where
  com : encBits, iv : encBits, d : encBits, cmult : encWordGateTable

attribute [fun_prop] encWordCRTToken_com_polyTime encWordCRTToken_iv_polyTime
  encWordCRTToken_d_polyTime encWordCRTToken_cmult_polyTime encWordCRTToken_mk_polyTime

/-- Framed encoding of a list of `WordCRTToken`s. -/
abbrev encWordCRTTokenList : List WordCRTToken ↪ List Bool :=
  encList encWordCRTToken

/-- Word-level distinguisher input `(ck, tokens)`. -/
structure WordCRTInput where
  /-- Commitment key word `ck`. -/
  ck : List Bool
  /-- List of `qTok n` CRT proof tokens. -/
  tokens : List WordCRTToken
  deriving @[expose] DecidableEq

/-- Framed layout encoding of `WordCRTInput` (`ck` framed as `encBits`, followed by `tokens` as
`encWordCRTTokenList`). -/
enc_structure encWordCRTInput : WordCRTInput where
  ck : encBits, tokens : encWordCRTTokenList

attribute [fun_prop] encWordCRTInput_ck_polyTime encWordCRTInput_tokens_polyTime
  encWordCRTInput_mk_polyTime

/-- Word-level `H5` oracle query `(iv, gate, label)` with unary-encoded `gate` (`encUnary`). -/
structure WordH5Query where
  /-- Per-proof initialization vector word `iv`. -/
  iv : List Bool
  /-- CRT multiplication gate index `e` (unary-encoded). -/
  gate : ℕ
  /-- Candidate Free-XOR wire label word `L`. -/
  label : List Bool
  deriving @[expose] DecidableEq

/-- Framed layout encoding of `WordH5Query` (`iv` framed as `encBits`, `gate` framed in unary
`encUnary`, `label` as `encBits`). -/
enc_structure encWordH5Query : WordH5Query where
  iv : encBits, gate : encUnary, label : encBits

attribute [fun_prop] encWordH5Query_iv_polyTime encWordH5Query_gate_polyTime
  encWordH5Query_label_polyTime encWordH5Query_mk_polyTime

/-- Total decoder for `encWordH5Query` (unary `gate`). -/
@[expose] def wordH5QueryDecoder : Decoder encWordH5Query :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bits)).map
    (fun (iv, gate, label) => ⟨iv, gate, label⟩)
    (fun q => (q.iv, q.gate, q.label))
    (fun _ => rfl)
    (fun (iv, gate, label) => (encWordH5Query_apply ⟨iv, gate, label⟩).symm)

/-- Association-list cache for lazy word-level `H5` simulation. -/
abbrev WordH5Cache : Type := List (WordH5Query × List Bool)

/-- Framed memoization-cache encoding for `WordH5Cache`. -/
private abbrev encWordH5Cache : WordH5Cache ↪ List Bool :=
  encMemoCache encWordH5Query encBits

/-- Two-stage state saved across `badH5HidingReductionWord`. -/
structure WordBadH5HidingState where
  /-- Commitment key word `ck`. -/
  ck : List Bool
  /-- Sampled target token index `j*` (unary-encoded). -/
  jStar : ℕ
  /-- Whether `j* < qTok n` (inactive padding slots immediately output `false`). -/
  active : Bool
  deriving @[expose] DecidableEq

/-- Framed layout encoding of `WordBadH5HidingState` (`ck` framed as `encBits`, `jStar` framed
in unary `encUnary`, `active` as `encBool`). -/
enc_structure encWordBadH5HidingState : WordBadH5HidingState where
  ck : encBits, jStar : encUnary, active : encBool

attribute [fun_prop] encWordBadH5HidingState_ck_polyTime
  encWordBadH5HidingState_jStar_polyTime encWordBadH5HidingState_active_polyTime
  encWordBadH5HidingState_mk_polyTime

/-- Total decoder for `encWordBadH5HidingState` (unary `jStar`). -/
@[expose] def wordBadH5HidingStateDecoder : Decoder encWordBadH5HidingState :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bool)).map
    (fun (ck, jStar, active) => ⟨ck, jStar, active⟩)
    (fun s => (s.ck, s.jStar, s.active))
    (fun _ => rfl)
    (fun (ck, jStar, active) => (encWordBadH5HidingState_apply ⟨ck, jStar, active⟩).symm)

/-- Word-level `H5`-adaptive distinguisher taking `(n, encWordCRTInput ⟨ck, tokens⟩)` and issuing
queries on the single `Unit` oracle channel. -/
abbrev WordCRTAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Single-query word-to-typed `H5` adapter, returning `[]` on out-of-range gates `≥ nMult`. -/
@[expose] def liftWordH5Step (ivLen nMult lam nMask : ℕ) (req : Unit × List Bool) :
    ProbOracleComp (H5Spec (BitString ivLen) nMult lam nMask) (List Bool) :=
  let q := wordH5QueryDecoder.decode req.2
  if h : q.gate < nMult then
    zmodToBits <$> ProbOracleComp.query
      ⟨BitString.ofList ivLen q.iv, ⟨q.gate, h⟩, bitsToZMod lam q.label⟩
  else
    pure []

/-- Lift a single-channel `FunctionOracleComp Unit Bool` to a typed `H5Spec` oracle program. -/
@[expose] def liftWordH5 (ivLen nMult lam nMask : ℕ) (prog : FunctionOracleComp Unit Bool) :
    ProbOracleComp (H5Spec (BitString ivLen) nMult lam nMask) Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (liftWordH5Step ivLen nMult lam nMask))
    prog

/-- Convert a `WordCRTAdversary` to a typed `H5Spec` distinguisher at parameters
`(ivLen, nMult, lam, nMask, qTok, n)`. -/
@[expose] def WordCRTAdversary.toTyped (adv : WordCRTAdversary)
    (ivLen nMult lam nMask qTok n : ℕ) (ck : List Bool)
    (tokens : Fin qTok → CRTProofToken (List Bool) (BitString ivLen) nMult lam nMask) :
    ProbOracleComp (H5Spec (BitString ivLen) nMult lam nMask) Bool :=
  let wordToks : List WordCRTToken := List.ofFn fun j =>
    let t := tokens j
    ⟨t.com, List.ofFn t.iv, zmodToBits t.d, List.ofFn fun e => zmodToBits (t.cmult e)⟩
  liftWordH5 ivLen nMult lam nMask (adv n (encWordCRTInput ⟨ck, wordToks⟩))

/-- Fixed-width `Fin (lam n) → ZMod 2` `OpeningCommitment` view of a `WordOpeningCommitment`. -/
@[expose] def openingCommitmentZMod (Com : WordOpeningCommitment) (lam : ℕ → ℕ) (n : ℕ) :
    OpeningCommitment (List Bool) (CommitMsg (List Bool) (List Bool)) (List Bool)
      (Fin (lam n) → ZMod 2) where
  keyGen := Com.keyGen n
  openSample := bitsToZMod (lam n) <$> Com.openSample n
  eval ck m r := Com.eval n ck (encCommitMsg m) (zmodToBits r)

/-- Uniform word-level configuration family for non-black-box `G8 → G8.5` CRT witness-reuse
decoupling (`#7068`), bundling unary-encoded dimensions and strict-PPT / polynomial-time
certificates. -/
structure WordG85Setup where
  /-- Word-level opening commitment scheme (reused from `Unlinkability`). -/
  Com : WordOpeningCommitment
  /-- Number of multiplication gates `nMult n` (unary-encoded). -/
  nMult : ℕ → ℕ
  /-- Opening and label bit-width `λ(n)` (unary-encoded). -/
  lam : ℕ → ℕ
  /-- `H5` output mask bit-width `nMask n` (unary-encoded). -/
  nMask : ℕ → ℕ
  /-- Number of non-adaptive token bundles `qTok n` (unary-encoded). -/
  qTok : ℕ → ℕ
  /-- Per-proof IV bit-width `ivLen n` (unary-encoded). -/
  ivLen : ℕ → ℕ
  /-- Token count is strictly positive at every security parameter. -/
  qTok_pos : ∀ n, 0 < qTok n
  /-- Every sampled commitment opening has exact length `lam n`. -/
  openSample_len : ∀ n r, r ∈ (ProbComp.eval (Com.openSample n)).support → r.length = lam n
  /-- Non-adaptive real note message for token `j` under `(n, ck)`. -/
  msgs : ℕ → List Bool → ℕ → CommitMsg (List Bool) (List Bool)
  /-- Per-token IV sampler for token `j` under `(n, ck)`. -/
  ivGen : ℕ → List Bool → ℕ → ProbComp (List Bool)
  /-- Every sampled IV has exact length `ivLen n`. -/
  ivGen_len : ∀ n ck j iv, iv ∈ (ProbComp.eval (ivGen n ck j)).support → iv.length = ivLen n
  /-- Base garbled-circuit wire label `L₀(n, ck, j, e)` (interpreted at width `lam n`). -/
  baseLabel : ℕ → List Bool → ℕ → ℕ → List Bool
  /-- `nMult` is computable in polynomial time (unary output). -/
  nMult_polyTime : ComputableInPolyTime nMult encUnary encUnary
  /-- `lam` is computable in polynomial time (unary output). -/
  lam_polyTime : ComputableInPolyTime lam encUnary encUnary
  /-- `nMask` is computable in polynomial time (unary output). -/
  nMask_polyTime : ComputableInPolyTime nMask encUnary encUnary
  /-- `qTok` is computable in polynomial time (unary output). -/
  qTok_polyTime : ComputableInPolyTime qTok encUnary encUnary
  /-- `ivLen` is computable in polynomial time (unary output). -/
  ivLen_polyTime : ComputableInPolyTime ivLen encUnary encUnary
  /-- `msgs` is computable in polynomial time on `(n, ck, j)`. -/
  msgs_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, j⟩ => msgs n ck j) encSecKeyIdx encCommitMsg
  /-- `ivGen` is uniform strict PPT on `(n, ck, j)`. -/
  ivGen_ppt : IsPPTOn encSecKeyIdx encBits (fun ⟨n, ck, j⟩ => ivGen n ck j)
  /-- `baseLabel` is computable in polynomial time on `(n, ck, j, e)`. -/
  baseLabel_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, j, e⟩ => baseLabel n ck j e) encSecKeyIdxPair encBits

namespace WordG85Setup

/-- `NeZero` witness for `setup.qTok n`. -/
instance instNeZeroQTok (setup : WordG85Setup) (n : ℕ) : NeZero (setup.qTok n) :=
  ⟨(setup.qTok_pos n).ne'⟩

/-- Typed `G85Setup` induced at security parameter `n` for word adversary `adv`. -/
@[expose] def toTyped (setup : WordG85Setup) (adv : WordCRTAdversary) (n : ℕ) :
    G85Setup (List Bool) (List Bool) (List Bool) (List Bool) (BitString (setup.ivLen n))
      (setup.nMult n) (setup.lam n) (setup.nMask n) (setup.qTok n) where
  Com := openingCommitmentZMod setup.Com setup.lam n
  msgs ck j := setup.msgs n ck j.val
  ivGen ck j := BitString.ofList (setup.ivLen n) <$> setup.ivGen n ck j.val
  baseLabel ck j e := bitsToZMod (setup.lam n) (setup.baseLabel n ck j.val e.val)
  adv := adv.toTyped (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
    (setup.qTok n) n

end WordG85Setup

/-! ### 3. Lazy word-level `H5` handler and certified reductions -/

/-- Normalize a word-level `H5` query (`iv` to width `ivLen`, `label` to width `lam`). -/
@[expose] def canonicalizeWordH5Query (ivLen lam : ℕ) (q : WordH5Query) : WordH5Query where
  iv := BitString.listRow ivLen 0 q.iv
  gate := q.gate
  label := BitString.listRow lam 0 q.label

/-- Lazy word-level `H5` oracle handler using `Cslib.memoize` over `WordH5Cache`. -/
@[expose] noncomputable def lazyH5HandlerWord (ivLen nMult lam nMask : ℕ)
    (req : Unit × List Bool) (cache : WordH5Cache) : ProbComp (List Bool × WordH5Cache) :=
  let q := wordH5QueryDecoder.decode req.2
  if q.gate < nMult then
    Cslib.memoize (fun _ => BitString.sampleList nMask)
      (canonicalizeWordH5Query ivLen lam q) cache
  else
    pure ([], cache)

/-- Arguments for `runBadH5WordWithChallenge`. -/
structure WordBadH5Args where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key word `ck`. -/
  ck : List Bool
  /-- Target token index `j*`. -/
  jStar : ℕ
  /-- Challenge commitment word `c*`. -/
  cStar : List Bool

/-- Framed encoding of `WordBadH5Args`. -/
private enc_structure encWordBadH5Args : WordBadH5Args where
  n : encUnary, ck : encBits, jStar : encUnary, cStar : encBits

/-- Outcome of running a word adversary against the lazy-`H5` challenge setup. -/
structure WordBadH5Result where
  /-- Target token IV word `iv*`. -/
  ivStar : List Bool
  /-- Target token mask delta word `d*`. -/
  dStar : List Bool
  /-- Recorded `H5` query-response cache. -/
  cache : WordH5Cache

/-- Framed encoding of `WordBadH5Result`. -/
private enc_structure encWordBadH5Result : WordBadH5Result where
  ivStar : encBits, dStar : encBits, cache : encWordH5Cache

attribute [local fun_prop] encWordBadH5Args_n_polyTime encWordBadH5Args_ck_polyTime
  encWordBadH5Args_jStar_polyTime encWordBadH5Args_cStar_polyTime encWordBadH5Args_mk_polyTime
  encWordBadH5Result_ivStar_polyTime encWordBadH5Result_dStar_polyTime
  encWordBadH5Result_cache_polyTime encWordBadH5Result_mk_polyTime

/-- Predicate testing whether cached `H5` query `q` matches `ivStar` and opens `cStar` to `m0`
(assuming `lazyH5HandlerWord` already filtered `q.gate < setup.nMult n` before caching). -/
@[expose] def badH5WordPred (setup : WordG85Setup) (n : ℕ) (ck : List Bool) (jStar : ℕ)
    (ivStar dStar : List Bool) (m0 : CommitMsg (List Bool) (List Bool)) (cStar : List Bool)
    (q : WordH5Query) : Bool :=
  let candOpen := BitString.listXor (setup.lam n)
    [q.label, setup.baseLabel n ck jStar q.gate, dStar]
  decide (q.iv = ivStar) && decide (setup.Com.eval n ck (encCommitMsg m0) candOpen = cStar)

/-- Execute word adversary `adv` on a `qTok`-token input with challenge commitment `a.cStar` at
total slot index `a.jStar` (intended `a.jStar < setup.qTok a.n`; defaults `ivStar` and `dStar` to
`[]` out of range), returning `(ivStar, dStar, cache)`. -/
@[expose] noncomputable def runBadH5WordWithChallenge (setup : WordG85Setup)
    (adv : WordCRTAdversary) (a : WordBadH5Args) : ProbComp WordBadH5Result := do
  let q := setup.qTok a.n
  let lam := setup.lam a.n
  let rOthers ← (List.range q).mapM fun j =>
    if j = a.jStar then pure (List.replicate lam false) else setup.Com.openSample a.n
  let ds ← (List.range q).mapM fun _ => BitString.sampleList lam
  let ivs ← (List.range q).mapM fun j => setup.ivGen a.n a.ck j
  let cmults ← (List.range q).mapM fun _ =>
    (List.range (setup.nMult a.n)).mapM fun _ => BitString.sampleList (setup.nMask a.n)
  let tokens : List WordCRTToken := (List.range q).map fun j =>
    let c := if j = a.jStar then a.cStar
      else setup.Com.eval a.n a.ck (encCommitMsg (setup.msgs a.n a.ck j)) (rOthers.getD j [])
    ⟨c, ivs.getD j [], ds.getD j [], cmults.getD j []⟩
  let runRes ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (lazyH5HandlerWord (setup.ivLen a.n) (setup.nMult a.n) lam (setup.nMask a.n)))
    (adv a.n (encWordCRTInput ⟨a.ck, tokens⟩))).run []
  return ⟨ivs.getD a.jStar [], ds.getD a.jStar [], runRes.2⟩

/-- Framed encoding for the lazy `(cache, log)` state used to certify `badH5BindingReductionWord`.
-/
private abbrev encWordH5LogState : (WordH5Cache × List WordH5Query) ↪ List Bool :=
  encProd encWordH5Cache (encList encWordH5Query)

/-- Lazy word-level `H5` oracle handler answering via `Cslib.memoize` while also prepending every
in-range canonicalized query to an explicit query log (matching eager query-log order). -/
private noncomputable def lazyH5LogHandlerWord (ivLen nMult lam nMask : ℕ)
    (req : Unit × List Bool) (st : WordH5Cache × List WordH5Query) :
    ProbComp (List Bool × (WordH5Cache × List WordH5Query)) :=
  let q := wordH5QueryDecoder.decode req.2
  if q.gate < nMult then do
    let cq := canonicalizeWordH5Query ivLen lam q
    let (ans, cache') ← Cslib.memoize (fun _ => BitString.sampleList nMask) cq st.1
    return (ans, (cache', cq :: st.2))
  else
    pure ([], st)

/-- Shared `qTok`-token challenge-input sampler running `runner` on `⟨a.ck, tokens⟩`, returning
`(ivStar, dStar, out)`. -/
private noncomputable def runBadH5WordWithRunner {Out : Type} (setup : WordG85Setup)
    (runner : ℕ → WordCRTInput → ProbComp Out) (a : WordBadH5Args) :
    ProbComp (List Bool × List Bool × Out) := do
  let q := setup.qTok a.n
  let lam := setup.lam a.n
  let rOthers ← (List.range q).mapM fun j =>
    if j = a.jStar then pure (List.replicate lam false) else setup.Com.openSample a.n
  let ds ← (List.range q).mapM fun _ => BitString.sampleList lam
  let ivs ← (List.range q).mapM fun j => setup.ivGen a.n a.ck j
  let cmults ← (List.range q).mapM fun _ =>
    (List.range (setup.nMult a.n)).mapM fun _ => BitString.sampleList (setup.nMask a.n)
  let tokens : List WordCRTToken := (List.range q).map fun j =>
    let c := if j = a.jStar then a.cStar
      else setup.Com.eval a.n a.ck (encCommitMsg (setup.msgs a.n a.ck j)) (rOthers.getD j [])
    ⟨c, ivs.getD j [], ds.getD j [], cmults.getD j []⟩
  let out ← runner a.n ⟨a.ck, tokens⟩
  return (ivs.getD a.jStar [], ds.getD a.jStar [], out)

/-- Executable lazy-`H5` implementation of `badH5HidingReductionWord` used to certify `IsPPT`. -/
private noncomputable def badH5HidingReductionWordImpl (setup : WordG85Setup)
    (adv : WordCRTAdversary) : Encryption.WordAdversary where
  choose n keyWord := do
    let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    let q := setup.qTok n
    let jStar ← ProbComp.sampleDyadicIndex q
    if jStar < q then
      let m0 := setup.msgs n ck jStar
      return
        { msg₀ := encCommitMsg m0, msg₁ := encCommitMsg m0.bumpBal,
          state := encWordBadH5HidingState ⟨ck, jStar, true⟩ }
    else
      let dummy := encCommitMsg ⟨[], [], 0⟩
      return { msg₀ := dummy, msg₁ := dummy, state := encWordBadH5HidingState ⟨ck, 0, false⟩ }
  guess n stateWord cStar := do
    let st := wordBadH5HidingStateDecoder.decode stateWord
    if st.active && decide (st.jStar < setup.qTok n) then
      let res ← runBadH5WordWithChallenge setup adv ⟨n, st.ck, st.jStar, cStar⟩
      let m0 := setup.msgs n st.ck st.jStar
      return res.cache.any fun e =>
        badH5WordPred setup n st.ck st.jStar res.ivStar res.dStar m0 cStar e.1
    else
      return false

/-- Lazy `(cache, log)` runner for `runBadH5WordWithRunner` used to certify
`badH5BindingReductionWord`. -/
private noncomputable def runLazyH5LogWord (setup : WordG85Setup) (adv : WordCRTAdversary)
    (m : ℕ) (inp : WordCRTInput) : ProbComp (Bool × WordH5Cache × List WordH5Query) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (lazyH5LogHandlerWord (setup.ivLen m) (setup.nMult m) (setup.lam m) (setup.nMask m)))
    (adv m (encWordCRTInput inp))).run ([], [])

/-- Single-slot lazy-`H5` binding-collision extractor used inside `badH5BindingReductionWordImpl`.
-/
private noncomputable def badH5BindingSlotWord (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (ck : List Bool) (jStar : ℕ) : ProbComp WordBindingCollision := do
  let rDummy ← setup.Com.openSample n
  let m0 := setup.msgs n ck jStar
  let m0Word := encCommitMsg m0
  let m1Word := encCommitMsg m0.bumpBal
  let cStar := setup.Com.eval n ck m1Word rDummy
  let (ivStar, dStar, (_, _, log)) ← runBadH5WordWithRunner setup
    (runLazyH5LogWord setup adv) ⟨n, ck, jStar, cStar⟩
  let found? := log.find? fun q =>
    badH5WordPred setup n ck jStar ivStar dStar m0 cStar q
  let zeroOpen := List.replicate (setup.lam n) false
  return found?.elim (cStar, (m0Word, zeroOpen), (m0Word, zeroOpen)) fun q =>
    let r0 := BitString.listXor (setup.lam n)
      [q.label, setup.baseLabel n ck jStar q.gate, dStar]
    (cStar, (m0Word, r0), (m1Word, rDummy))

/-- Executable lazy-`H5` implementation of `badH5BindingReductionWord` used to certify `IsPPTOn`.
-/
private noncomputable def badH5BindingReductionWordImpl (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (keyWord : List Bool) :
    ProbComp WordBindingCollision := do
  let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
  let q := setup.qTok n
  let jStar ← ProbComp.sampleDyadicIndex q
  if jStar < q then
    badH5BindingSlotWord setup adv n ck jStar
  else
    return ([], ([], []), ([], []))

/-- Uniform strict-PPT hiding reduction (`Encryption.WordAdversary`) directly wrapping
`CRTDecoupling.badH5HidingReduction` via dyadic slot padding (`ProbComp.sampleDyadicIndex`); its
strict-PPT certificate transfers from the lazy-`H5` memoizing realization. -/
@[expose] noncomputable def badH5HidingReductionWord (setup : WordG85Setup)
    (adv : WordCRTAdversary) : Encryption.WordAdversary where
  choose n keyWord := do
    let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    let j ← ProbComp.sampleDyadicIndex (setup.qTok n)
    if j < setup.qTok n then
      let (pair, st) ← (badH5HidingReduction (setup.toTyped adv n)).choose ck
      return
        { msg₀ := encCommitMsg pair.msg₀, msg₁ := encCommitMsg pair.msg₁,
          state := encWordBadH5HidingState ⟨st.ck, st.jStar.val, true⟩ }
    else
      let dummy := encCommitMsg ⟨[], [], 0⟩
      return { msg₀ := dummy, msg₁ := dummy, state := encWordBadH5HidingState ⟨ck, 0, false⟩ }
  guess n stateWord cStar := do
    let st := wordBadH5HidingStateDecoder.decode stateWord
    if h : st.active ∧ st.jStar < setup.qTok n then
      (badH5HidingReduction (setup.toTyped adv n)).guess ⟨st.ck, ⟨st.jStar, h.2⟩⟩ cStar
    else
      return false

/-- Uniform strict-PPT commitment-binding reduction directly wrapping
`CRTDecoupling.badH5BindingReduction` via dyadic slot padding (`ProbComp.sampleDyadicIndex`); its
strict-PPT certificate transfers from the lazy-`H5` memoizing realization. -/
@[expose] noncomputable def badH5BindingReductionWord (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (keyWord : List Bool) :
    ProbComp WordBindingCollision := do
  let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
  let j ← ProbComp.sampleDyadicIndex (setup.qTok n)
  if j < setup.qTok n then
    let col ← badH5BindingReduction (setup.toTyped adv n) ck
    return (col.commitment, (encCommitMsg col.msg₀, zmodToBits col.opening₀),
      (encCommitMsg col.msg₁, zmodToBits col.opening₁))
  else
    return ([], ([], []), ([], []))

/-! ### 4. Uniform strict-PPT certificates -/

private theorem computableInPolyTime_msgs_comp (setup : WordG85Setup)
    {γ : Type} {encIn : γ ↪ List Bool} {n j : γ → ℕ} {ck : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => setup.msgs (n x) (ck x) (j x)) encIn encCommitMsg :=
  setup.msgs_polyTime.comp (hn.prod (hck.prod hj))

private theorem computableInPolyTime_baseLabel_comp (setup : WordG85Setup)
    {γ : Type} {encIn : γ ↪ List Bool} {n j e : γ → ℕ} {ck : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary) :
    ComputableInPolyTime (fun x => setup.baseLabel (n x) (ck x) (j x) (e x)) encIn encBits :=
  setup.baseLabel_polyTime.comp (hn.prod (hck.prod (hj.prod he)))

private theorem computableInPolyTime_bumpBal :
    ComputableInPolyTime (CommitMsg.bumpBal (Nullifier := List Bool) (Context := List Bool))
      encCommitMsg encCommitMsg := by
  realize_ppt [CommitMsg.bumpBal]

attribute [local fun_prop] computableInPolyTime_msgs_comp computableInPolyTime_baseLabel_comp
  computableInPolyTime_bumpBal WordG85Setup.nMult_polyTime WordG85Setup.lam_polyTime
  WordG85Setup.nMask_polyTime WordG85Setup.qTok_polyTime WordG85Setup.ivLen_polyTime

private theorem lazyH5HandlerWord_growth (ivLen nMult lam nMask : ℕ)
    (req : Unit × List Bool) (cache : WordH5Cache) {res : List Bool × WordH5Cache}
    (hmem : res ∈ (ProbComp.eval (lazyH5HandlerWord ivLen nMult lam nMask req cache)).support) :
    (encWordH5Cache res.2).length ≤
      (encWordH5Cache cache).length + (8 * ivLen + 8 * nMult + 4 * lam + 2 * nMask + 15) := by
  dsimp only [lazyH5HandlerWord] at hmem
  set q := wordH5QueryDecoder.decode req.2
  by_cases hlt : q.gate < nMult
  · simp only [hlt, ↓reduceIte, ProbComp.eval_memoize] at hmem
    have hval : ∀ v ∈ (ProbComp.eval (BitString.sampleList nMask)).support,
        (encBits v).length ≤ nMask := fun v hv => by
      rw [BitString.eval_sampleList] at hv
      simpa using (BitString.length_of_mem_support_uniformList hv).le
    have hgro := memoize_cache_growth_le encWordH5Query encBits _
      (canonicalizeWordH5Query ivLen lam q) cache nMask hval res hmem
    have hqLen : (encWordH5Query (canonicalizeWordH5Query ivLen lam q)).length ≤
        2 * ivLen + 2 * nMult + lam + 3 := by
      enc_len [encWordH5Query_apply, canonicalizeWordH5Query, BitString.length_listRow]
    dsimp only [encWordH5Cache]
    omega
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact Nat.le_add_right _ _

private theorem isPPTOn_runLazyH5 (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    IsPPTOn (encProd encUnary encWordCRTInput) (encProd encBool encWordH5Cache) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord (setup.ivLen c.1) (setup.nMult c.1)
            (setup.lam c.1) (setup.nMask c.1)))
        (adv c.1 (encWordCRTInput c.2))).run []) :=
  hadv.run_interpret_preprocess_of_bounded_growth (operationEncoding := encUnit)
    (prepare := fun c : ℕ × WordCRTInput => (c.1, encWordCRTInput c.2))
    (growth := fun c _ =>
      8 * setup.ivLen c.1 + 8 * setup.nMult c.1 + 4 * setup.lam c.1 + 2 * setup.nMask c.1 + 15)
    (by realize_ppt) (by realize_ppt [lazyH5HandlerWord, canonicalizeWordH5Query]) (.const [])
    (fun _ _ => True) (fun _ => trivial)
    (show ComputableInPolyTime _ (encProd (encProd encUnary encWordCRTInput) encBits) encUnary by
      realize_ppt).polyBounded
    fun c req cache _ res hres => ⟨trivial, lazyH5HandlerWord_growth _ _ _ _ req cache hres⟩

private theorem lazyH5LogHandlerWord_growth (ivLen nMult lam nMask : ℕ)
    (req : Unit × List Bool) (st : WordH5Cache × List WordH5Query)
    {res : List Bool × (WordH5Cache × List WordH5Query)}
    (hmem : res ∈ (ProbComp.eval (lazyH5LogHandlerWord ivLen nMult lam nMask req st)).support) :
    (encWordH5LogState res.2).length ≤
      (encWordH5LogState st).length + (20 * ivLen + 20 * nMult + 10 * lam + 4 * nMask + 38) := by
  dsimp only [lazyH5LogHandlerWord] at hmem
  set q := wordH5QueryDecoder.decode req.2
  by_cases hlt : q.gate < nMult
  · simp only [hlt, ↓reduceIte] at hmem
    supp_cases hmem with ⟨⟨ans, cache'⟩, hmemC, rfl⟩
    have hcache : (encWordH5Cache cache').length ≤
        (encWordH5Cache st.1).length + (8 * ivLen + 8 * nMult + 4 * lam + 2 * nMask + 15) := by
      have hsub : (ans, cache') ∈
          (ProbComp.eval (lazyH5HandlerWord ivLen nMult lam nMask req st.1)).support := by
        simpa [lazyH5HandlerWord, q, hlt] using hmemC
      exact lazyH5HandlerWord_growth ivLen nMult lam nMask req st.1 hsub
    have hqLen : (encWordH5Query (canonicalizeWordH5Query ivLen lam q)).length ≤
        2 * ivLen + 2 * nMult + lam + 3 := by
      enc_len [encWordH5Query_apply, canonicalizeWordH5Query, BitString.length_listRow]
    enc_len [encWordH5LogState]
  · simp only [hlt, ↓reduceIte] at hmem
    supp_cases hmem
    exact Nat.le_add_right _ _

private theorem isPPTOn_runLazyH5Log (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    IsPPTOn (encProd encUnary encWordCRTInput) (encProd encBool encWordH5LogState) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5LogHandlerWord (setup.ivLen c.1) (setup.nMult c.1)
            (setup.lam c.1) (setup.nMask c.1)))
        (adv c.1 (encWordCRTInput c.2))).run ([], [])) :=
  hadv.run_interpret_preprocess_of_bounded_growth (operationEncoding := encUnit)
    (prepare := fun c : ℕ × WordCRTInput => (c.1, encWordCRTInput c.2))
    (growth := fun c _ =>
      20 * setup.ivLen c.1 + 20 * setup.nMult c.1 + 10 * setup.lam c.1 +
        4 * setup.nMask c.1 + 38)
    (by realize_ppt) (by realize_ppt [lazyH5LogHandlerWord, canonicalizeWordH5Query])
    (.const ([], [])) (fun _ _ => True) (fun _ => trivial)
    (show ComputableInPolyTime _ (encProd (encProd encUnary encWordCRTInput) encBits) encUnary by
      realize_ppt).polyBounded
    fun c req st _ res hres => ⟨trivial, lazyH5LogHandlerWord_growth _ _ _ _ req st hres⟩

private theorem isPPTOn_runBadH5WordWithRunner {Out : Type} {encOut : Out ↪ List Bool}
    (setup : WordG85Setup) (runner : ℕ → WordCRTInput → ProbComp Out)
    (hrunner : IsPPTOn (encProd encUnary encWordCRTInput) encOut (fun c => runner c.1 c.2)) :
    IsPPTOn encWordBadH5Args (encProd encBits (encProd encBits encOut))
      (runBadH5WordWithRunner setup runner) := by
  have _ := setup.Com.openSample_ppt
  have _ := setup.ivGen_ppt
  have _ : IsPPTOn encWordBadH5Args (encList encBits) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun _ => BitString.sampleList (setup.lam a.n)) :=
    IsPPTOn.mapMWith (element := encUnary) (by realize_ppt) (by realize_ppt)
  have _ : IsPPTOn encWordBadH5Args (encList encBits) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun j => setup.ivGen a.n a.ck j) :=
    IsPPTOn.mapMWith (element := encUnary) (by realize_ppt) (by realize_ppt)
  have _ : IsPPTOn encWordBadH5Args (encList encWordGateTable) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun _ =>
        (List.range (setup.nMult a.n)).mapM fun _ => BitString.sampleList (setup.nMask a.n)) :=
    IsPPTOn.mapMWith (element := encUnary)
      (IsPPTOn.mapMWith (element := encUnary) (by realize_ppt) (by realize_ppt)) (by realize_ppt)
  realize_ppt [runBadH5WordWithRunner]

private theorem isPPTOn_runBadH5WordWithChallenge (setup : WordG85Setup)
    (adv : WordCRTAdversary) (hadv : IsOraclePPT encBool adv) :
    IsPPTOn encWordBadH5Args encWordBadH5Result (runBadH5WordWithChallenge setup adv) := by
  have hrun := isPPTOn_runBadH5WordWithRunner setup
    (fun m inp =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord (setup.ivLen m) (setup.nMult m) (setup.lam m) (setup.nMask m)))
        (adv m (encWordCRTInput inp))).run [])
    (isPPTOn_runLazyH5 setup adv hadv)
  have hmap : IsPPTOn encWordBadH5Args encWordBadH5Result (fun a =>
      (fun r => ⟨r.1, r.2.1, r.2.2.2⟩) <$> runBadH5WordWithRunner setup
        (fun m inp =>
          (OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (lazyH5HandlerWord (setup.ivLen m) (setup.nMult m) (setup.lam m) (setup.nMask m)))
            (adv m (encWordCRTInput inp))).run []) a) := by
    realize_ppt
  refine hmap.congr fun a => ?_
  simp [runBadH5WordWithChallenge, runBadH5WordWithRunner, pmf_norm]

private theorem computableInPolyTime_badH5WordPred (setup : WordG85Setup)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n jStar : γ → ℕ} {ck ivStar dStar cStar : γ → List Bool}
    {m0 : γ → CommitMsg (List Bool) (List Bool)} {q : γ → WordH5Query}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hj : ComputableInPolyTime jStar encIn encUnary)
    (hiv : ComputableInPolyTime ivStar encIn encBits)
    (hd : ComputableInPolyTime dStar encIn encBits)
    (hm : ComputableInPolyTime m0 encIn encCommitMsg)
    (hc : ComputableInPolyTime cStar encIn encBits)
    (hq : ComputableInPolyTime q encIn encWordH5Query) :
    ComputableInPolyTime
      (fun x => badH5WordPred setup (n x) (ck x) (jStar x) (ivStar x) (dStar x) (m0 x) (cStar x)
        (q x))
      encIn encBool := by
  realize_ppt [badH5WordPred]

attribute [local fun_prop] computableInPolyTime_badH5WordPred

private theorem isPPT_badH5HidingReductionWordImpl (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    (badH5HidingReductionWordImpl setup adv).IsPPT := by
  have _ := isPPTOn_runBadH5WordWithChallenge setup adv hadv
  exact ⟨by realize_ppt [badH5HidingReductionWordImpl],
    by realize_ppt [badH5HidingReductionWordImpl]⟩

private theorem isPPTOn_badH5BindingReductionWordImpl (setup : WordG85Setup)
    (adv : WordCRTAdversary) (hadv : IsOraclePPT encBool adv) :
    IsPPTOn (encProd encUnary encBits) encWordBindingCollision
      (fun p => badH5BindingReductionWordImpl setup adv p.1 p.2) := by
  have _ := isPPTOn_runBadH5WordWithRunner setup (runLazyH5LogWord setup adv)
    (isPPTOn_runLazyH5Log setup adv hadv)
  have _ := setup.Com.openSample_ppt
  realize_ppt [badH5BindingReductionWordImpl, badH5BindingSlotWord]

/-! ### 5. Eager-vs-lazy `H5` simulation and exact advantage equalities -/

/-- Width and gate-range invariant for a single entry `(q, ans)` of `WordH5Cache`. -/
private structure CanonicalH5Entry (ivLen nMult lam nMask : ℕ)
    (entry : WordH5Query × List Bool) : Prop where
  /-- The cached IV word has canonical length `ivLen`. -/
  iv_length : entry.1.iv.length = ivLen
  /-- The cached gate index lies below `nMult`. -/
  gate_lt : entry.1.gate < nMult
  /-- The cached label word has canonical length `lam`. -/
  label_length : entry.1.label.length = lam
  /-- The cached `H5` mask answer has length `nMask`. -/
  ans_length : entry.2.length = nMask

/-- Every entry in `cache` satisfies `CanonicalH5Entry`. -/
private abbrev CanonicalH5Cache (ivLen nMult lam nMask : ℕ) (cache : WordH5Cache) : Prop :=
  ∀ e ∈ cache, CanonicalH5Entry ivLen nMult lam nMask e

private def repH5Cache (ivLen nMult lam nMask : ℕ) :
    WordH5Cache → List (H5Query (BitString ivLen) nMult lam × (Fin nMask → ZMod 2))
  | [] => []
  | (q, ans) :: rest =>
    if h : q.gate < nMult then
      (⟨BitString.ofList ivLen q.iv, ⟨q.gate, h⟩, bitsToZMod lam q.label⟩,
        bitsToZMod nMask ans) :: repH5Cache ivLen nMult lam nMask rest
    else
      repH5Cache ivLen nMult lam nMask rest

section CacheSimulation

variable {ivLen nMult lam nMask : ℕ}

private theorem beq_canonical_query_iff
    {q q' : WordH5Query} (hq : q.gate < nMult) (hq' : q'.gate < nMult)
    (hiv' : q'.iv.length = ivLen) (hlab' : q'.label.length = lam) :
    ((⟨BitString.ofList ivLen q.iv, ⟨q.gate, hq⟩, bitsToZMod lam q.label⟩ :
        H5Query (BitString ivLen) nMult lam) ==
      ⟨BitString.ofList ivLen q'.iv, ⟨q'.gate, hq'⟩, bitsToZMod lam q'.label⟩) =
      (canonicalizeWordH5Query ivLen lam q == q') := by
  cases q' with | mk iv' g' lab' =>
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, canonicalizeWordH5Query, H5Query.mk.injEq, Fin.mk.injEq,
    WordH5Query.mk.injEq]
  have hiv : BitString.ofList ivLen q.iv = BitString.ofList ivLen iv' ↔
      BitString.listRow ivLen 0 q.iv = iv' := by
    rw [BitString.listRow_zero]
    exact ⟨fun h => by rw [h, BitString.ofFn_ofList hiv'],
      fun h => by simpa [BitString.ofList_ofFn] using congrArg (BitString.ofList ivLen) h⟩
  have hlab : bitsToZMod lam q.label = bitsToZMod lam lab' ↔
      BitString.listRow lam 0 q.label = lab' := by
    rw [← zmodToBits_bitsToZMod_eq_listRow]
    exact ⟨fun h => by rw [h, zmodToBits_bitsToZMod hlab'],
      fun h => by simpa using congrArg (bitsToZMod lam) h⟩
  rw [hiv, hlab]

private theorem lookup_repH5Cache
    (cache : WordH5Cache) (hinv : CanonicalH5Cache ivLen nMult lam nMask cache)
    (q : WordH5Query) (hq : q.gate < nMult) :
    (repH5Cache ivLen nMult lam nMask cache).lookup
        ⟨BitString.ofList ivLen q.iv, ⟨q.gate, hq⟩, bitsToZMod lam q.label⟩ =
      (cache.lookup (canonicalizeWordH5Query ivLen lam q)).map (bitsToZMod nMask) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', ans'⟩
    have hhd := hinv (q', ans') List.mem_cons_self
    simp only [repH5Cache, hhd.gate_lt, ↓reduceDIte, List.lookup,
      beq_canonical_query_iff hq hhd.gate_lt hhd.iv_length hhd.label_length]
    cases canonicalizeWordH5Query ivLen lam q == q'
    · exact ih fun e he => hinv e (List.mem_cons_of_mem _ he)
    · rfl

private theorem canonicalH5Cache_step
    {req : Unit × List Bool} {cache : WordH5Cache}
    (hinv : CanonicalH5Cache ivLen nMult lam nMask cache)
    {res : List Bool × WordH5Cache}
    (hmem : res ∈ (ProbComp.eval (lazyH5HandlerWord ivLen nMult lam nMask req cache)).support) :
    CanonicalH5Cache ivLen nMult lam nMask res.2 := by
  dsimp only [lazyH5HandlerWord] at hmem
  by_cases hlt : (wordH5QueryDecoder.decode req.2).gate < nMult
  · simp only [hlt, ↓reduceIte, ProbComp.eval_memoize] at hmem
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with
      ⟨_, heq⟩ | ⟨_, hv, heq⟩
    · exact heq ▸ hinv
    · rw [BitString.eval_sampleList] at hv
      rw [heq]
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨BitString.length_listRow .., hlt, BitString.length_listRow ..,
          BitString.length_of_mem_support_uniformList hv⟩
      · exact hinv e htl
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    exact hmem ▸ hinv

private theorem lazyH5HandlerWord_step_sim
    (req : Unit × List Bool) (cache : WordH5Cache)
    (hinv : CanonicalH5Cache ivLen nMult lam nMask cache) :
    (ProbComp.eval (lazyH5HandlerWord ivLen nMult lam nMask req cache)).map
        (fun x => (x.1, repH5Cache ivLen nMult lam nMask x.2)) =
      ProbOracleComp.runWith
        (Cslib.memoize fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2))
        (liftWordH5Step ivLen nMult lam nMask req)
        (repH5Cache ivLen nMult lam nMask cache) := by
  dsimp only [lazyH5HandlerWord, liftWordH5Step]
  set q := wordH5QueryDecoder.decode req.2
  by_cases hlt : q.gate < nMult
  · simp only [hlt, ↓reduceIte, ↓reduceDIte, ProbComp.eval_memoize, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query]
    have hlookEq := lookup_repH5Cache cache hinv q hlt
    cases hlook : cache.lookup (canonicalizeWordH5Query ivLen lam q) with
    | some ans =>
      -- Cache hit: both handlers return the stored answer without modifying the cache.
      rw [hlook] at hlookEq
      rw [Cslib.memoize_of_some _ _ _ _ hlook, Cslib.memoize_of_some _ _ _ _ hlookEq]
      obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
      have hlen : ans.length = nMask :=
        (hinv (canonicalizeWordH5Query ivLen lam q, ans) (by simp [hlist])).ans_length
      simp [zmodToBits_bitsToZMod hlen]
    | none =>
      -- Cache miss: align uniform `BitString.sampleList` draws with typed `ZMod 2` rows.
      rw [hlook] at hlookEq
      rw [Cslib.memoize_of_none _ _ _ hlook, Cslib.memoize_of_none _ _ _ hlookEq,
        ← eval_map_bitsToZMod_sampleList nMask]
      simp only [pmf_norm, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ans hans => ?_
      rw [BitString.eval_sampleList] at hans
      have hlen := BitString.length_of_mem_support_uniformList hans
      dsimp only [repH5Cache, canonicalizeWordH5Query]
      rw [← zmodToBits_bitsToZMod_eq_listRow lam q.label]
      simp [hlt, BitString.listRow_zero, BitString.ofList_ofFn, zmodToBits_bitsToZMod hlen]
  · simp [hlt]

private theorem eval_lazyH5_run_eq (prog : FunctionOracleComp Unit Bool) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord ivLen nMult lam nMask)) prog).run [])).map
        (fun res => (res.1, repH5Cache ivLen nMult lam nMask res.2)) =
      ProbOracleComp.runWith
        (Cslib.memoize fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2))
        (liftWordH5 ivLen nMult lam nMask prog) [] := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, liftWordH5,
    ProbOracleComp.runWith_interpret_sumHandler]
  exact ProbOracleComp.runWith_map_state_of_invariant
    (fun req s => ProbComp.eval (lazyH5HandlerWord ivLen nMult lam nMask req s)) _
    (repH5Cache ivLen nMult lam nMask) (CanonicalH5Cache ivLen nMult lam nMask)
    (fun _ _ hs _ _ hm => canonicalH5Cache_step hs hm)
    (fun req s hs => lazyH5HandlerWord_step_sim req s hs)
    prog [] (fun _ h => by simp at h)

private abbrev CanonicalH5Query (ivLen nMult lam : ℕ) (q : WordH5Query) : Prop :=
  q.iv.length = ivLen ∧ q.gate < nMult ∧ q.label.length = lam

private def repH5Log (ivLen nMult lam : ℕ) :
    List WordH5Query → List (H5Query (BitString ivLen) nMult lam)
  | [] => []
  | q :: rest =>
    if h : q.gate < nMult then
      ⟨BitString.ofList ivLen q.iv, ⟨q.gate, h⟩, bitsToZMod lam q.label⟩ ::
        repH5Log ivLen nMult lam rest
    else
      repH5Log ivLen nMult lam rest

private theorem canonicalH5LogState_step
    {req : Unit × List Bool} {st : WordH5Cache × List WordH5Query}
    (hinv : CanonicalH5Cache ivLen nMult lam nMask st.1 ∧
      ∀ q ∈ st.2, CanonicalH5Query ivLen nMult lam q)
    {res : List Bool × (WordH5Cache × List WordH5Query)}
    (hmem : res ∈ (ProbComp.eval (lazyH5LogHandlerWord ivLen nMult lam nMask req st)).support) :
    CanonicalH5Cache ivLen nMult lam nMask res.2.1 ∧
      ∀ q ∈ res.2.2, CanonicalH5Query ivLen nMult lam q := by
  dsimp only [lazyH5LogHandlerWord] at hmem
  by_cases hlt : (wordH5QueryDecoder.decode req.2).gate < nMult
  · simp only [hlt, ↓reduceIte] at hmem
    supp_cases hmem with ⟨⟨ans, cache'⟩, hmemC, rfl⟩
    have hsub : (ans, cache') ∈
        (ProbComp.eval (lazyH5HandlerWord ivLen nMult lam nMask req st.1)).support := by
      simpa [lazyH5HandlerWord, hlt] using hmemC
    refine ⟨canonicalH5Cache_step hinv.1 hsub, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact ⟨BitString.length_listRow .., hlt, BitString.length_listRow ..⟩
    · exact hinv.2 q htl
  · simp only [hlt, ↓reduceIte] at hmem
    supp_cases hmem
    exact hinv

private theorem lazyH5LogHandlerWord_step_sim
    (req : Unit × List Bool) (st : WordH5Cache × List WordH5Query)
    (hinv : CanonicalH5Cache ivLen nMult lam nMask st.1 ∧
      ∀ q ∈ st.2, CanonicalH5Query ivLen nMult lam q) :
    (ProbComp.eval (lazyH5LogHandlerWord ivLen nMult lam nMask req st)).map
        (fun x => (x.1, (repH5Cache ivLen nMult lam nMask x.2.1,
          repH5Log ivLen nMult lam x.2.2))) =
      ProbOracleComp.runWith
        (fun q (s : List (H5Query (BitString ivLen) nMult lam × (Fin nMask → ZMod 2)) ×
            List (H5Query (BitString ivLen) nMult lam)) =>
          (Cslib.memoize (fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2)) q s.1).map
            fun (v, c') => (v, (c', q :: s.2)))
        (liftWordH5Step ivLen nMult lam nMask req)
        (repH5Cache ivLen nMult lam nMask st.1, repH5Log ivLen nMult lam st.2) := by
  dsimp only [lazyH5LogHandlerWord, liftWordH5Step]
  set q := wordH5QueryDecoder.decode req.2
  by_cases hlt : q.gate < nMult
  · have hbase := lazyH5HandlerWord_step_sim req st.1 hinv.1
    dsimp only [lazyH5HandlerWord, liftWordH5Step] at hbase
    simp only [show (wordH5QueryDecoder.decode req.2) = q from rfl, hlt, ↓reduceIte, ↓reduceDIte,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query] at hbase
    have hiv : BitString.ofList ivLen (canonicalizeWordH5Query ivLen lam q).iv =
        BitString.ofList ivLen q.iv := by
      dsimp only [canonicalizeWordH5Query]
      rw [BitString.listRow_zero, BitString.ofList_ofFn]
    have hlab : bitsToZMod lam (canonicalizeWordH5Query ivLen lam q).label =
        bitsToZMod lam q.label := by
      dsimp only [canonicalizeWordH5Query]
      rw [← zmodToBits_bitsToZMod_eq_listRow, bitsToZMod_zmodToBits]
    have hmap := congrArg (PMF.map fun (ans, c') =>
      (ans, (c', (⟨BitString.ofList ivLen q.iv, ⟨q.gate, hlt⟩, bitsToZMod lam q.label⟩ :
        H5Query (BitString ivLen) nMult lam) :: repH5Log ivLen nMult lam st.2))) hbase
    simp only [hlt, ↓reduceIte, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_bind, PMF.pure_map,
      PMF.map_comp, Function.comp_def, Prod.map, id_eq]
    rw [← PMF.bind_pure_comp, PMF.bind_map] at hmap
    simpa only [repH5Log, show (canonicalizeWordH5Query ivLen lam q).gate = q.gate from rfl,
      hlt, ↓reduceDIte, hiv, hlab, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hmap
  · simp [hlt]

private theorem eval_lazyH5Log_run_eq (prog : FunctionOracleComp Unit Bool) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5LogHandlerWord ivLen nMult lam nMask)) prog).run ([], []))).map
        (fun res => (res.1, (repH5Cache ivLen nMult lam nMask res.2.1,
          repH5Log ivLen nMult lam res.2.2))) =
      ProbOracleComp.runWith
        (fun q (s : List (H5Query (BitString ivLen) nMult lam × (Fin nMask → ZMod 2)) ×
            List (H5Query (BitString ivLen) nMult lam)) =>
          (Cslib.memoize (fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2)) q s.1).map
            fun (v, c') => (v, (c', q :: s.2)))
        (liftWordH5 ivLen nMult lam nMask prog) ([], []) := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, liftWordH5,
    ProbOracleComp.runWith_interpret_sumHandler]
  exact ProbOracleComp.runWith_map_state_of_invariant
    (fun req s => ProbComp.eval (lazyH5LogHandlerWord ivLen nMult lam nMask req s)) _
    (fun s => (repH5Cache ivLen nMult lam nMask s.1, repH5Log ivLen nMult lam s.2))
    (fun s => CanonicalH5Cache ivLen nMult lam nMask s.1 ∧
      ∀ q ∈ s.2, CanonicalH5Query ivLen nMult lam q)
    (fun _ _ hs _ _ hm => canonicalH5LogState_step hs hm)
    (fun req s hs => lazyH5LogHandlerWord_step_sim req s hs)
    prog ([], []) ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

end CacheSimulation

private def badH5TypedOpen (setup : WordG85Setup) (n : ℕ) (ck : List Bool)
    (jStar : Fin (setup.qTok n)) (dStar : Fin (setup.lam n) → ZMod 2)
    (q : H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n)) : List Bool :=
  zmodToBits (q.label +
    bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val q.gate.val) + dStar)

private def badH5TypedPred (setup : WordG85Setup) (n : ℕ) (ck : List Bool)
    (jStar : Fin (setup.qTok n)) (ivStar : BitString (setup.ivLen n))
    (dStar : Fin (setup.lam n) → ZMod 2) (cStar : List Bool)
    (q : H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n)) : Bool :=
  decide (q.iv = ivStar) &&
    decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
      (badH5TypedOpen setup n ck jStar dStar q) = cStar)

private theorem badH5WordPred_eq_typed (setup : WordG85Setup) (n : ℕ) (ck : List Bool)
    (jStar : Fin (setup.qTok n)) {ivStar : List Bool} (hiv : ivStar.length = setup.ivLen n)
    (dStar : Fin (setup.lam n) → ZMod 2) (cStar : List Bool) {q : WordH5Query}
    (hq : CanonicalH5Query (setup.ivLen n) (setup.nMult n) (setup.lam n) q) :
    badH5WordPred setup n ck jStar.val ivStar (zmodToBits dStar)
      (setup.msgs n ck jStar.val) cStar q =
      badH5TypedPred setup n ck jStar (BitString.ofList (setup.ivLen n) ivStar) dStar cStar
        ⟨BitString.ofList (setup.ivLen n) q.iv, ⟨q.gate, hq.2.1⟩,
          bitsToZMod (setup.lam n) q.label⟩ := by
  have hivEq : decide (q.iv = ivStar) =
      decide (BitString.ofList (setup.ivLen n) q.iv =
        BitString.ofList (setup.ivLen n) ivStar) := by
    rw [decide_eq_decide]
    exact ⟨fun h => h ▸ rfl, fun h => by
      have := congrArg List.ofFn h
      rwa [BitString.ofFn_ofList hq.1, BitString.ofFn_ofList hiv] at this⟩
  simp only [badH5TypedPred, badH5TypedOpen, badH5WordPred, hivEq, ← zmodToBits_add3,
    bitsToZMod_zmodToBits]
  rfl

private theorem any_badH5WordPred_eq_rep (setup : WordG85Setup) (n : ℕ) (ck : List Bool)
    (jStar : Fin (setup.qTok n)) {ivStar : List Bool} (hiv : ivStar.length = setup.ivLen n)
    (dStar : Fin (setup.lam n) → ZMod 2) (cStar : List Bool) (cache : WordH5Cache)
    (hinv : CanonicalH5Cache (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
      cache) :
    (cache.any fun e => badH5WordPred setup n ck jStar.val ivStar (zmodToBits dStar)
        (setup.msgs n ck jStar.val) cStar e.1) =
      ((repH5Cache (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n) cache).any
        fun e => badH5TypedPred setup n ck jStar
          (BitString.ofList (setup.ivLen n) ivStar) dStar cStar e.1) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, ans⟩
    have hhd := hinv (q, ans) List.mem_cons_self
    have hq : CanonicalH5Query (setup.ivLen n) (setup.nMult n) (setup.lam n) q :=
      ⟨hhd.iv_length, hhd.gate_lt, hhd.label_length⟩
    simp only [repH5Cache, hhd.gate_lt, ↓reduceDIte, List.any_cons,
      badH5WordPred_eq_typed setup n ck jStar hiv dStar cStar hq,
      ih fun e he => hinv e (List.mem_cons_of_mem _ he)]

private theorem find_badH5WordPred_eq_rep (setup : WordG85Setup) (n : ℕ) (ck : List Bool)
    (jStar : Fin (setup.qTok n)) {ivStar : List Bool} (hiv : ivStar.length = setup.ivLen n)
    (dStar : Fin (setup.lam n) → ZMod 2) (cStar : List Bool) (log : List WordH5Query)
    (hinv : ∀ q ∈ log, CanonicalH5Query (setup.ivLen n) (setup.nMult n) (setup.lam n) q) :
    (log.find? fun q => badH5WordPred setup n ck jStar.val ivStar (zmodToBits dStar)
        (setup.msgs n ck jStar.val) cStar q).map
        (fun q => BitString.listXor (setup.lam n)
          [q.label, setup.baseLabel n ck jStar.val q.gate, zmodToBits dStar]) =
      ((repH5Log (setup.ivLen n) (setup.nMult n) (setup.lam n) log).find?
        (badH5TypedPred setup n ck jStar (BitString.ofList (setup.ivLen n) ivStar) dStar cStar)).map
        (badH5TypedOpen setup n ck jStar dStar) := by
  induction log with
  | nil => rfl
  | cons q tl ih =>
    have hhd := hinv q List.mem_cons_self
    rw [repH5Log, dite_eq_left hhd.2.1, List.find?_cons, List.find?_cons,
      badH5WordPred_eq_typed setup n ck jStar hiv dStar cStar hhd]
    cases badH5TypedPred setup n ck jStar (BitString.ofList (setup.ivLen n) ivStar) dStar cStar
        ⟨BitString.ofList (setup.ivLen n) q.iv, ⟨q.gate, hhd.2.1⟩,
          bitsToZMod (setup.lam n) q.label⟩
    · exact ih fun q' hq' => hinv q' (List.mem_cons_of_mem _ hq')
    · simp only [Option.map_some, badH5TypedOpen, ← zmodToBits_add3, bitsToZMod_zmodToBits]

private theorem eval_lazyH5_any_eq_eager_log (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n)) {ivStar : List Bool}
    (hiv : ivStar.length = setup.ivLen n) (dStar : Fin (setup.lam n) → ZMod 2)
    (cStar : List Bool)
    (tok : Fin (setup.qTok n) →
      CRTProofToken (List Bool) (BitString (setup.ivLen n)) (setup.nMult n)
        (setup.lam n) (setup.nMask n)) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord (setup.ivLen n) (setup.nMult n)
            (setup.lam n) (setup.nMask n)))
        (adv n (encWordCRTInput ⟨ck, List.ofFn fun j =>
          ⟨(tok j).com, List.ofFn (tok j).iv, zmodToBits (tok j).d,
            List.ofFn fun e => zmodToBits ((tok j).cmult e)⟩⟩))).run [])).map
        (fun res => res.2.any fun e => badH5WordPred setup n ck jStar.val ivStar
          (zmodToBits dStar) (setup.msgs n ck jStar.val) cStar e.1) =
      (PMF.uniformOfFintype (H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n) →
        Fin (setup.nMask n) → ZMod 2)).bind fun h5 =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (h5 q, q :: log))
          (adv.toTyped (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
            (setup.qTok n) n ck tok) []).map fun res => res.2.any fun q =>
              decide (q.iv = BitString.ofList (setup.ivLen n) ivStar) &&
                decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
                  (zmodToBits (q.label +
                    bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val q.gate.val) +
                    dStar)) = cStar) := by
  rw [RandomOracle.eager_log_any_eq_memoize_any]
  change _ = (ProbOracleComp.runWith _ (liftWordH5 _ _ _ _ _) []).map _
  rw [← eval_lazyH5_run_eq, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun res hres => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hres
  have hinv := ProbOracleComp.runWith_invariant _
    (CanonicalH5Cache (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n))
    (fun _ _ hs _ _ hm => canonicalH5Cache_step hs hm) _ []
    (fun _ h => by simp at h) res.1 res.2 hres
  refine (any_badH5WordPred_eq_rep setup n ck jStar hiv dStar cStar res.2 hinv).trans ?_
  congr 1

private theorem eval_lazyH5Log_find_eq_eager_log (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n)) {ivStar : List Bool}
    (hiv : ivStar.length = setup.ivLen n) (dStar : Fin (setup.lam n) → ZMod 2)
    (cStar : List Bool)
    (tok : Fin (setup.qTok n) →
      CRTProofToken (List Bool) (BitString (setup.ivLen n)) (setup.nMult n)
        (setup.lam n) (setup.nMask n)) :
    (ProbComp.eval (runLazyH5LogWord setup adv n ⟨ck, List.ofFn fun j =>
          ⟨(tok j).com, List.ofFn (tok j).iv, zmodToBits (tok j).d,
            List.ofFn fun e => zmodToBits ((tok j).cmult e)⟩⟩)).map
        (fun res => (res.2.2.find? fun q => badH5WordPred setup n ck jStar.val ivStar
          (zmodToBits dStar) (setup.msgs n ck jStar.val) cStar q).map fun q =>
            BitString.listXor (setup.lam n)
              [q.label, setup.baseLabel n ck jStar.val q.gate, zmodToBits dStar]) =
      (PMF.uniformOfFintype (H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n) →
        Fin (setup.nMask n) → ZMod 2)).bind fun h5 =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (h5 q, q :: log))
          (adv.toTyped (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
            (setup.qTok n) n ck tok) []).map fun res =>
              (res.2.find?
                (badH5TypedPred setup n ck jStar (BitString.ofList (setup.ivLen n) ivStar)
                  dStar cStar)).map
                (badH5TypedOpen setup n ck jStar dStar) := by
  have hlog := congrArg (PMF.map fun qs =>
      (qs.find?
        (badH5TypedPred setup n ck jStar (BitString.ofList (setup.ivLen n) ivStar) dStar cStar)).map
        (badH5TypedOpen setup n ck jStar dStar))
    (RandomOracle.eager_log_eq_memoize_log (adv.toTyped (setup.ivLen n) (setup.nMult n)
      (setup.lam n) (setup.nMask n) (setup.qTok n) n ck tok))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hlog
  dsimp only [runLazyH5LogWord]
  rw [hlog]
  change _ = (ProbOracleComp.runWith _ (liftWordH5 _ _ _ _ _) ([], [])).map _
  rw [← eval_lazyH5Log_run_eq, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun res hres => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hres
  exact find_badH5WordPred_eq_rep setup n ck jStar hiv dStar cStar res.2.2
    (ProbOracleComp.runWith_invariant _
      (fun s => CanonicalH5Cache (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n) s.1 ∧
        ∀ q ∈ s.2, CanonicalH5Query (setup.ivLen n) (setup.nMult n) (setup.lam n) q)
      (fun _ _ hs _ _ hm => canonicalH5LogState_step hs hm) _ ([], [])
      ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ res.1 res.2 hres).2

private theorem eval_sample_d (k width : ℕ) :
    ProbComp.eval ((List.range k).mapM fun _ => BitString.sampleList width) =
      (PMF.uniformOfFintype (Fin k → Fin width → ZMod 2)).map
        fun d => List.ofFn fun j => zmodToBits (d j) := by
  rw [eval_mapM_range_eq_pi_map,
    ← ProbComp.eval_pi_uniform (m := k) (α := fun _ => Fin width → ZMod 2)]
  have hcongr : ∀ _ : Fin k,
      ProbComp.eval (bitsToZMod width <$> BitString.sampleList width) =
        ProbComp.eval (ProbComp.uniform (Fin width → ZMod 2)) := fun _ => by
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, eval_map_bitsToZMod_sampleList]
  rw [← ProbComp.eval_pi_congr hcongr, ProbComp.eval_pi_map, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun d hd => ?_
  refine congrArg List.ofFn (funext fun j => (zmodToBits_bitsToZMod ?_).symm)
  have hj := (ProbComp.mem_support_pi_iff _ d).mp hd j
  rw [BitString.eval_sampleList] at hj
  exact BitString.length_of_mem_support_uniformList hj

private theorem eval_sample_cmult (qTok nMult nMask : ℕ) :
    ProbComp.eval ((List.range qTok).mapM fun _ =>
        (List.range nMult).mapM fun _ => BitString.sampleList nMask) =
      (PMF.uniformOfFintype (Fin qTok → Fin nMult → Fin nMask → ZMod 2)).map
        fun cm => List.ofFn fun j => List.ofFn fun e => zmodToBits (cm j e) := by
  rw [eval_mapM_range_eq_pi_map,
    ← ProbComp.eval_pi_uniform (m := qTok) (α := fun _ => Fin nMult → Fin nMask → ZMod 2)]
  have hrow : ∀ _ : Fin qTok,
      ProbComp.eval ((List.range nMult).mapM fun _ => BitString.sampleList nMask) =
      ProbComp.eval ((fun r => List.ofFn fun e => zmodToBits (r e)) <$>
        ProbComp.uniform (Fin nMult → Fin nMask → ZMod 2)) := fun _ => by
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, eval_sample_d]
  rw [ProbComp.eval_pi_congr hrow, ProbComp.eval_pi_map, PMF.map_comp]
  rfl

private theorem eval_sample_rOthers (setup : WordG85Setup) (n : ℕ) (jStar : Fin (setup.qTok n)) :
    ProbComp.eval (OracleComp.pi fun j : Fin (setup.qTok n) =>
        if j = jStar then pure (0 : Fin (setup.lam n) → ZMod 2)
        else bitsToZMod (setup.lam n) <$> setup.Com.openSample n) =
      (ProbComp.eval (OracleComp.pi fun j : Fin (setup.qTok n) =>
        if j.val = jStar.val then pure (List.replicate (setup.lam n) false)
        else setup.Com.openSample n)).map (fun r j => bitsToZMod (setup.lam n) (r j)) := by
  rw [← ProbComp.eval_pi_map]
  refine ProbComp.eval_pi_congr fun j => ?_
  by_cases hj : j = jStar
  · simp [hj, bitsToZMod_replicate_false]
  · simp [hj, show j.val ≠ jStar.val from fun h => hj (Fin.ext h)]

private theorem eval_runBadH5WordWithRunner_eq {Out β : Type} (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (runner : ℕ → WordCRTInput → ProbComp Out)
    (fWord : List Bool → List Bool → Out → β)
    (fTyped : BitString (setup.ivLen n) → (Fin (setup.lam n) → ZMod 2) →
      List (H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n)) → β)
    (ck : List Bool) (jStar : Fin (setup.qTok n)) (cStar : List Bool)
    (hstep : ∀ (ivStar : List Bool), ivStar.length = setup.ivLen n →
      ∀ (dStar : Fin (setup.lam n) → ZMod 2)
        (tok : Fin (setup.qTok n) →
          CRTProofToken (List Bool) (BitString (setup.ivLen n)) (setup.nMult n)
            (setup.lam n) (setup.nMask n)),
        (ProbComp.eval (runner n ⟨ck, List.ofFn fun j =>
            ⟨(tok j).com, List.ofFn (tok j).iv, zmodToBits (tok j).d,
              List.ofFn fun e => zmodToBits ((tok j).cmult e)⟩⟩)).map
            (fWord ivStar (zmodToBits dStar)) =
          (PMF.uniformOfFintype (H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n) →
            Fin (setup.nMask n) → ZMod 2)).bind fun h5 =>
            (ProbOracleComp.runWith (fun q log => PMF.pure (h5 q, q :: log))
              (adv.toTyped (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
                (setup.qTok n) n ck tok) []).map fun res =>
                  fTyped (BitString.ofList (setup.ivLen n) ivStar) dStar res.2) :
    (ProbComp.eval (runBadH5WordWithRunner setup runner ⟨n, ck, jStar.val, cStar⟩)).map
        (fun (ivStar, dStar, out) => fWord ivStar dStar out) =
      (ProbComp.eval (runBadH5WithChallenge (setup.toTyped adv n) ck jStar cStar)).map
        (fun ⟨ivStar, dStar, qs⟩ => fTyped ivStar dStar qs) := by
  dsimp only [runBadH5WordWithRunner, runBadH5WithChallenge, WordG85Setup.toTyped,
    openingCommitmentZMod]
  simp only [samplePi_eq_pi, ProbComp.eval_uniform, ProbOracleComp.eval_runState, pmf_norm]
  rw [eval_mapM_range_eq_pi_map, eval_sample_d, eval_mapM_range_eq_pi_map,
    eval_sample_cmult, PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _)),
    eval_sample_rOthers]
  simp only [PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun rO hrO => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _)), ProbComp.eval_pi_map]
  simp only [PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ivs hivs => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun cmult _ => ?_
  have hivLen (j : Fin (setup.qTok n)) : (ivs j).length = setup.ivLen n :=
    setup.ivGen_len n ck j.val (ivs j) ((ProbComp.mem_support_pi_iff _ ivs).mp hivs j)
  have hrLen (j : Fin (setup.qTok n)) : (rO j).length = setup.lam n := by
    have hj := (ProbComp.mem_support_pi_iff _ rO).mp hrO j
    by_cases h : j.val = jStar.val
    · simp only [h, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hj
      simp [hj]
    · simp only [h, ↓reduceIte] at hj
      exact setup.openSample_len n (rO j) hj
  let tok : Fin (setup.qTok n) →
      CRTProofToken (List Bool) (BitString (setup.ivLen n)) (setup.nMult n)
        (setup.lam n) (setup.nMask n) := fun j =>
    ⟨if j = jStar then cStar else setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val))
      (zmodToBits (bitsToZMod (setup.lam n) (rO j))),
      BitString.ofList (setup.ivLen n) (ivs j), d j, cmult j⟩
  have htok : (List.range (setup.qTok n)).map (fun j =>
      (⟨if j = jStar.val then cStar
        else setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j)) ((List.ofFn rO).getD j []),
        (List.ofFn ivs).getD j [], (List.ofFn fun j => zmodToBits (d j)).getD j [],
        (List.ofFn fun j => List.ofFn fun e => zmodToBits (cmult j e)).getD j []⟩ :
        WordCRTToken)) =
      List.ofFn fun j => ⟨(tok j).com, List.ofFn (tok j).iv, zmodToBits (tok j).d,
        List.ofFn fun e => zmodToBits ((tok j).cmult e)⟩ :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.length_map, List.length_range] at hj
      simp [tok, hj, List.getD_eq_getElem?_getD, Fin.ext_iff,
        BitString.ofFn_ofList (hivLen ⟨j, hj⟩), zmodToBits_bitsToZMod (hrLen ⟨j, hj⟩)]
  rw [htok]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, jStar.isLt, ↓reduceDIte,
    Option.getD_some]
  simpa only [PMF.map, Function.comp_def, Fin.eta, tok] using
    hstep (ivs jStar) (hivLen jStar) (d jStar) tok

private theorem eval_runBadH5WordWithChallenge_any_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n))
    (cStar : List Bool) :
    (ProbComp.eval (runBadH5WordWithChallenge setup adv ⟨n, ck, jStar.val, cStar⟩)).map
        (fun res => res.cache.any fun e => badH5WordPred setup n ck jStar.val res.ivStar
          res.dStar (setup.msgs n ck jStar.val) cStar e.1) =
      (ProbComp.eval (runBadH5WithChallenge (setup.toTyped adv n) ck jStar cStar)).map
        (fun ⟨ivStar, dStar, qs⟩ => qs.any fun q =>
          decide (q.iv = ivStar) &&
            decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
              (zmodToBits (q.label +
                bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val q.gate.val) +
                dStar)) = cStar)) := by
  have h := eval_runBadH5WordWithRunner_eq setup adv n
    (fun m inp =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord (setup.ivLen m) (setup.nMult m) (setup.lam m) (setup.nMask m)))
        (adv m (encWordCRTInput inp))).run [])
    (fun ivStar dStar res =>
      res.2.any fun e => badH5WordPred setup n ck jStar.val ivStar dStar
        (setup.msgs n ck jStar.val) cStar e.1)
    (fun ivStar dStar qs => qs.any fun q =>
      decide (q.iv = ivStar) &&
        decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
          (zmodToBits (q.label +
            bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val q.gate.val) +
            dStar)) = cStar))
    ck jStar cStar
    (fun ivStar hiv dStar tok =>
      eval_lazyH5_any_eq_eager_log setup adv n ck jStar hiv dStar cStar tok)
  simpa only [runBadH5WordWithChallenge, runBadH5WordWithRunner, pmf_norm, PMF.map_comp,
    Function.comp_def] using h

private theorem eval_badH5HidingReductionWordImpl_choose_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (keyWord : List Bool) :
    ProbComp.eval ((badH5HidingReductionWordImpl setup adv).choose n keyWord) =
      ProbComp.eval ((badH5HidingReductionWord setup adv).choose n keyWord) := by
  dsimp only [badH5HidingReductionWordImpl, badH5HidingReductionWord]
  simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, badH5HidingReduction_choose,
    WordG85Setup.toTyped, ProbComp.eval_uniform, ProbComp.eval_pure,
    ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def, pmf_norm]
  let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
  have h := uniformOfFintype_bind_dite_eq_bind_uniform (lt_dyadicSize (setup.qTok n)).le
    (fun jStar : Fin (setup.qTok n) =>
      PMF.pure (Encryption.ChoiceOut.mk
        ⟨encCommitMsg (setup.msgs n ck jStar.val),
         encCommitMsg (setup.msgs n ck jStar.val).bumpBal⟩
        (encWordBadH5HidingState ⟨ck, jStar.val, true⟩)))
    (PMF.pure (Encryption.ChoiceOut.mk
      ⟨encCommitMsg ⟨[], [], 0⟩, encCommitMsg ⟨[], [], 0⟩⟩
      (encWordBadH5HidingState ⟨ck, 0, false⟩)))
  simpa only [dite_eq_ite, pmf_norm] using h

private theorem eval_badH5HidingReductionWordImpl_guess_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (stateWord cStar : List Bool) :
    ProbComp.eval ((badH5HidingReductionWordImpl setup adv).guess n stateWord cStar) =
      ProbComp.eval ((badH5HidingReductionWord setup adv).guess n stateWord cStar) := by
  dsimp only [badH5HidingReductionWordImpl, badH5HidingReductionWord]
  by_cases h : (wordBadH5HidingStateDecoder.decode stateWord).active ∧
      (wordBadH5HidingStateDecoder.decode stateWord).jStar < setup.qTok n
  · rw [ite_eq_left (by simp [h.1, h.2]), dite_eq_left h]
    simp only [badH5HidingReduction_guess, WordG85Setup.toTyped, openingCommitmentZMod, pmf_norm]
    simpa only [PMF.map, Function.comp_def, WordG85Setup.toTyped, openingCommitmentZMod] using
      eval_runBadH5WordWithChallenge_any_eq setup adv n
        (wordBadH5HidingStateDecoder.decode stateWord).ck
        ⟨(wordBadH5HidingStateDecoder.decode stateWord).jStar, h.2⟩ cStar
  · have hfalse : ((wordBadH5HidingStateDecoder.decode stateWord).active &&
        decide ((wordBadH5HidingStateDecoder.decode stateWord).jStar < setup.qTok n)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases ha : (wordBadH5HidingStateDecoder.decode stateWord).active = true
      · exact Or.inr fun hlt => h ⟨ha, hlt⟩
      · exact Or.inl (Bool.eq_false_iff.mpr ha)
    rw [ite_eq_right (by simp [hfalse]), dite_eq_right h]

/-- `badH5HidingReductionWord` is uniform strict PPT (`Encryption.WordAdversary.IsPPT`). -/
theorem isPPT_badH5HidingReductionWord (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    (badH5HidingReductionWord setup adv).IsPPT := by
  have himpl := isPPT_badH5HidingReductionWordImpl setup adv hadv
  exact ⟨himpl.choose.congr fun n keyWord =>
      eval_badH5HidingReductionWordImpl_choose_eq setup adv n keyWord,
    himpl.guess.congr fun ⟨n, stateWord, cStar⟩ =>
      eval_badH5HidingReductionWordImpl_guess_eq setup adv n stateWord cStar⟩

private theorem eval_runBadH5WordWithRunner_find_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n))
    (cStar : List Bool) :
    (ProbComp.eval (runBadH5WordWithRunner setup (runLazyH5LogWord setup adv)
        ⟨n, ck, jStar.val, cStar⟩)).map
        (fun (ivStar, dStar, res) =>
          (res.2.2.find? fun q => badH5WordPred setup n ck jStar.val ivStar dStar
            (setup.msgs n ck jStar.val) cStar q).map fun (q : WordH5Query) =>
              BitString.listXor (setup.lam n)
                [q.label, setup.baseLabel n ck jStar.val q.gate, dStar]) =
      (ProbComp.eval (runBadH5WithChallenge (setup.toTyped adv n) ck jStar cStar)).map
        (fun ⟨ivStar, dStar, qs⟩ =>
          (qs.find? (badH5TypedPred setup n ck jStar ivStar dStar cStar)).map
            (badH5TypedOpen setup n ck jStar dStar)) :=
  eval_runBadH5WordWithRunner_eq (Out := Bool × WordH5Cache × List WordH5Query)
    (β := Option (List Bool)) setup adv n (runLazyH5LogWord setup adv)
    (fun ivStar dStar res =>
      (res.2.2.find? fun q => badH5WordPred setup n ck jStar.val ivStar dStar
        (setup.msgs n ck jStar.val) cStar q).map fun (q : WordH5Query) =>
          BitString.listXor (setup.lam n)
            [q.label, setup.baseLabel n ck jStar.val q.gate, dStar])
    (fun ivStar dStar qs =>
      (qs.find? (badH5TypedPred setup n ck jStar ivStar dStar cStar)).map
        (badH5TypedOpen setup n ck jStar dStar))
    ck jStar cStar
    (fun _ hiv dStar tok =>
      eval_lazyH5Log_find_eq_eager_log setup adv n ck jStar hiv dStar cStar tok)

private theorem eval_badH5BindingSlotWord_eq (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n)) :
    ProbComp.eval (badH5BindingSlotWord setup adv n ck jStar.val) =
      (ProbComp.eval (bitsToZMod (setup.lam n) <$> setup.Com.openSample n)).bind fun rDummy =>
        let m0 := setup.msgs n ck jStar.val
        let cStar := setup.Com.eval n ck (encCommitMsg m0.bumpBal) (zmodToBits rDummy)
        (ProbComp.eval (runBadH5WithChallenge (setup.toTyped adv n) ck jStar cStar)).map
          fun ⟨ivStar, dStar, qs⟩ =>
            ((qs.find? (badH5TypedPred setup n ck jStar ivStar dStar cStar)).map
              (badH5TypedOpen setup n ck jStar dStar)).elim
              (cStar, (encCommitMsg m0, zmodToBits (0 : Fin (setup.lam n) → ZMod 2)),
                (encCommitMsg m0, zmodToBits (0 : Fin (setup.lam n) → ZMod 2)))
              fun r0 => (cStar, (encCommitMsg m0, r0),
                (encCommitMsg m0.bumpBal, zmodToBits rDummy)) := by
  dsimp only [badH5BindingSlotWord]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun rDummy hrD => ?_
  have hrEq := zmodToBits_bitsToZMod (setup.openSample_len n rDummy hrD)
  have hzero : zmodToBits (0 : Fin (setup.lam n) → ZMod 2) =
      List.replicate (setup.lam n) false := by
    rw [← bitsToZMod_replicate_false (setup.lam n),
      zmodToBits_bitsToZMod (List.length_replicate ..)]
  rw [hrEq, hzero]
  let cStar := setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val).bumpBal) rDummy
  let wrap : Option (List Bool) → WordBindingCollision := fun opt =>
    opt.elim (cStar, (encCommitMsg (setup.msgs n ck jStar.val),
      List.replicate (setup.lam n) false),
      (encCommitMsg (setup.msgs n ck jStar.val), List.replicate (setup.lam n) false)) fun r0 =>
      (cStar, (encCommitMsg (setup.msgs n ck jStar.val), r0),
        (encCommitMsg (setup.msgs n ck jStar.val).bumpBal, rDummy))
  have hfind := congrArg (PMF.map wrap)
    (eval_runBadH5WordWithRunner_find_eq setup adv n ck jStar cStar)
  simp only [PMF.map_comp] at hfind
  refine Eq.trans ?_ (hfind.trans ?_)
  · rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ivStar, dStar, _, _, log⟩ _ => ?_
    dsimp only [Function.comp_def, wrap]
    generalize log.find? (fun q => badH5WordPred setup n ck jStar.val ivStar dStar
      (setup.msgs n ck jStar.val) cStar q) = opt
    cases opt <;> rfl
  · refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨ivStar, dStar, qs⟩ _ => rfl

private theorem eval_badH5BindingReductionWordImpl_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (keyWord : List Bool) :
    ProbComp.eval (badH5BindingReductionWordImpl setup adv n keyWord) =
      ProbComp.eval (badH5BindingReductionWord setup adv n keyWord) := by
  dsimp only [badH5BindingReductionWordImpl, badH5BindingReductionWord]
  set ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
  simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_sampleDyadicIndex,
    PMF.bind_map, Function.comp_def]
  have h := uniformOfFintype_bind_dite_eq_bind_uniform (lt_dyadicSize (setup.qTok n)).le
    (fun jStar : Fin (setup.qTok n) =>
      ProbComp.eval (badH5BindingSlotWord setup adv n ck jStar.val))
    (PMF.pure ([], ([], []), ([], [])))
  refine Eq.trans (by simpa only [dite_eq_ite, ProbComp.eval_pure] using h) ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  by_cases hlt : j.val < setup.qTok n
  · simp only [hlt, ↓reduceIte, badH5BindingReduction, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
    rw [eval_badH5BindingSlotWord_eq setup adv n ck jStar]
    dsimp only [WordG85Setup.toTyped, openingCommitmentZMod]
    simp only [ProbComp.eval_pure, PMF.map, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun rDummy _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ivStar, dStar, qs⟩ _ => ?_
    dsimp only
    set predL := badH5TypedPred setup n ck jStar ivStar dStar
      (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val).bumpBal) (zmodToBits rDummy))
    split
    · next q hR =>
      rw [show qs.find? predL = some q from hR]
      simp only [Option.map_some, Option.elim_some, badH5TypedOpen, ProbComp.eval_pure,
        PMF.pure_bind]
    · next hR =>
      rw [show qs.find? predL = none from hR]
      simp only [Option.map_none, Option.elim_none, ProbComp.eval_pure, PMF.pure_bind]
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure]

/-- `badH5BindingReductionWord` is uniform strict PPT in the sense required by
`CommitmentScheme.Binding`. -/
theorem isPPTOn_badH5BindingReductionWord (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    IsPPTOn (encProd encUnary encBits) encWordBindingCollision
      (fun p => badH5BindingReductionWord setup adv p.1 p.2) :=
  (isPPTOn_badH5BindingReductionWordImpl setup adv hadv).congr fun ⟨n, keyWord⟩ =>
    eval_badH5BindingReductionWordImpl_eq setup adv n keyWord

/-- Slot-`jStar` lazy-`H5` hiding/binding experiment for `badH5HidingReductionWord` and
`badH5BindingReductionWord` (total in `jStar : ℕ`, intended for `jStar < setup.qTok n`,
defaulting `ivStar` and `dStar` to `[]` out of range). -/
@[expose] noncomputable def badH5HideSlotGame (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (bHide : Bool) (jStar : ℕ) : Game := do
  let ck ← ProbComp.eval (setup.Com.keyGen n)
  let r ← ProbComp.eval (setup.Com.openSample n)
  let m0 := setup.msgs n ck jStar
  let cStar := setup.Com.eval n ck (encCommitMsg (if bHide then m0.bumpBal else m0)) r
  (ProbComp.eval (runBadH5WordWithChallenge setup adv ⟨n, ck, jStar, cStar⟩)).map fun res =>
    res.cache.any fun e => badH5WordPred setup n ck jStar res.ivStar res.dStar m0 cStar e.1

private theorem eval_typed_hiding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (bHide : Bool) :
    ProbComp.eval ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
        (badH5HidingReduction (setup.toTyped adv n)) bHide) =
      (PMF.uniformOfFintype (Fin (setup.qTok n))).bind fun j =>
        badH5HideSlotGame setup adv n bHide j.val := by
  unfold Commitment.Scheme.hidingExperiment lrExperiment badH5HideSlotGame
  dsimp only [OpeningCommitment.toScheme, Commitment.Scheme.commitment, WordG85Setup.toTyped,
    openingCommitmentZMod]
  simp only [badH5HidingReduction_choose, badH5HidingReduction_guess, ProbComp.eval_uniform,
    ↓reduceIte, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hsel : (MessagePair.mk (setup.msgs n ck j.val) (setup.msgs n ck j.val).bumpBal).select
      bHide = if bHide then (setup.msgs n ck j.val).bumpBal else setup.msgs n ck j.val := by
    cases bHide <;> rfl
  rw [hsel, zmodToBits_bitsToZMod (setup.openSample_len n r hr)]
  exact (eval_runBadH5WordWithChallenge_any_eq setup adv n ck j _).symm

/-- Characterization of `badH5HidingReductionWord`'s hiding game over dyadic slot sampling. -/
theorem eval_word_hiding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (bHide : Bool) :
    setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
        (badH5HidingReductionWord setup adv) bHide n =
      (PMF.uniformOfFintype (Fin (dyadicSize (setup.qTok n)))).bind fun j =>
        if j.val < setup.qTok n then badH5HideSlotGame setup adv n bHide j.val
        else PMF.pure false := by
  dsimp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
    WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme, badH5HideSlotGame]
  simp_rw [← eval_badH5HidingReductionWordImpl_choose_eq,
    ← eval_badH5HidingReductionWordImpl_guess_eq]
  dsimp only [badH5HidingReductionWordImpl]
  simp only [Decoder.decode_enc, and_true, pmf_norm]
  rw [PMF.bind_comm]
  simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  by_cases hlt : j.val < setup.qTok n
  · simp only [hlt, ↓reduceIte, decide_true, Bool.and_self, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, wordBadH5HidingStateDecoder.decode_enc]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by cases bHide <;> rfl
  · simp only [hlt, ↓reduceIte, Bool.false_and, ProbComp.eval_pure, PMF.pure_bind,
      wordBadH5HidingStateDecoder.decode_enc]
    simp [PMF.bind_const]

/-- Exact dyadic-scaled hiding-advantage equality between `CRTDecoupling.badH5HidingReduction`
and `badH5HidingReductionWord` at security parameter `n`. -/
theorem advantage_hidingGame_badH5HidingReductionWord_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) :
    ((setup.qTok n : ℕ) : ℝ) *
        (Experiment.advantage
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) false)
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) true) : ℝ) =
      ((dyadicSize (setup.qTok n) : ℕ) : ℝ) *
        (Game.advantage
          (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
            (badH5HidingReductionWord setup adv) false n)
          (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
            (badH5HidingReductionWord setup adv) true n) : ℝ) := by
  let f (i : ℕ) : ℝ :=
    (Game.succProbability (badH5HideSlotGame setup adv n false i) : ℝ) -
      Game.succProbability (badH5HideSlotGame setup adv n true i)
  have hdiff (i : Fin (dyadicSize (setup.qTok n))) :
      (Game.succProbability (if i.val < setup.qTok n then
          badH5HideSlotGame setup adv n false i.val else PMF.pure false) : ℝ) -
        Game.succProbability (if i.val < setup.qTok n then
          badH5HideSlotGame setup adv n true i.val else PMF.pure false) =
      if i.val < setup.qTok n then f i.val else 0 := by
    split_ifs <;> simp [f, Game.succProbability]
  simp_rw [Experiment.advantage, Game.coe_advantage, eval_typed_hiding_eq_uniform,
    eval_word_hiding_eq_uniform, Game.succProbability_uniform, Fintype.card_fin]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, ← sub_div,
    ← Finset.sum_sub_distrib, hdiff]
  have heq := congrArg abs (mul_uniform_eq_padded_ite (setup.qTok n) (dyadicSize (setup.qTok n))
    (setup.qTok_pos n) (lt_dyadicSize _).le f)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at heq
  simpa only [f] using heq

private theorem eval_typed_binding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) :
    ProbComp.eval ((openingCommitmentZMod setup.Com setup.lam n).toScheme.bindingExperiment
        (badH5BindingReduction (setup.toTyped adv n))) =
      (PMF.uniformOfFintype (Fin (setup.qTok n))).bind fun j =>
        badH5HideSlotGame setup adv n true j.val := by
  dsimp only [Commitment.Scheme.bindingExperiment, badH5BindingReduction,
    OpeningCommitment.toScheme, WordG85Setup.toTyped, openingCommitmentZMod, badH5HideSlotGame]
  simp only [ProbComp.eval_uniform, ↓reduceIte, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun rDummy hrD => ?_
  have hrEq := zmodToBits_bitsToZMod (setup.openSample_len n rDummy hrD)
  rw [eval_runBadH5WordWithChallenge_any_eq setup adv n ck j _, PMF.map]
  simp only [hrEq]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ivStar, dStar, qs⟩ _ => ?_
  -- Match the `find?` binding-collision extractor against `qs.any P`.
  let P (q : H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n)) : Bool :=
    decide (q.iv = ivStar) &&
      decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val))
        (zmodToBits (q.label +
          bitsToZMod (setup.lam n) (setup.baseLabel n ck j.val q.gate.val) + dStar)) =
        setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val).bumpBal) rDummy)
  change _ = PMF.pure (qs.any P)
  cases hq : qs.find? P with
  | none =>
    rw [List.any_eq_false.mpr (List.find?_eq_none.mp hq)]
    simp [Commitment.Scheme.isBindingCollision]
  | some q =>
    have hqp := List.find?_some hq
    rw [List.any_eq_true.mpr ⟨q, List.mem_of_find?_eq_some hq, hqp⟩,
      ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [Commitment.Scheme.isBindingCollision]
    rw [decide_eq_true (CommitMsg.bumpBal_ne _).symm,
      decide_eq_true (of_decide_eq_true (Bool.and_eq_true_iff.mp hqp).2)]
    simp [hrEq]

/-- Characterization of `badH5BindingReductionWord`'s binding game over dyadic slot sampling. -/
theorem eval_word_binding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) :
    setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
        (badH5BindingReductionWord setup adv) n =
      (PMF.uniformOfFintype (Fin (dyadicSize (setup.qTok n)))).bind fun j =>
        if j.val < setup.qTok n then badH5HideSlotGame setup adv n true j.val
        else PMF.pure false := by
  have htyped := eval_typed_binding_eq_uniform setup adv n
  have hEq : setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
        (badH5BindingReductionWord setup adv) n =
      (ProbComp.eval (ProbComp.sampleDyadicIndex (setup.qTok n))).bind fun j =>
        if j < setup.qTok n then
          (PMF.uniformOfFintype (Fin (setup.qTok n))).bind fun i =>
            badH5HideSlotGame setup adv n true i.val
        else PMF.pure false := by
    dsimp only [CommitmentScheme.bindingGame, WordOpeningCommitment.keyDist,
      WordOpeningCommitment.toCommitmentScheme, badH5BindingReductionWord]
    simp only [Decoder.decode_enc, pmf_norm]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
    by_cases hlt : j < setup.qTok n
    · simp only [hlt, ↓reduceIte, pmf_norm]
      rw [← htyped]
      dsimp only [Commitment.Scheme.bindingExperiment, OpeningCommitment.toScheme,
        WordG85Setup.toTyped, openingCommitmentZMod]
      simp only [pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun col _ => ?_
      have hne : decide (encCommitMsg col.msg₀ ≠ encCommitMsg col.msg₁) =
          decide (col.msg₀ ≠ col.msg₁) :=
        decide_eq_decide.mpr (not_congr encCommitMsg.injective.eq_iff)
      simp only [CommitmentScheme.isBindingCollision, Commitment.Scheme.isBindingCollision, hne]
    · simp [hlt, CommitmentScheme.isBindingCollision, PMF.bind_const]
  rw [hEq, ProbComp.eval_sampleDyadicIndex, PMF.bind_map]
  simpa only [Function.comp_def, dite_eq_ite] using
    (uniformOfFintype_bind_dite_eq_bind_uniform (lt_dyadicSize (setup.qTok n)).le
      (fun i : Fin (setup.qTok n) => badH5HideSlotGame setup adv n true i.val)
      (PMF.pure false)).symm

/-- Exact dyadic-scaled binding success-probability equality between
`CRTDecoupling.badH5BindingReduction` and `badH5BindingReductionWord` at security parameter `n`. -/
theorem succProbability_bindingGame_badH5BindingReductionWord_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) :
    ((setup.qTok n : ℕ) : ℝ) *
        (Experiment.succProbability
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.bindingExperiment
            (badH5BindingReduction (setup.toTyped adv n))) : ℝ) =
      ((dyadicSize (setup.qTok n) : ℕ) : ℝ) *
        (Game.succProbability
          (setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
            (badH5BindingReductionWord setup adv) n) : ℝ) := by
  let f (i : ℕ) : ℝ := Game.succProbability (badH5HideSlotGame setup adv n true i)
  have hterm (i : Fin (dyadicSize (setup.qTok n))) :
      (Game.succProbability (if i.val < setup.qTok n then
        badH5HideSlotGame setup adv n true i.val else PMF.pure false) : ℝ) =
      if i.val < setup.qTok n then f i.val else 0 := by
    split_ifs <;> simp [f, Game.succProbability]
  simp_rw [Experiment.succProbability, eval_typed_binding_eq_uniform,
    eval_word_binding_eq_uniform, Game.succProbability_uniform, Fintype.card_fin]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, hterm]
  exact mul_uniform_eq_padded_ite (setup.qTok n) (dyadicSize (setup.qTok n))
    (setup.qTok_pos n) (lt_dyadicSize _).le f

/-! ### 6. Word-level games and concrete/asymptotic `G8 → G8.5` decoupling -/

/-- Word-level coupled `G8` batch game at security parameter `n`. -/
@[expose] noncomputable def g8WordGame (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) : Game :=
  g8Game (setup.toTyped adv n)

/-- Word-level decoupled `G8.5` batch game at security parameter `n`. -/
@[expose] noncomputable def g85WordGame (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) : Game :=
  g85Game (setup.toTyped adv n)

/-- Word-level IV-collision experiment: returns `true` iff two sampled IVs collide across the
`qTok n` token slots under `ck ← setup.Com.keyGen n`. -/
@[expose] noncomputable def ivCollisionWordGame (setup : WordG85Setup) (n : ℕ) : Game :=
  ProbComp.eval do
    let ck ← setup.Com.keyGen n
    let ivs ← (List.range (setup.qTok n)).mapM (setup.ivGen n ck)
    return decide (¬ ivs.Nodup)

/-- `g85IvCollisionProb` on `setup.toTyped adv n` equals the success probability of
`ivCollisionWordGame setup n` (independent of `adv`). -/
theorem g85IvCollisionProb_toTyped_eq (setup : WordG85Setup) (adv : WordCRTAdversary) (n : ℕ) :
    g85IvCollisionProb (setup.toTyped adv n) =
      (Game.succProbability (ivCollisionWordGame setup n) : ℝ) := by
  rw [g85IvCollisionProb, Game.coe_succProbability]
  congr 1
  suffices h : ((ProbComp.eval (g85FullRun (setup.toTyped adv n))).map
      fun (_, _, ivColl) => ivColl) = ivCollisionWordGame setup n by rw [h]
  dsimp only [g85FullRun, ivCollisionWordGame, WordG85Setup.toTyped, openingCommitmentZMod]
  simp only [samplePi_eq_pi, PMF.bind_const, eval_mapM_range_eq_pi_map, ProbComp.eval_pi_map,
    pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ivs hivs => ?_
  have hlen (j : Fin (setup.qTok n)) : (ivs j).length = setup.ivLen n :=
    setup.ivGen_len n ck j.val (ivs j) ((ProbComp.mem_support_pi_iff _ ivs).mp hivs j)
  have hiff : Function.Injective (fun j => BitString.ofList (setup.ivLen n) (ivs j)) ↔
      (List.ofFn ivs).Nodup := by
    rw [List.nodup_ofFn]
    refine ⟨fun h i j hij => h (congrArg _ hij), fun h i j hij => h ?_⟩
    have := congrArg List.ofFn hij
    rwa [BitString.ofFn_ofList (hlen i), BitString.ofFn_ofList (hlen j)] at this
  simp [hiff]

/-- Concrete word-level `G8 → G8.5` CRT witness-reuse decoupling bound (`#7068`) via the
certified lazy-`H5` reductions `badH5HidingReductionWord` and `badH5BindingReductionWord`. -/
theorem crtDecoupleWordGame_advantage_le (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) :
    (Game.advantage (g8WordGame setup adv n) (g85WordGame setup adv n) : ℝ) ≤
      ((dyadicSize (setup.qTok n) : ℕ) : ℝ) *
        ((Game.advantage
            (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
              (badH5HidingReductionWord setup adv) false n)
            (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
              (badH5HidingReductionWord setup adv) true n) : ℝ) +
          (Game.succProbability
            (setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
              (badH5BindingReductionWord setup adv) n) : ℝ)) +
        (Game.succProbability (ivCollisionWordGame setup n) : ℝ) := by
  have hbase := crtDecouple_advantage_le (setup.toTyped adv n)
  have hhide := advantage_hidingGame_badH5HidingReductionWord_eq setup adv n
  have hbind := succProbability_bindingGame_badH5BindingReductionWord_eq setup adv n
  have hiv := g85IvCollisionProb_toTyped_eq setup adv n
  change (Game.advantage (g8WordGame setup adv n) (g85WordGame setup adv n) : ℝ) ≤
    ((setup.qTok n : ℕ) : ℝ) *
      ((Experiment.advantage
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) false)
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) true) : ℝ) +
        (Experiment.succProbability
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.bindingExperiment
            (badH5BindingReduction (setup.toTyped adv n))) : ℝ)) +
      g85IvCollisionProb (setup.toTyped adv n) at hbase
  linarith

/-- Asymptotic non-black-box `G8 → G8.5` CRT witness-reuse decoupling step (original to this
library for the standalone batch model, `#7068`; `G8` follows `[BaumEtAl2026FAEST]` §10.10
Theorem 10.42 and `G8.5` is this library's intermediate hop; not the end-to-end VOLE-ACT
unlinkability theorem): assuming standard computational hiding and computational binding
(`[BonehShoup2023]`, Section 8.12, Definition 8.8, p. 344) for
`setup.Com.toCommitmentScheme` and negligible IV-collision probability for `setup.ivGen`,
every uniform strict oracle-PPT `WordCRTAdversary` has negligible distinguishing advantage
between `g8WordGame` and `g85WordGame`. -/
theorem negligible_crtDecoupleWordGame_of_hiding_binding (setup : WordG85Setup)
    (hhide : setup.Com.toCommitmentScheme.ComputationalHiding setup.Com.keyDist)
    (hbind : setup.Com.toCommitmentScheme.Binding setup.Com.keyDist)
    (hivColl : Negligible fun n => Game.succProbability (ivCollisionWordGame setup n))
    (adv : WordCRTAdversary) (hadv : IsOraclePPT encBool adv) :
    Negligible fun n =>
      Game.advantage (g8WordGame setup adv n) (g85WordGame setup adv n) := by
  have hHide := hhide (badH5HidingReductionWord setup adv)
    (isPPT_badH5HidingReductionWord setup adv hadv)
  have hBind := hbind (badH5BindingReductionWord setup adv)
    (isPPTOn_badH5BindingReductionWord setup adv hadv)
  have _ := setup.qTok_polyTime
  negligible using crtDecoupleWordGame_advantage_le setup adv

end Cslib.Crypto.AnonymousToken.CRTDecoupling
