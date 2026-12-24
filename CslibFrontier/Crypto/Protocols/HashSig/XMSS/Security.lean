/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HashSig.XMSS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete CR-Based Stateful EUF-CMA Reduction Lemmas for XMSS

This module proves concrete collision-resistance-based (`CR`) intermediate reduction lemmas for
stateful `q`-query `XMSS` on top of `XMSS.lean` and `WOTSPlus.lean`. These lemmas are steps after
RFC 8391 Section 4 and fall short of RFC 8391's defining CR-free `SPR`/`SM-TCR` + `M-eTCR` + `PRF`
security (~`8n`-bit classical target):

* **Plain `CR` instead of `SPR`/`M-eTCR` (`~4n`-bit birthday bound):** `xmssCollisionGame` reduces
  to full collision resistance of unseeded `3n`-keyed `H_msg` (ignoring `SEED` altogether when
  `isMsgHash = true`) and `seed`-keyed `ltree`/Merkle `randHash`, incurring a `~4n`-bit generic
  birthday bound (~`2^128` vs ~`2^256` at `n = 32`).
* **Unused `SK_PRF`:** `SK_PRF` is never reduced to a `PRF`; the CR-based bounds hold identically
  even when `spec.prf` outputs `0^n`.
* **WOTS+ second-preimage assumption:** `xmss_eufCma_concrete_of_cr_le` chains
  `wotsPlus_oneTime_eufCma_bound` (`wotsChainSecondPreimageGame` in `WOTSPlus.lean`, a
  seed-dependent iterated-chain second-preimage game rather than commit-before-key `TCR` or
  seed-independent `M-SPR`).
* **Fixed-parameter efficiency certificates:** `XMSSStatefulForger.IsPPT`,
  `isPPTOn_xmssPRFDistinguisher`, `isPPTOn_xmssCollisionFinder`, and `isPPT_xmssWOTSForgerAt` hold
  at frozen `params` using `ComputableInPolyTime.of_finite` without computability hypotheses on
  `spec.f`, `spec.prf`, or `spec.h`, and with `q`-round unrolled `State` composition, pending a
  bounded concrete complexity model.

1. **Stateful `q`-query `EUF-CMA` games:** `xmssEufCmaGame` (independent uniform leaf keys) and
   `xmssEufCmaGameWithSeed` (leaf keys derived from a master `SK_SEED` via `deriveLeafSKsFromSeed`),
   signing sequentially on unused leaves `0, …, q - 1` (`q ≤ 2 ^ h`).
2. **Concrete CR-based reduction lemmas:**
   * `xmss_eufCma_of_cr_le` bounds `xmssEufCmaGame` by `xmssCollisionGame` (plain `CR` of unseeded
     `3n`-keyed `H_msg` and `ltree`/Merkle `randHash` via `xmssCollisionFinder`) plus the sum of
     per-leaf one-time WOTS+ forgery probabilities (`xmssWOTSForgerAt`).
   * `xmss_eufCma_concrete_of_cr_le` chains `wotsPlus_oneTime_eufCma_bound` from `WOTSPlus.lean`.
   * `xmss_withSeed_eufCma_of_cr_le` adds the leaf-seed `PRF` distinguishing advantage
     (`xmssPRFDistinguisher`) between `xmssSeedPRFReal` and `xmssSeedPRFRand`.
3. **Fixed-parameter `of_finite` efficiency certificates (non-uniform in `params`):**
   `isPPTOn_xmssPRFDistinguisher`, `isPPTOn_xmssCollisionFinder`, and `isPPT_xmssWOTSForgerAt`.

## References

* A. Huelsing, D. Butin, S. Gazdag, J. Rijneveld, and A. Mohaisen, *XMSS: eXtended Merkle
  Signature Scheme*, IETF RFC 8391 (May 2018), Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Typed fixed-size XMSS signature `(idx, r, wotsSig, authPath)` used in security experiments. -/
@[ext]
structure XMSSFixedSig (params : XMSSParams) where
  /-- Leaf index `idx : Fin (2 ^ h)`. -/
  idx : Fin (2 ^ params.h)
  /-- `n`-byte message randomizer `r`. -/
  r : FixedBytes params.wots.n
  /-- WOTS+ signature (`len` blocks of `n` bytes). -/
  wotsSig : Fin params.wots.len → FixedBytes params.wots.n
  /-- Authentication path (`h` blocks of `n` bytes). -/
  authPath : Fin params.h → FixedBytes params.wots.n
  deriving DecidableEq

/-- Framed encoding of `XMSSFixedSig`. -/
enc_structure encXMSSFixedSig (params : XMSSParams) : XMSSFixedSig params where
  idx : (encFinEnum (Fin (2 ^ params.h))),
  r : (encFixedBytes params.wots.n),
  wotsSig : (encFixedBytesVec params.wots.len params.wots.n),
  authPath : (encFixedBytesVec params.h params.wots.n)

private theorem finite_xmssFixedSig (params : XMSSParams) : Finite (XMSSFixedSig params) :=
  Finite.of_injective (fun s : XMSSFixedSig params => (s.idx, s.r, s.wotsSig, s.authPath))
    fun a b h => by cases a; cases b; simp_all

/-- Convert an `XMSSFixedSig` to a byte-list `XMSSSignature`. -/
@[expose] def XMSSFixedSig.toByteSig {params : XMSSParams} (s : XMSSFixedSig params) :
    XMSSSignature params :=
  ⟨s.idx.val, s.r.toList, ⟨toByteListVec s.wotsSig, toByteListVec s.authPath⟩⟩

/-- Canonical encoding of all `2 ^ h` leaf WOTS+ secret keys of an XMSS tree. -/
abbrev encXMSSLeafSKs (params : XMSSParams) :
    (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ↪ List Bool :=
  encFixedBytesTable (2 ^ params.h) params.wots.len params.wots.n

/-- Fixed-size XMSS Merkle root from `FixedBytes` WOTS+ public keys. -/
@[expose] def xmssTreeRootFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    FixedBytes params.wots.n :=
  let leaves :=
    xmssHonestLeaves spec params seed.toList layer tree (fun u => toByteListVec (wotsPKs u))
  have hs : seed.toList.length = spec.n := by rw [FixedBytes.length_toList, hspec]
  have hlv : ∀ u, (leaves u).length = spec.n := fun u =>
    ltree_length spec params.wots
      (fun i => by simp only [toByteListVec, FixedBytes.length_toList, hspec]) hs _
  FixedBytes.ofListExact (xmssTreeRoot spec params seed.toList layer tree leaves)
    ((xmssNode_length spec params hs layer tree hlv ..).trans hspec)

/-- Fixed-size XMSS authentication path from `FixedBytes` WOTS+ public keys. -/
@[expose] def xmssAuthPathFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) : Fin params.h → FixedBytes params.wots.n := fun l =>
  let leaves :=
    xmssHonestLeaves spec params seed.toList layer tree (fun u => toByteListVec (wotsPKs u))
  have hs : seed.toList.length = spec.n := by rw [FixedBytes.length_toList, hspec]
  have hlv : ∀ u, (leaves u).length = spec.n := fun u =>
    ltree_length spec params.wots
      (fun i => by simp only [toByteListVec, FixedBytes.length_toList, hspec]) hs _
  FixedBytes.ofListExact (xmssAuthPath spec params seed.toList layer tree leaves idx l)
    ((xmssNode_length spec params hs layer tree hlv ..).trans hspec)

/-- Fixed-size per-leaf WOTS+ public keys `pk_0, …, pk_{2^h - 1}` for an XMSS tree. -/
@[expose] def xmssHonestWotsPKsFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n := fun u =>
  wotsGenPKFixed spec.toWOTSHashSpec params.wots hspec (leafSKs u) seed
    (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)

/-- Fixed-size per-leaf message randomizer `r = PRF(SK_PRF, toByte(idx, 32))`. -/
@[expose] def xmssLeafRandomizer (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (skPRF : FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) : FixedBytes params.wots.n :=
  FixedBytes.ofListExact (spec.prf skPRF.toList (natToFixedBytesBE 32 idx.val).toList)
    ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
      (FixedBytes.length_toList _)).trans hspec)

/-- Fixed-size randomized message digest `H_msg(r || root || toByte(idx, n), M)`. -/
@[expose] def xmssMessageDigestFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (r root : FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) (msg : List Byte) : FixedBytes params.wots.n :=
  FixedBytes.ofListExact (xmssMessageDigest spec params r.toList root.toList idx.val msg)
    ((xmssMessageDigest_length spec params hspec (FixedBytes.length_toList r)
      (FixedBytes.length_toList root) idx.val msg).trans hspec)

/-- Flip the first byte of a fixed-size byte block (`0 ↦ 1`, nonzero `↦ 0`) to guarantee a
distinct digest when `0 < n`. -/
@[expose] def flipFirstByte {n : ℕ} (x : FixedBytes n) : FixedBytes n :=
  fun i => if i.val = 0 then (if x i = 0 then 1 else 0) else x i

/-- `flipFirstByte` always produces a distinct `n`-byte block whenever `0 < n`. -/
theorem flipFirstByte_ne {n : ℕ} (hn : 0 < n) (x : FixedBytes n) :
    x ≠ flipFirstByte x := by
  intro h
  have h0 : x ⟨0, hn⟩ = flipFirstByte x ⟨0, hn⟩ := congrFun h ⟨0, hn⟩
  simp only [flipFirstByte, ↓reduceIte] at h0
  split_ifs at h0 with hz
  · exact absurd (hz.symm.trans h0) (by decide)
  · exact hz h0

/-- Adaptive `q`-query stateful XMSS forger: receives `(root, SEED)`, iteratively submits chosen
messages to the stateful XMSS signing oracle (signing leaves `0, …, q - 1` strictly in order), and
outputs a forgery `(m*, sig*)`. -/
structure XMSSStatefulForger (params : XMSSParams) (State : Type) where
  /-- Initialize internal state from `(root, SEED)`. -/
  init : FixedBytes params.wots.n → FixedBytes params.wots.n → ProbComp State
  /-- Produce the next chosen message `m_r` to sign. -/
  queryMsg : State → ProbComp (List Byte × State)
  /-- Absorb the returned XMSS signature `sig_r`. -/
  receiveSig : State → XMSSFixedSig params → ProbComp State
  /-- Output forgery `(m*, sig*)`. -/
  finish : State → ProbComp (List Byte × XMSSFixedSig params)

/-- Fixed-parameter per-stage `IsPPTOn` admissibility for an `XMSSStatefulForger` at frozen
`params`. Non-uniform in `params` and carries no cross-round state-size invariant across the
`q`-round unrolling in `runXMSSRounds` (pending a bounded concrete complexity model). -/
structure XMSSStatefulForger.IsPPT {params : XMSSParams} {State : Type}
    (encState : State ↪ List Bool) (A : XMSSStatefulForger params State) : Prop where
  /-- `init` is strict PPT on `(root, SEED)`. -/
  init : IsPPTOn (encProd (encFixedBytes params.wots.n) (encFixedBytes params.wots.n)) encState
    (fun p => A.init p.1 p.2)
  /-- `queryMsg` is strict PPT. -/
  queryMsg : IsPPTOn encState (encProd encByteString encState) A.queryMsg
  /-- `receiveSig` is strict PPT. -/
  receiveSig : IsPPTOn (encProd encState (encXMSSFixedSig params)) encState
    (fun p => A.receiveSig p.1 p.2)
  /-- `finish` is strict PPT. -/
  finish : IsPPTOn encState (encProd encByteString (encXMSSFixedSig params)) A.finish

/-- Canonical encoding of a per-leaf query table `(used, msgs)` for `2 ^ h` XMSS leaves. -/
abbrev encXMSSQueryLog (params : XMSSParams) :
    ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) ↪ List Bool :=
  encProd (encFinFn (2 ^ params.h) encBool) (encFinFn (2 ^ params.h) encByteString)

/-- Empty XMSS query table (no leaves queried yet). -/
@[expose] def emptyXMSSLog (params : XMSSParams) :
    (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte) :=
  (fun _ => false, fun _ => [])

/-- One stateful XMSS signing round at leaf `idxFin`: queries `A.queryMsg`, signs the randomized
digest with `leafSKs idxFin`, feeds the XMSS signature to `A.receiveSig`, and returns
`(nextState, msg)`. -/
@[expose] noncomputable def xmssRoundBody (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    {State : Type} (A : XMSSStatefulForger params State) (idxFin : Fin (2 ^ params.h))
    (st : State) : ProbComp (State × List Byte) := do
  let (msg, st₁) ← A.queryMsg st
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let r := xmssLeafRandomizer spec params hspec skPRF idxFin
  let digest := xmssMessageDigestFixed spec params hspec r root idxFin msg
  let otsADRS := ADRS.ots layer tree ⟨idxFin.val, lt_trans idxFin.isLt params.h_lt⟩ 0 0 0
  let wotsSig := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (leafSKs idxFin) digest
    seed otsADRS
  let authPath := xmssAuthPathFixed spec params hspec layer tree seed wotsPKs idxFin
  let st₂ ← A.receiveSig st₁ ⟨idxFin, r, wotsSig, authPath⟩
  return (st₂, msg)

/-- Run `steps` sequential stateful XMSS signing rounds starting at leaf `start`, recording queried
messages in the per-leaf table `(used, msgs)`. -/
@[expose] noncomputable def runXMSSRounds (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    {State : Type} (A : XMSSStatefulForger params State) (start steps : ℕ)
    (hbound : start + steps ≤ 2 ^ params.h) (st : State)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) :
    ProbComp (State × ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))) :=
  runSeqRounds (xmssRoundBody spec params hspec layer tree seed skPRF leafSKs wotsPKs A)
    (fun idxFin msg log => (Function.update log.1 idxFin true, Function.update log.2 idxFin msg))
    start steps hbound st log

/-- Freshness predicate: `mStar` was never queried on any signed leaf. -/
@[expose] def xmssFresh (params : XMSSParams)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))
    (mStar : List Byte) : Bool :=
  decide (∀ u : Fin (2 ^ params.h), log.1 u = true → log.2 u ≠ mStar)

/-- Execute the stateful `q`-query XMSS `EUF-CMA` body for a given `(leafSKs, seed, skPRF)` tuple,
returning the win bit `Bool`. -/
@[expose] noncomputable def xmssEufCmaBody (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (seed skPRF : FixedBytes params.wots.n) : ProbComp Bool := do
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let st₀ ← A.init root seed
  let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A 0 q
    (by omega) st₀ (emptyXMSSLog params)
  let (mStar, sigStar) ← A.finish st
  return xmssFresh params log mStar &&
    xmssVerify spec params hspec layer tree ⟨root.toList, seed.toList⟩ mStar sigStar.toByteSig

/-- Stateful `q`-query `EUF-CMA` game for XMSS with independent uniform `leafSKs` (`q ≤ 2 ^ h`). -/
@[expose] noncomputable def xmssEufCmaGame (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) : Game :=
  ProbComp.eval do
    let leafSKs ← sampleXMSSLeafSKs params
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    xmssEufCmaBody spec params hspec layer tree q hq A leafSKs seed skPRF

/-- Stateful `q`-query `EUF-CMA` game for XMSS with `SK_SEED`-derived leaf secret keys
(`deriveLeafSKsFromSeed`, RFC 8391 Section 4.1.7). -/
@[expose] noncomputable def xmssEufCmaGameWithSeed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) : Game :=
  ProbComp.eval do
    let skSeed ← sampleFixedBytes params.wots.n
    let leafSKs := deriveLeafSKsFromSeed spec params hspec layer tree skSeed
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    xmssEufCmaBody spec params hspec layer tree q hq A leafSKs seed skPRF

/-- Real side of the XMSS leaf-key `PRF` indistinguishability game: gives `D` leaf keys derived
from a uniform master `skSeed` via `deriveLeafSKsFromSeed`. -/
@[expose] noncomputable def xmssSeedPRFReal (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (D : (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool) :
    Game :=
  ProbComp.eval do
    let skSeed ← sampleFixedBytes params.wots.n
    D (deriveLeafSKsFromSeed spec params hspec layer tree skSeed)

/-- Ideal (random) side of the XMSS leaf-key `PRF` indistinguishability game: gives `D`
independent uniform leaf keys `sampleXMSSLeafSKs`. -/
@[expose] noncomputable def xmssSeedPRFRand (params : XMSSParams)
    (D : (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool) :
    Game :=
  ProbComp.eval do
    let leafSKs ← sampleXMSSLeafSKs params
    D leafSKs

/-- Explicit `PRF` distinguisher `D_prf(A)`: runs `xmssEufCmaBody` on the supplied `leafSKs` and
returns whether `A` produces a valid forgery. -/
@[expose] noncomputable def xmssPRFDistinguisher (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool :=
  fun leafSKs => do
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    xmssEufCmaBody spec params hspec layer tree q hq A leafSKs seed skPRF

/-- XMSS plain collision-resistance (`CR`) game: given only the sampled public `seed`, find any
distinct colliding input pair for unseeded `3n`-keyed `H_msg` or `seed`-keyed `randHash`
(`XMSSCollision.wins`). Note that for `isMsgHash = true`, `XMSSCollision.wins` ignores `seed`
altogether, strictly strengthening RFC 8391's randomized `M-eTCR` (`~4n`-bit birthday bound). -/
@[expose] noncomputable def xmssCollisionGame (spec : XMSSHashSpec) (params : XMSSParams)
    (B : FixedBytes params.wots.n → ProbComp XMSSCollision) : Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.wots.n
    let col ← B seed
    return col.wins spec seed.toList

/-- Deterministic XMSS collision extractor from `(seed, skPRF, leafSKs, log, m*, sig*)`: checks
first for an `H_msg` collision against the message queried at leaf `sig*.idx`, and otherwise
extracts an `ltree` or Merkle `randHash` collision via `extractXMSSNodeCollision`. -/
@[expose] def xmssExtractCollision (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))
    (mStar : List Byte) (sigStar : XMSSFixedSig params) : XMSSCollision :=
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
  let rU := xmssLeafRandomizer spec params hspec skPRF sigStar.idx
  let mU := log.2 sigStar.idx
  let digestU := xmssMessageDigestFixed spec params hspec rU root sigStar.idx mU
  if log.1 sigStar.idx && decide (digestStar = digestU) then
    let idxBytes := (natToFixedBytesBE params.wots.n sigStar.idx.val).toList
    ⟨true, ADRS.hashTree layer tree 0 0 0,
      sigStar.r.toList ++ root.toList ++ idxBytes, mStar,
      rU.toList ++ root.toList ++ idxBytes, mU⟩
  else
    let otsADRS := ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩
      0 0 0
    let candPK := wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
      digestStar.toList (FixedBytes.length_toList digestStar) seed.toList otsADRS
    extractXMSSNodeCollision spec params seed.toList layer tree
      (fun u => toByteListVec (wotsPKs u)) sigStar.idx candPK (toByteListVec sigStar.authPath)

/-- Explicit XMSS plain collision-resistance (`CR`) reduction `B_cr(A)`: given public `seed`,
samples independent `leafSKs` and `skPRF` internally, runs `A` in the stateful game, and applies
`xmssExtractCollision`. -/
@[expose] noncomputable def xmssCollisionFinder (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    FixedBytes params.wots.n → ProbComp XMSSCollision := fun seed => do
  let leafSKs ← sampleXMSSLeafSKs params
  let skPRF ← sampleFixedBytes params.wots.n
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let st₀ ← A.init root seed
  let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A 0 q
    (by omega) st₀ (emptyXMSSLog params)
  let (mStar, sigStar) ← A.finish st
  return xmssExtractCollision spec params hspec layer tree seed skPRF leafSKs log mStar sigStar

/-- Internal state carried between Stage 1 and Stage 2 of `xmssWOTSForgerAt`. -/
structure XMSSToWOTSForgerState (params : XMSSParams) (State : Type) where
  /-- Sampled sibling-leaf WOTS+ secret keys. -/
  otherSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n
  /-- Sampled `SK_PRF` key. -/
  skPRF : FixedBytes params.wots.n
  /-- Saved stateful adversary state after leaf `u`'s query (when `u < q`). -/
  advState : State
  /-- Pre-computed forged digest `M'*` (when `u ≥ q`). -/
  precomputedDigest : FixedBytes params.wots.n
  /-- Pre-computed WOTS+ signature `sig*.wotsSig` (when `u ≥ q`). -/
  precomputedSig : Fin params.wots.len → FixedBytes params.wots.n

section
variable {State : Type}

/-- Framed encoding of `XMSSToWOTSForgerState`. -/
enc_structure encXMSSToWOTSForgerState (params : XMSSParams)
    (encState : State ↪ List Bool) : XMSSToWOTSForgerState params State where
  otherSKs : (encXMSSLeafSKs params),
  skPRF : (encFixedBytes params.wots.n),
  advState : encState,
  precomputedDigest : (encFixedBytes params.wots.n),
  precomputedSig : (encFixedBytesVec params.wots.len params.wots.n)

end

/-- Shared Stage-1 prefix of `xmssWOTSForgerAt`: samples sibling leaf keys and `skPRF`, plants
`pkU` at leaf `u`, initializes `A` on the resulting root, and runs `steps` signing rounds. -/
@[expose] noncomputable def xmssWOTSForgerPrefix (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (u : Fin (2 ^ params.h)) (steps : ℕ) (hsteps : steps ≤ 2 ^ params.h)
    {State : Type} (A : XMSSStatefulForger params State)
    (p : (Fin params.wots.len → FixedBytes params.wots.n) × FixedBytes params.wots.n) :
    ProbComp ((Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
      FixedBytes params.wots.n × FixedBytes params.wots.n × State) := do
  let otherSKs ← sampleXMSSLeafSKs params
  let skPRF ← sampleFixedBytes params.wots.n
  let wotsPKs :=
    Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree p.2 otherSKs) u p.1
  let root := xmssTreeRootFixed spec params hspec layer tree p.2 wotsPKs
  let st₀ ← A.init root p.2
  let (st, _) ← runXMSSRounds spec params hspec layer tree p.2 skPRF otherSKs wotsPKs
    A 0 steps (by omega) st₀ (emptyXMSSLog params)
  return (otherSKs, skPRF, root, st)

/-- Explicit per-leaf WOTS+ one-time forger `B_wots(u, A)` reducing an XMSS forgery at leaf `u` to
`wotsOneTimeEufCmaGame` at `ADRS.ots layer tree u 0 0 0`. -/
@[expose] noncomputable def xmssWOTSForgerAt (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h)) {State : Type}
    (A : XMSSStatefulForger params State) :
    WOTSOneTimeForger params.wots (XMSSToWOTSForgerState params State) where
  chooseMsg pkU seed :=
    if hu : u.val < q then do
      let (otherSKs, skPRF, root, stU) ←
        xmssWOTSForgerPrefix spec params hspec layer tree u u.val (by omega) A (pkU, seed)
      let (mU, stAfterQ) ← A.queryMsg stU
      let rU := xmssLeafRandomizer spec params hspec skPRF u
      let digestU := xmssMessageDigestFixed spec params hspec rU root u mU
      return (digestU, ⟨otherSKs, skPRF, stAfterQ, zeroFixedBytes _, fun _ => zeroFixedBytes _⟩)
    else do
      let (otherSKs, skPRF, root, stEnd) ←
        xmssWOTSForgerPrefix spec params hspec layer tree u q hq A (pkU, seed)
      let (mStar, sigStar) ← A.finish stEnd
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      return (flipFirstByte digestStar, ⟨otherSKs, skPRF, stEnd, digestStar, sigStar.wotsSig⟩)
  forge pkU seed st σU :=
    if hu : u.val < q then do
      let wotsPKs :=
        Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree seed st.otherSKs) u pkU
      let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
      let rU := xmssLeafRandomizer spec params hspec st.skPRF u
      let authU := xmssAuthPathFixed spec params hspec layer tree seed wotsPKs u
      let stNext ← A.receiveSig st.advState ⟨u, rU, σU, authU⟩
      let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed st.skPRF st.otherSKs wotsPKs
        A (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params)
      let (mStar, sigStar) ← A.finish stEnd
      let digestStar := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
      return (digestStar, sigStar.wotsSig)
    else
      pure (st.precomputedDigest, st.precomputedSig)

private theorem xmssHonestWotsPKsFixed_update (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (otherSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (u : Fin (2 ^ params.h)) (skU : Fin params.wots.len → FixedBytes params.wots.n) :
    Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree seed otherSKs) u
        (wotsGenPKFixed spec.toWOTSHashSpec params.wots hspec skU seed
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)) =
      xmssHonestWotsPKsFixed spec params hspec layer tree seed
        (Function.update otherSKs u skU) := funext fun v => by
  by_cases hv : v = u
  · subst hv; simp only [Function.update_self, xmssHonestWotsPKsFixed]
  · simp only [Function.update_of_ne hv, xmssHonestWotsPKsFixed]

/-- Unpack `xmssVerify` on a fixed-size `XMSSFixedSig` directly in terms of `xmssRootFromSig`
evaluated on the fixed-size digest `xmssMessageDigestFixed`. -/
theorem xmssVerify_toByteSig (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (root seed : FixedBytes params.wots.n) (msg : List Byte) (sig : XMSSFixedSig params) :
    xmssVerify spec params hspec layer tree ⟨root.toList, seed.toList⟩ msg sig.toByteSig =
      decide (xmssRootFromSig spec params layer tree sig.idx
        (xmssMessageDigestFixed spec params hspec sig.r root sig.idx msg).toList
        (FixedBytes.length_toList _)
        ⟨toByteListVec sig.wotsSig, toByteListVec sig.authPath⟩ seed.toList = root.toList) := by
  simp only [xmssVerify, XMSSFixedSig.toByteSig, sig.idx.isLt, FixedBytes.length_toList,
    true_and, ↓reduceDIte]
  refine decide_eq_decide.mpr ?_
  have hrc := xmssRootFromSig_congr_digest spec layer tree sig.idx
    (FixedBytes.length_toList (xmssMessageDigestFixed spec params hspec sig.r root sig.idx msg))
    ((xmssMessageDigest_length spec params hspec (FixedBytes.length_toList sig.r)
      (FixedBytes.length_toList root) sig.idx.val msg).trans hspec)
    (FixedBytes.toList_ofListExact (xmssMessageDigest spec params sig.r.toList root.toList
      sig.idx.val msg) _)
    ⟨toByteListVec sig.wotsSig, toByteListVec sig.authPath⟩ seed.toList
  rw [show (⟨sig.idx.val, sig.idx.isLt⟩ : Fin (2 ^ params.h)) = sig.idx from rfl, ← hrc]
  exact ⟨fun h => h.2.2,
    fun h => ⟨fun _ => FixedBytes.length_toList _, fun _ => FixedBytes.length_toList _, h⟩⟩

private theorem eval_wotsGame_xmssWOTSForgerAt (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h)) {State : Type}
    (A : XMSSStatefulForger params State) :
    wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
        (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
        (xmssWOTSForgerAt spec params hspec layer tree q hq u A) =
      ProbComp.eval (do
        let leafSKs ← sampleXMSSLeafSKs params
        let seed ← sampleFixedBytes params.wots.n
        let skPRF ← sampleFixedBytes params.wots.n
        let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
        let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
        let st₀ ← A.init root seed
        let otsADRS := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0
        if hu : u.val < q then do
          let (stU, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
            0 u.val (by omega) st₀ (emptyXMSSLog params)
          let (stNext, mU) ←
            xmssRoundBody spec params hspec layer tree seed skPRF leafSKs wotsPKs A u stU
          let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
            (u.val + 1) (q - 1 - u.val) (by omega) stNext (emptyXMSSLog params)
          let (mStar, sigStar) ← A.finish stEnd
          let digestU := xmssMessageDigestFixed spec params hspec
            (xmssLeafRandomizer spec params hspec skPRF u) root u mU
          let digestStar :=
            xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
          return decide (digestStar ≠ digestU) &&
            wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u)) digestStar.toList
              (toByteListVec sigStar.wotsSig) seed.toList otsADRS
        else do
          let (stEnd, _) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
            0 q (by omega) st₀ (emptyXMSSLog params)
          let (mStar, sigStar) ← A.finish stEnd
          let digestStar :=
            xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
          return wotsVerify spec.toWOTSHashSpec params.wots (toByteListVec (wotsPKs u))
            digestStar.toList (toByteListVec sigStar.wotsSig) seed.toList otsADRS) := by
  simp only [wotsOneTimeEufCmaGame, xmssWOTSForgerAt, xmssWOTSForgerPrefix, ProbComp.eval_bind,
    ProbComp.eval_pure]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun seed _ => ?_
  conv_rhs => rw [sampleXMSSLeafSKs,
    ← eval_sampleFixedBytesTable_update params.wots.len params.wots.n u]
  simp only [sampleXMSSLeafSKs, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun skU _ => ?_
  by_cases hu : u.val < q
  all_goals
    simp only [hu, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
    simp only [xmssHonestWotsPKsFixed_update, runXMSSRounds]
    refine PMF.bind_congr_on_support _ _ _ fun skPRF _ =>
      PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
    let wPK := xmssHonestWotsPKsFixed spec params hspec layer tree seed
      (Function.update otherSKs u skU)
    have hbody : ∀ i, i ≠ u →
        xmssRoundBody spec params hspec layer tree seed skPRF (Function.update otherSKs u skU) wPK
          A i = xmssRoundBody spec params hspec layer tree seed skPRF otherSKs wPK A i :=
      fun _ hne => funext fun _ => by simp only [xmssRoundBody, Function.update_of_ne hne]
    rw [runSeqRounds_congr_ne _ (by omega) (Or.inr (by omega)) hbody]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => ?_
  · simp only [xmssRoundBody, Function.update_self, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    rw [runSeqRounds_congr_ne _ (by omega) (Or.inl (by omega)) hbody]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by
        simp only [xmssHonestWotsPKsFixed, Function.update_self]
  · exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by
      simp only [flipFirstByte_ne params.wots.n_pos, ne_eq, not_false_eq_true, decide_true,
        Bool.true_and, xmssHonestWotsPKsFixed, Function.update_self]

private abbrev xmssLeafHit (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed skPRF : FixedBytes params.wots.n)
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (u : Fin (2 ^ params.h))
    (log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte))
    (mStar : List Byte) (sigStar : XMSSFixedSig params) : Prop :=
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let dS := xmssMessageDigestFixed spec params hspec sigStar.r root sigStar.idx mStar
  sigStar.idx = u ∧
    (log.1 sigStar.idx = true →
      dS ≠ xmssMessageDigestFixed spec params hspec
        (xmssLeafRandomizer spec params hspec skPRF sigStar.idx) root sigStar.idx
        (log.2 sigStar.idx)) ∧
    wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec sigStar.wotsSig)
      dS.toList (FixedBytes.length_toList dS) seed.toList
      (ADRS.ots layer tree ⟨sigStar.idx.val, lt_trans sigStar.idx.isLt params.h_lt⟩ 0 0 0) =
      toByteListVec (wotsPKs sigStar.idx)

private noncomputable def xmssLeafEvent (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State)
    (u : Fin (2 ^ params.h)) : ProbComp Bool := do
  let leafSKs ← sampleXMSSLeafSKs params
  let seed ← sampleFixedBytes params.wots.n
  let skPRF ← sampleFixedBytes params.wots.n
  let wotsPKs := xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs
  let root := xmssTreeRootFixed spec params hspec layer tree seed wotsPKs
  let st₀ ← A.init root seed
  let (st, log) ← runXMSSRounds spec params hspec layer tree seed skPRF leafSKs wotsPKs A
    0 q (by omega) st₀ (emptyXMSSLog params)
  let (mStar, sigStar) ← A.finish st
  return decide (xmssLeafHit spec params hspec layer tree seed skPRF wotsPKs u log mStar sigStar)

private theorem xmss_leaf_prob_le_wots (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State)
    (u : Fin (2 ^ params.h)) :
    ProbComp.eval (xmssLeafEvent spec params hspec layer tree q hq A u) true ≤
      wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
        (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
        (xmssWOTSForgerAt spec params hspec layer tree q hq u A) true := by
  rw [eval_wotsGame_xmssWOTSForgerAt]
  simp only [xmssLeafEvent, runXMSSRounds, ProbComp.eval_bind, ProbComp.eval_pure,
    apply_dite ProbComp.eval]
  refine PMF.bind_apply_mono_on_support _ _ fun leafSKs _ =>
    PMF.bind_apply_mono_on_support _ _ fun seed _ =>
      PMF.bind_apply_mono_on_support _ _ fun skPRF _ =>
        PMF.bind_apply_mono_on_support _ _ fun st₀ _ => ?_
  refine eval_runSeqRounds_le_leaf (hq := hq)
    (fun (mU : List Byte) (l : _ × _) => l.1 u = true ∧ l.2 u = mU) ?_ ?_ ?_ ?_
  · intro _ _; exact ⟨Function.update_self .., Function.update_self ..⟩
  · intro _ i h1 _ _ _ h
    simpa only [Function.update_of_ne (Fin.ne_of_lt (Nat.lt_of_succ_le h1))] using h
  · intro _ mU _ _ ⟨mStar, sigStar⟩ hpres h
    obtain ⟨hidx, hne, hpk⟩ : xmssLeafHit _ _ _ _ _ _ _ _ _ _ mStar sigStar := of_decide_eq_true h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa only [hidx, hpres.2] using hne (hidx ▸ hpres.1),
      wotsVerify_of_pkFromSig_eq (by simpa only [hidx] using hpk)
        (fun _ => by simp only [toByteListVec, FixedBytes.length_toList])⟩
  · intro _ _ ⟨mStar, sigStar⟩ h
    obtain ⟨hidx, _, hpk⟩ : xmssLeafHit _ _ _ _ _ _ _ _ _ _ mStar sigStar := of_decide_eq_true h
    exact wotsVerify_of_pkFromSig_eq (by simpa only [hidx] using hpk)
      (fun _ => by simp only [toByteListVec, FixedBytes.length_toList])

private theorem xmssExtractCollision_wins_of_not_leafHit {spec : XMSSHashSpec}
    {params : XMSSParams} {hspec : spec.n = params.wots.n} {layer : Fin (2 ^ 32)}
    {tree : Fin (2 ^ 64)} {seed skPRF : FixedBytes params.wots.n}
    {leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n}
    {log : (Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)}
    {mStar : List Byte} {sigStar : XMSSFixedSig params}
    (hfresh : xmssFresh params log mStar = true)
    (hver : xmssVerify spec params hspec layer tree
      ⟨(xmssTreeRootFixed spec params hspec layer tree seed
        (xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs)).toList,
       seed.toList⟩ mStar sigStar.toByteSig = true)
    (hnotHit : ¬ xmssLeafHit spec params hspec layer tree seed skPRF
      (xmssHonestWotsPKsFixed spec params hspec layer tree seed leafSKs)
      sigStar.idx log mStar sigStar) :
    (xmssExtractCollision spec params hspec layer tree seed skPRF leafSKs log mStar sigStar).wins
      spec seed.toList = true := by
  simp only [xmssExtractCollision]
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hneM := (of_decide_eq_true (by simpa only [xmssFresh] using hfresh) :
      ∀ u, log.1 u = true → log.2 u ≠ mStar) sigStar.idx hcond.1
    simp only [XMSSCollision.wins, ↓reduceIte, decide_eq_true_eq]
    refine ⟨fun h => hneM (Prod.mk.inj h).2.symm, ?_, ?_, by
      simpa only [xmssMessageDigest] using (FixedBytes.toList_ofListExact _ _).symm.trans
        ((congrArg FixedBytes.toList hcond.2).trans (FixedBytes.toList_ofListExact _ _))⟩ <;>
      · simp only [List.length_append, FixedBytes.length_toList]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hlen : ∀ b : FixedBytes params.wots.n, b.toList.length = spec.n :=
      fun b => (FixedBytes.length_toList b).trans hspec.symm
    rw [xmssVerify_toByteSig, decide_eq_true_eq] at hver
    exact extractXMSSNodeCollision_spec (hlen seed) (fun _ _ => hlen _)
      (fun _ => chain_length spec.toWOTSHashSpec (hlen _) (hlen _) _ _ _ _)
      (fun _ => hlen _) (fun h => hnotHit ⟨rfl, fun h1 heq => hcond ⟨h1, heq⟩, h⟩)
      (hver.trans (FixedBytes.toList_ofListExact _ _))

/-- Concrete CR-based stateful XMSS `EUF-CMA` reduction lemma (a step after RFC 8391 Section 4.1
falling short of RFC 8391's CR-free `SPR`/`M-eTCR` + `PRF` security): relies on plain full
collision resistance (`xmssCollisionGame`, including unseeded `H_msg` `CR` with a `4n`-bit
birthday bound) and does not reduce `SK_PRF` to a `PRF`. For fixed `params` and independent leaf
keys, bounds the forgery probability of any `q`-query adaptive stateful XMSS adversary
(`q ≤ 2 ^ h`) by the `CR` probability of `xmssCollisionFinder` plus the sum of the per-leaf
one-time WOTS+ forgery probabilities of `xmssWOTSForgerAt`. -/
theorem xmss_eufCma_of_cr_le (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) ≤
      Game.succProbability
        (xmssCollisionGame spec params (xmssCollisionFinder spec params hspec layer tree q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        Game.succProbability (wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
          (xmssWOTSForgerAt spec params hspec layer tree q hq u A)) := by
  refine succProbability_le_add_sum (le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
    xmss_leaf_prob_le_wots spec hspec layer tree q hq A u)))
  simp only [xmssEufCmaGame, xmssEufCmaBody, xmssCollisionGame, xmssCollisionFinder,
    xmssLeafEvent, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_apply_le_add_sum _ _ _ _ _ fun leafSKs =>
    PMF.bind_apply_le_add_sum _ _ _ _ _ fun seed =>
      PMF.bind_apply_le_add_sum _ _ _ _ _ fun skPRF =>
        PMF.bind_apply_le_add_sum _ _ _ _ _ fun st₀ =>
          PMF.bind_apply_le_add_sum _ _ _ _ _ fun ⟨st, log⟩ =>
            PMF.bind_apply_le_add_sum _ _ _ _ _ fun ⟨mStar, sigStar⟩ =>
              PMF.pure_le_pure_add_sum_decide fun hwin => ?_
  simp only [Bool.and_eq_true] at hwin
  exact Classical.byCases
    (fun hhit => Or.inr ⟨sigStar.idx, hhit⟩)
    (fun hhit => Or.inl (xmssExtractCollision_wins_of_not_leafHit hwin.1 hwin.2 hhit))

/-- Concrete CR-based end-to-end XMSS `EUF-CMA` reduction lemma for independent leaf keys (falls
short of RFC 8391's CR-free `SPR`/`M-eTCR` + `PRF` security due to unseeded `H_msg` `CR`, unused
`SK_PRF`, `4n`-bit birthday bound, and `wotsChainSecondPreimageGame`): chains
`xmss_eufCma_of_cr_le` with `wotsPlus_oneTime_eufCma_bound` from `WOTSPlus.lean`. -/
theorem xmss_eufCma_concrete_of_cr_le (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) ≤
      Game.succProbability
        (xmssCollisionGame spec params
          (xmssCollisionFinder spec params hspec layer tree q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        (((params.wots.len * (params.wots.w - 1) : ℕ) : ℝ≥0) *
            Game.succProbability (wotsChainInversionGame spec.toWOTSHashSpec params.wots hspec
              (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
              (wotsChainInverter spec.toWOTSHashSpec params.wots hspec
                (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
                (xmssWOTSForgerAt spec params hspec layer tree q hq u A))) +
          Game.succProbability (wotsChainSecondPreimageGame spec.toWOTSHashSpec params.wots hspec
            (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
            (wotsChainSecondPreimageFinder spec.toWOTSHashSpec params.wots hspec
              (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
              (xmssWOTSForgerAt spec params hspec layer tree q hq u A)))) :=
  (xmss_eufCma_of_cr_le spec hspec layer tree q hq A).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
      wotsPlus_oneTime_eufCma_bound spec.toWOTSHashSpec hspec
        (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
        (xmssWOTSForgerAt spec params hspec layer tree q hq u A)))

/-- Concrete CR-based stateful XMSS `EUF-CMA` reduction lemma with `SK_SEED` derivation (a step
after RFC 8391 Section 4.1 falling short of RFC 8391's CR-free `SPR`/`M-eTCR` + `PRF` security due
to unseeded `H_msg` `CR`, unused `SK_PRF`, and `4n`-bit birthday bound): for fixed `params`, bounds
`xmssEufCmaGameWithSeed` by the leaf-seed `PRF` distinguishing advantage of `xmssPRFDistinguisher`
plus the `H_msg`/L-tree/Merkle plain `CR` probability and the per-leaf WOTS+ bounds. -/
theorem xmss_withSeed_eufCma_of_cr_le (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) {State : Type} (A : XMSSStatefulForger params State) :
    Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) ≤
      Game.advantage
        (xmssSeedPRFReal spec params hspec layer tree
          (xmssPRFDistinguisher spec params hspec layer tree q hq A))
        (xmssSeedPRFRand params (xmssPRFDistinguisher spec params hspec layer tree q hq A)) +
      Game.succProbability
        (xmssCollisionGame spec params
          (xmssCollisionFinder spec params hspec layer tree q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        Game.succProbability (wotsOneTimeEufCmaGame spec.toWOTSHashSpec params.wots hspec
          (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
          (xmssWOTSForgerAt spec params hspec layer tree q hq u A)) := by
  have hreal : xmssSeedPRFReal spec params hspec layer tree
      (xmssPRFDistinguisher spec params hspec layer tree q hq A) =
      xmssEufCmaGameWithSeed spec params hspec layer tree q hq A := rfl
  have hrand : xmssSeedPRFRand params (xmssPRFDistinguisher spec params hspec layer tree q hq A) =
      xmssEufCmaGame spec params hspec layer tree q hq A := rfl
  have hhop : Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) ≤
      Game.advantage
        (xmssSeedPRFReal spec params hspec layer tree
          (xmssPRFDistinguisher spec params hspec layer tree q hq A))
        (xmssSeedPRFRand params (xmssPRFDistinguisher spec params hspec layer tree q hq A)) +
      Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) := by
    rw [hreal, hrand]
    have hcoe : (Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) :
        ℝ) ≤ (Game.advantage (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A)
          (xmssEufCmaGame spec params hspec layer tree q hq A) : ℝ) +
        (Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) : ℝ) := by
      rw [Game.coe_advantage]
      linarith [le_abs_self ((Game.succProbability
        (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A) : ℝ) -
        Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A))]
    exact_mod_cast hcoe
  calc Game.succProbability (xmssEufCmaGameWithSeed spec params hspec layer tree q hq A)
      ≤ Game.advantage _ _ +
          Game.succProbability (xmssEufCmaGame spec params hspec layer tree q hq A) := hhop
    _ ≤ Game.advantage _ _ + (Game.succProbability _ + ∑ u, Game.succProbability _) :=
        add_le_add le_rfl (xmss_eufCma_of_cr_le spec hspec layer tree q hq A)
    _ = _ := (add_assoc _ _ _).symm

private theorem computableInPolyTime_xmssHMsgKey (params : XMSSParams) :
    ComputableInPolyTime
      (fun t : FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h) =>
        t.1.toList ++ t.2.1.toList ++ (natToFixedBytesBE params.wots.n t.2.2.val).toList)
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encFinEnum (Fin (2 ^ params.h)))))
      encByteString :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssDigest (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString) :
    ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h) ×
          List Byte => xmssMessageDigestFixed spec params hspec p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n)
          (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)))
      (encFixedBytes params.wots.n) := by
  have hKey := computableInPolyTime_xmssHMsgKey params
  have hRaw : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h) ×
          List Byte =>
        xmssMessageDigest spec params p.1.toList p.2.1.toList p.2.2.1.val p.2.2.2)
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n)
          (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString))) encByteString := by
    unfold xmssMessageDigest
    have hToTriple : ComputableInPolyTime
        (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n × Fin (2 ^ params.h) ×
            List Byte => (p.1, p.2.1, p.2.2.1))
        (encProd (encFixedBytes params.wots.n)
          (encProd (encFixedBytes params.wots.n)
            (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)))
        (encProd (encFixedBytes params.wots.n)
          (encProd (encFixedBytes params.wots.n) (encFinEnum (Fin (2 ^ params.h))))) := by
      realize_ppt
    exact hHMsg.comp ((hKey.comp hToTriple).prod (by realize_ppt))
  exact computableInPolyTime_ofListExact hRaw fun p =>
    (xmssMessageDigest_length spec params hspec (FixedBytes.length_toList p.1)
      (FixedBytes.length_toList p.2.1) p.2.2.1.val p.2.2.2).trans hspec

private theorem computableInPolyTime_updateMsgLog (params : XMSSParams)
    (idxFin : Fin (2 ^ params.h)) :
    ComputableInPolyTime
      (fun p : (Fin (2 ^ params.h) → List Byte) × List Byte => Function.update p.1 idxFin p.2)
      (encProd (encFinFn (2 ^ params.h) encByteString) encByteString)
      (encFinFn (2 ^ params.h) encByteString) :=
  ComputableInPolyTime.finFn fun j => by
    by_cases hj : j = idxFin
    · subst hj
      simpa only [Function.update_self] using (by realize_ppt :
        ComputableInPolyTime (fun p : (Fin (2 ^ params.h) → List Byte) × List Byte => p.2)
          (encProd (encFinFn (2 ^ params.h) encByteString) encByteString) encByteString)
    · have := ComputableInPolyTime.finFn_apply encByteString j
      simpa only [Function.update_of_ne hj] using (by realize_ppt :
        ComputableInPolyTime (fun p : (Fin (2 ^ params.h) → List Byte) × List Byte => p.1 j)
          (encProd (encFinFn (2 ^ params.h) encByteString) encByteString) encByteString)

private theorem isPPTOn_runXMSSRounds (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState)
    (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h) :
    IsPPTOn
      (encProd (encProd (encProd (encFixedBytes params.wots.n) (encFixedBytes params.wots.n))
          (encProd (encXMSSLeafSKs params) (encXMSSLeafSKs params)))
        (encProd encState (encXMSSQueryLog params)))
      (encProd encState (encXMSSQueryLog params))
      (fun p => runXMSSRounds spec params hspec layer tree p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 A
        start steps hbound p.2.1 p.2.2) := by
  have := finite_xmssFixedSig params
  have := hA.queryMsg; have := hA.receiveSig
  have := computableInPolyTime_xmssDigest spec params hspec hHMsg
  induction steps generalizing start with
  | zero => unfold runXMSSRounds runSeqRounds; realize_ppt
  | succ s ih =>
    let idxFin : Fin (2 ^ params.h) := ⟨start, by omega⟩
    have := ih (start + 1) (by omega)
    have := computableInPolyTime_updateMsgLog params idxFin
    have : ComputableInPolyTime (fun f : Fin (2 ^ params.h) → Bool => Function.update f idxFin true)
        (encFinFn (2 ^ params.h) encBool) (encFinFn (2 ^ params.h) encBool) :=
      ComputableInPolyTime.of_finite _
    have : ComputableInPolyTime
        (fun p : FixedBytes params.wots.n ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
          xmssTreeRootFixed spec params hspec layer tree p.1 p.2)
        (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params))
        (encFixedBytes params.wots.n) := ComputableInPolyTime.of_finite _
    have : ComputableInPolyTime
        (fun skPRF : FixedBytes params.wots.n => xmssLeafRandomizer spec params hspec skPRF idxFin)
        (encFixedBytes params.wots.n) (encFixedBytes params.wots.n) :=
      ComputableInPolyTime.of_finite _
    have : ComputableInPolyTime
        (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
            FixedBytes params.wots.n =>
          (⟨idxFin, xmssLeafRandomizer spec params hspec p.2.1 idxFin,
            wotsSignFixed spec.toWOTSHashSpec params.wots hspec (p.2.2.1 idxFin) p.2.2.2.2 p.1
              (ADRS.ots layer tree ⟨start, lt_trans (by omega) params.h_lt⟩ 0 0 0),
            xmssAuthPathFixed spec params hspec layer tree p.1 p.2.2.2.1 idxFin⟩ :
            XMSSFixedSig params))
        (encProd (encFixedBytes params.wots.n)
          (encProd (encFixedBytes params.wots.n)
            (encProd (encXMSSLeafSKs params)
              (encProd (encXMSSLeafSKs params) (encFixedBytes params.wots.n)))))
        (encXMSSFixedSig params) := ComputableInPolyTime.of_finite _
    let encIn := encProd (encProd (encProd (encFixedBytes params.wots.n)
        (encFixedBytes params.wots.n)) (encProd (encXMSSLeafSKs params) (encXMSSLeafSKs params)))
      (encProd encState (encXMSSQueryLog params))
    change IsPPTOn encIn _ fun p => do
      let (st₂, msg) ← (do
        let (msg, st₁) ← A.queryMsg p.2.1
        let root := xmssTreeRootFixed spec params hspec layer tree p.1.1.1 p.1.2.2
        let r := xmssLeafRandomizer spec params hspec p.1.1.2 idxFin
        let digest := xmssMessageDigestFixed spec params hspec r root idxFin msg
        let otsADRS := ADRS.ots layer tree ⟨start, lt_trans (by omega) params.h_lt⟩ 0 0 0
        let wotsSig := wotsSignFixed spec.toWOTSHashSpec params.wots hspec (p.1.2.1 idxFin) digest
          p.1.1.1 otsADRS
        let authPath := xmssAuthPathFixed spec params hspec layer tree p.1.1.1 p.1.2.2 idxFin
        let st₂ ← A.receiveSig st₁ ⟨idxFin, r, wotsSig, authPath⟩
        return (st₂, msg))
      runXMSSRounds spec params hspec layer tree p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 A (start + 1) s
        (by omega) st₂ (Function.update p.2.2.1 idxFin true, Function.update p.2.2.2 idxFin msg)
    realize_ppt

private theorem computableInPolyTime_xmssFresh (params : XMSSParams) :
    ComputableInPolyTime
      (fun p : ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) × List Byte =>
        xmssFresh params p.1 p.2)
      (encProd (encXMSSQueryLog params) encByteString) encBool := by
  have hEq : ComputableInPolyTime (fun p : List Byte × List Byte => decide (p.1 = p.2))
      (encProd encByteString encByteString) encBool := by realize_ppt
  have hOr : ComputableInPolyTime (fun b : Bool × Bool => !b.1 || !b.2)
      (encProd encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hEach : ComputableInPolyTime
      (fun p : ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) × List Byte =>
        fun u : Fin (2 ^ params.h) => !(p.1.1 u) || !(decide (p.1.2 u = p.2)))
      (encProd (encXMSSQueryLog params) encByteString) (encFinFn (2 ^ params.h) encBool) :=
    ComputableInPolyTime.finFn fun u => by
      have := ComputableInPolyTime.finFn_apply encBool u
      have := ComputableInPolyTime.finFn_apply encByteString u
      realize_ppt
  have hAll : ComputableInPolyTime
      (fun f : Fin (2 ^ params.h) → Bool => decide (∀ u : Fin (2 ^ params.h), f u = true))
      (encFinFn (2 ^ params.h) encBool) encBool := ComputableInPolyTime.of_finite _
  exact (hAll.comp hEach).of_enc_eq fun p => congrArg encBool (by
    simp only [Function.comp_def, xmssFresh]
    refine decide_eq_decide.mpr ⟨fun h u => ?_, fun h u hu heq => ?_⟩
    · cases hu : p.1.1 u
      · simp
      · simp [decide_eq_false (h u hu)]
    · have h1 := h u
      simp only [hu, heq, decide_true, Bool.not_true, Bool.or_self] at h1
      exact Bool.false_ne_true h1)

private theorem computableInPolyTime_xmssFixedSig_r (params : XMSSParams) :
    ComputableInPolyTime (fun s : XMSSFixedSig params => s.r)
      (encXMSSFixedSig params) (encFixedBytes params.wots.n) := by
  have := finite_xmssFixedSig params
  exact ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssFixedSig_idx (params : XMSSParams) :
    ComputableInPolyTime (fun s : XMSSFixedSig params => s.idx)
      (encXMSSFixedSig params) (encFinEnum (Fin (2 ^ params.h))) := by
  have := finite_xmssFixedSig params
  exact ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssHonestWotsPKs (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) :
    ComputableInPolyTime
      (fun p : FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
        xmssHonestWotsPKsFixed spec params hspec layer tree p.1 p.2)
      (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params)) (encXMSSLeafSKs params) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssTreeRoot (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) :
    ComputableInPolyTime
      (fun p : FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
        xmssTreeRootFixed spec params hspec layer tree p.1
          (xmssHonestWotsPKsFixed spec params hspec layer tree p.1 p.2))
      (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params))
      (encFixedBytes params.wots.n) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssUpdatedWotsPKs (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (u : Fin (2 ^ params.h)) :
    ComputableInPolyTime
      (fun p : (Fin params.wots.len → FixedBytes params.wots.n) × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
        Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree p.2.1 p.2.2) u p.1)
      (encProd (encFixedBytesVec params.wots.len params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params)))
      (encXMSSLeafSKs params) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssUpdatedTreeRoot (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (u : Fin (2 ^ params.h)) :
    ComputableInPolyTime
      (fun p : (Fin params.wots.len → FixedBytes params.wots.n) × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) =>
        xmssTreeRootFixed spec params hspec layer tree p.2.1
          (Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree p.2.1 p.2.2) u p.1))
      (encProd (encFixedBytesVec params.wots.len params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params)))
      (encFixedBytes params.wots.n) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_xmssVerifyFixed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString) :
    ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n × List Byte ×
          XMSSFixedSig params =>
        xmssVerify spec params hspec layer tree ⟨p.1.toList, p.2.1.toList⟩ p.2.2.1
          p.2.2.2.toByteSig)
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encProd encByteString (encXMSSFixedSig params))))
      encBool := by
  have := finite_xmssFixedSig params
  have := computableInPolyTime_xmssDigest spec params hspec hHMsg
  have := computableInPolyTime_xmssFixedSig_r params
  have := computableInPolyTime_xmssFixedSig_idx params
  have hVerFin : ComputableInPolyTime
      (fun t : FixedBytes params.wots.n × FixedBytes params.wots.n × XMSSFixedSig params ×
          FixedBytes params.wots.n =>
        decide (xmssRootFromSig spec params layer tree t.2.2.1.idx t.2.2.2.toList
          (FixedBytes.length_toList t.2.2.2) ⟨toByteListVec t.2.2.1.wotsSig,
            toByteListVec t.2.2.1.authPath⟩ t.2.1.toList = t.1.toList))
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n)
          (encProd (encXMSSFixedSig params) (encFixedBytes params.wots.n)))) encBool :=
    ComputableInPolyTime.of_finite _
  have hComp : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n × List Byte ×
          XMSSFixedSig params =>
        (p.1, p.2.1, p.2.2.2,
          xmssMessageDigestFixed spec params hspec p.2.2.2.r p.1 p.2.2.2.idx p.2.2.1))
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n) (encProd encByteString (encXMSSFixedSig params))))
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n)
          (encProd (encXMSSFixedSig params) (encFixedBytes params.wots.n)))) := by realize_ppt
  exact (hVerFin.comp hComp).of_enc_eq fun p => congrArg encBool
    (xmssVerify_toByteSig spec hspec layer tree p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Non-uniform fixed-parameter `IsPPTOn` certificate for `xmssPRFDistinguisher` (pending a bounded
concrete complexity model): requires `spec.hMsg` polytime on unbounded `List Byte` messages
(`hHMsg`) and `A.IsPPT`, while fixed-size hash/tree/WOTS+ maps use `ComputableInPolyTime.of_finite`
with no computability hypotheses on `spec.f`, `spec.prf`, or `spec.h`. -/
theorem isPPTOn_xmssPRFDistinguisher (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encXMSSLeafSKs params) encBool
      (xmssPRFDistinguisher spec params hspec layer tree q hq A) := by
  have := finite_xmssFixedSig params
  have := isPPTOn_sampleFixedBytes encUnit params.wots.n
  have := hA.init
  have := hA.finish
  have := isPPTOn_runXMSSRounds spec hspec layer tree hHMsg hA 0 q (by omega)
  have := computableInPolyTime_xmssFresh params
  have := computableInPolyTime_xmssVerifyFixed spec params hspec layer tree hHMsg
  have := computableInPolyTime_xmssHonestWotsPKs spec params hspec layer tree
  have := computableInPolyTime_xmssTreeRoot spec params hspec layer tree
  realize_ppt [xmssPRFDistinguisher, xmssEufCmaBody]

private theorem computableInPolyTime_xmssExtractCollision (spec : XMSSHashSpec)
    (params : XMSSParams) (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32))
    (tree : Fin (2 ^ 64))
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString) :
    ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) ×
          List Byte × XMSSFixedSig params =>
        xmssExtractCollision spec params hspec layer tree p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
          p.2.2.2.2.2)
      (encProd (encFixedBytes params.wots.n)
        (encProd (encFixedBytes params.wots.n)
          (encProd (encXMSSLeafSKs params)
            (encProd (encXMSSQueryLog params) (encProd encByteString (encXMSSFixedSig params))))))
      encXMSSCollision := by
  have := finite_xmssFixedSig params
  let encDom := encProd (encFixedBytes params.wots.n)
    (encProd (encFixedBytes params.wots.n)
      (encProd (encXMSSLeafSKs params)
        (encProd (encXMSSQueryLog params) (encProd encByteString (encXMSSFixedSig params)))))
  have := computableInPolyTime_xmssFixedSig_idx params
  have hSigP : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) ×
          List Byte × XMSSFixedSig params => p.2.2.2.2.2.idx)
      encDom (encFinEnum (Fin (2 ^ params.h))) := by realize_ppt
  have : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) ×
          List Byte × XMSSFixedSig params => p.2.2.2.1.1 p.2.2.2.2.2.idx) encDom encBool :=
    ComputableInPolyTime.finFn_apply' (by realize_ppt) hSigP
  have : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          ((Fin (2 ^ params.h) → Bool) × (Fin (2 ^ params.h) → List Byte)) ×
          List Byte × XMSSFixedSig params => p.2.2.2.1.2 p.2.2.2.2.2.idx) encDom encByteString :=
    ComputableInPolyTime.finFn_apply' (by realize_ppt) hSigP
  have := computableInPolyTime_xmssDigest spec params hspec hHMsg
  have := computableInPolyTime_xmssFixedSig_r params
  have := computableInPolyTime_xmssTreeRoot spec params hspec layer tree
  have := computableInPolyTime_xmssHMsgKey params
  have : ComputableInPolyTime
      (fun p : FixedBytes params.wots.n × XMSSFixedSig params =>
        xmssLeafRandomizer spec params hspec p.1 p.2.idx)
      (encProd (encFixedBytes params.wots.n) (encXMSSFixedSig params))
      (encFixedBytes params.wots.n) := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun t : Bool × FixedBytes params.wots.n × FixedBytes params.wots.n =>
        t.1 && decide (t.2.1 = t.2.2))
      (encProd encBool (encProd (encFixedBytes params.wots.n) (encFixedBytes params.wots.n)))
      encBool := ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun t : FixedBytes params.wots.n ×
          (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
          XMSSFixedSig params × FixedBytes params.wots.n =>
        extractXMSSNodeCollision spec params t.1.toList layer tree
          (fun u => toByteListVec (xmssHonestWotsPKsFixed spec params hspec layer tree t.1 t.2.1 u))
          t.2.2.1.idx
          (wotsPKFromSig spec.toWOTSHashSpec params.wots (toByteListVec t.2.2.1.wotsSig)
            t.2.2.2.toList (FixedBytes.length_toList t.2.2.2) t.1.toList
            (ADRS.ots layer tree ⟨t.2.2.1.idx.val, lt_trans t.2.2.1.idx.isLt params.h_lt⟩ 0 0 0))
          (toByteListVec t.2.2.1.authPath))
      (encProd (encFixedBytes params.wots.n)
        (encProd (encXMSSLeafSKs params)
          (encProd (encXMSSFixedSig params) (encFixedBytes params.wots.n)))) encXMSSCollision :=
    ComputableInPolyTime.of_finite _
  unfold xmssExtractCollision
  dsimp only
  realize_ppt

/-- Non-uniform fixed-parameter `IsPPTOn` certificate for `xmssCollisionFinder` (pending a bounded
concrete complexity model): requires `spec.hMsg` polytime on unbounded `List Byte` messages
(`hHMsg`) and `A.IsPPT`, while fixed-size hash/tree/WOTS+ maps use `ComputableInPolyTime.of_finite`
with no computability hypotheses on `spec.f`, `spec.prf`, or `spec.h`. -/
theorem isPPTOn_xmssCollisionFinder (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encFixedBytes params.wots.n) encXMSSCollision
      (xmssCollisionFinder spec params hspec layer tree q hq A) := by
  have := finite_xmssFixedSig params
  have := isPPTOn_sampleFixedBytesTable (encFixedBytes params.wots.n) (2 ^ params.h)
    params.wots.len params.wots.n
  have := isPPTOn_sampleFixedBytes
    (encProd (encFixedBytes params.wots.n) (encXMSSLeafSKs params)) params.wots.n
  have := hA.init
  have := hA.finish
  have := isPPTOn_runXMSSRounds spec hspec layer tree hHMsg hA 0 q (by omega)
  have := computableInPolyTime_xmssExtractCollision spec params hspec layer tree hHMsg
  have := computableInPolyTime_xmssHonestWotsPKs spec params hspec layer tree
  have := computableInPolyTime_xmssTreeRoot spec params hspec layer tree
  unfold xmssCollisionFinder sampleXMSSLeafSKs
  dsimp only
  realize_ppt

private theorem isPPTOn_xmssWOTSForgerPrefix (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (u : Fin (2 ^ params.h)) (steps : ℕ) (hsteps : steps ≤ 2 ^ params.h)
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encProd (encFixedBytesVec params.wots.len params.wots.n) (encFixedBytes params.wots.n))
      (encProd (encXMSSLeafSKs params)
        (encProd (encFixedBytes params.wots.n) (encProd (encFixedBytes params.wots.n) encState)))
      (xmssWOTSForgerPrefix spec params hspec layer tree u steps hsteps A) := by
  let encIn :=
    encProd (encFixedBytesVec params.wots.len params.wots.n) (encFixedBytes params.wots.n)
  have := finite_xmssFixedSig params
  have := isPPTOn_sampleFixedBytesTable encIn (2 ^ params.h) params.wots.len params.wots.n
  have := isPPTOn_sampleFixedBytes (encProd encIn (encXMSSLeafSKs params)) params.wots.n
  have := hA.init
  have := isPPTOn_runXMSSRounds spec hspec layer tree hHMsg hA 0 steps (by omega)
  have := computableInPolyTime_xmssUpdatedWotsPKs spec params hspec layer tree u
  have := computableInPolyTime_xmssUpdatedTreeRoot spec params hspec layer tree u
  unfold xmssWOTSForgerPrefix sampleXMSSLeafSKs
  dsimp only
  realize_ppt

/-- Non-uniform fixed-parameter `IsPPT` certificate for `xmssWOTSForgerAt` (pending a bounded
concrete complexity model): requires `spec.hMsg` polytime on unbounded `List Byte` messages
(`hHMsg`) and `A.IsPPT`, while fixed-size hash/tree/WOTS+ maps use `ComputableInPolyTime.of_finite`
with no computability hypotheses on `spec.f`, `spec.prf`, or `spec.h`. -/
theorem isPPT_xmssWOTSForgerAt (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (q : ℕ) (hq : q ≤ 2 ^ params.h) (u : Fin (2 ^ params.h))
    (hHMsg : ComputableInPolyTime (fun p : List Byte × List Byte => spec.hMsg p.1 p.2)
      (encProd encByteString encByteString) encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : XMSSStatefulForger params State} (hA : A.IsPPT encState) :
    (xmssWOTSForgerAt spec params hspec layer tree q hq u A).IsPPT
      (encXMSSToWOTSForgerState params encState) := by
  have := finite_xmssFixedSig params
  have := hA.queryMsg
  have := hA.receiveSig
  have := hA.finish
  have := computableInPolyTime_xmssDigest spec params hspec hHMsg
  have := computableInPolyTime_xmssFixedSig_r params
  have := computableInPolyTime_xmssFixedSig_idx params
  have : ComputableInPolyTime (fun s : XMSSFixedSig params => s.wotsSig)
      (encXMSSFixedSig params) (encFixedBytesVec params.wots.len params.wots.n) :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime (fun x : FixedBytes params.wots.n => flipFirstByte x)
      (encFixedBytes params.wots.n) (encFixedBytes params.wots.n) :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime (fun skPRF : FixedBytes params.wots.n =>
      xmssLeafRandomizer spec params hspec skPRF u)
      (encFixedBytes params.wots.n) (encFixedBytes params.wots.n) :=
    ComputableInPolyTime.of_finite _
  refine ⟨?_, ?_⟩
  · by_cases hu : u.val < q
    · have := isPPTOn_xmssWOTSForgerPrefix spec hspec layer tree u u.val (by omega) hHMsg hA
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt
    · have := isPPTOn_xmssWOTSForgerPrefix spec hspec layer tree u q hq hHMsg hA
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt
  · by_cases hu : u.val < q
    · have := isPPTOn_runXMSSRounds spec hspec layer tree hHMsg hA (u.val + 1)
        (q - 1 - u.val) (by omega)
      have := computableInPolyTime_xmssUpdatedWotsPKs spec params hspec layer tree u
      have := computableInPolyTime_xmssUpdatedTreeRoot spec params hspec layer tree u
      have : ComputableInPolyTime
          (fun p : (Fin params.wots.len → FixedBytes params.wots.n) × FixedBytes params.wots.n ×
              (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) ×
              FixedBytes params.wots.n × (Fin params.wots.len → FixedBytes params.wots.n) =>
            (⟨u, xmssLeafRandomizer spec params hspec p.2.2.2.1 u, p.2.2.2.2,
              xmssAuthPathFixed spec params hspec layer tree p.2.1
                (Function.update (xmssHonestWotsPKsFixed spec params hspec layer tree p.2.1 p.2.2.1)
                  u p.1) u⟩ : XMSSFixedSig params))
          (encProd (encFixedBytesVec params.wots.len params.wots.n)
            (encProd (encFixedBytes params.wots.n)
              (encProd (encXMSSLeafSKs params)
                (encProd (encFixedBytes params.wots.n)
                  (encFixedBytesVec params.wots.len params.wots.n)))))
          (encXMSSFixedSig params) := ComputableInPolyTime.of_finite _
      simp only [xmssWOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt
    · simp only [xmssWOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt

/-! ### Checked positive and negative witnesses -/

/-- Failing-instance separation witness for `xmssCollisionGame` vs. randomized `M-eTCR`:
patching any `base : XMSSHashSpec` at the single unseeded key `0^(3n)` on message `[1]` yields a
0-query `B` winning `xmssCollisionGame` with `Game.succProbability = 1` (independent of `seed`),
while `xmssMessageDigest` stays unchanged on every non-zero randomizer `r ≠ zeroFixedBytes n` and
a uniform `r ← FixedBytes.sample n` hits `zeroFixedBytes n` with probability at most
`2 ^ (-8 * n)`. -/
private example (base : XMSSHashSpec) (params : XMSSParams) (hspec : base.n = params.wots.n) :
    let k0 : List Byte := List.replicate (3 * base.n) 0
    let patched : XMSSHashSpec := {
      base with
      hMsg := fun k m => if k = k0 ∧ m = [1] then base.hMsg k0 [0] else base.hMsg k m
      hMsg_length := fun k m hk => by
        split_ifs
        · exact base.hMsg_length k0 [0] List.length_replicate
        · exact base.hMsg_length k m hk
    }
    let B : FixedBytes params.wots.n → ProbComp XMSSCollision :=
      fun _ => pure ⟨true, ADRS.hashTree 0 0 0 0 0, k0, [0], k0, [1]⟩
    Game.succProbability (xmssCollisionGame patched params B) = 1 ∧
      (∀ (r root : FixedBytes params.wots.n) (idx : ℕ) (msg : List Byte),
        r ≠ zeroFixedBytes params.wots.n →
        xmssMessageDigest patched params r.toList root.toList idx msg =
          xmssMessageDigest base params r.toList root.toList idx msg) ∧
      ((ProbComp.eval (FixedBytes.sample params.wots.n)).map
        (fun r => decide (r = zeroFixedBytes params.wots.n))) true ≤
        (2 ^ (8 * params.wots.n) : ℝ≥0∞)⁻¹ := by
  intro k0 patched B
  refine ⟨?_, ?_, ?_⟩
  · have hone : xmssCollisionGame patched params B = PMF.pure true := by
      simp only [xmssCollisionGame, B, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun _ _ => ?_).trans
        (PMF.bind_const _ (PMF.pure true))
      simp only [XMSSCollision.wins, ↓reduceIte]
      refine congrArg PMF.pure (decide_eq_true ⟨fun h => absurd (Prod.mk.inj h).2 (by decide),
        List.length_replicate, List.length_replicate, ?_⟩)
      simp only [patched, true_and, show ([0] : List Byte) ≠ [1] by decide, ↓reduceIte]
    simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  · intro r root idx msg hr
    have hne : r.toList ++ root.toList ++ (natToFixedBytesBE params.wots.n idx).toList ≠ k0 := by
      intro heq
      have ht := congrArg (List.take params.wots.n) heq
      rw [List.append_assoc, List.take_left' (FixedBytes.length_toList r),
        List.take_replicate, min_eq_left (by omega)] at ht
      exact hr (FixedBytes.toList_injective
        (ht.trans (List.ofFn_const params.wots.n (0 : Byte)).symm))
    simp only [xmssMessageDigest, patched, hne, false_and, ↓reduceIte]
  · rw [FixedBytes.eval_sample]
    exact FixedBytes.uniform_test_le fun _ ha _ hb =>
      (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm

/-- Concrete SHA-256-width (`n = 32`) `XMSSHashSpec` with constant-zero `prf` and `hMsg`, used in
the concrete `XMSSParams.sha256H10` parameter checks below. -/
private def xmssConstZeroSpec : XMSSHashSpec where
  n := 32
  f := fun _ x => x
  prf := fun _ _ => List.replicate 32 0
  f_length := fun _ _ _ hx => hx
  prf_length := fun _ _ _ _ => List.length_replicate
  h := fun _ m => m.take 32
  h_length := fun _ _ _ hm => by
    simp only [List.length_take, hm]
    omega
  hMsg := fun _ _ => List.replicate 32 0
  hMsg_length := fun _ _ _ => List.length_replicate

/-- Concrete parameter check on `XMSSParams.sha256H10` (`n = 32, w = 16, h = 10`, `q = 1`) with
constant-zero `spec.prf` (confirming `SK_PRF` non-dependence): a non-colliding `B` achieves
`xmssCollisionGame = 0 < 1`, a 1-query replay adversary achieves `xmssEufCmaGame = 0 < 1` and
`xmssEufCmaGameWithSeed = 0 < 1`, and `xmss_eufCma_of_cr_le` instantiates non-vacuously. -/
private example :
    let params := XMSSParams.sha256H10
    let idx0 : Fin (2 ^ params.h) := ⟨0, Nat.two_pow_pos _⟩
    let dummySig : XMSSFixedSig params :=
      ⟨idx0, zeroFixedBytes _, fun _ => zeroFixedBytes _, fun _ => zeroFixedBytes _⟩
    let A : XMSSStatefulForger params Unit := {
      init := fun _ _ => pure (), queryMsg := fun _ => pure ([0], ()),
      receiveSig := fun _ _ => pure (), finish := fun _ => pure ([0], dummySig)
    }
    let B₀ : FixedBytes params.wots.n → ProbComp XMSSCollision :=
      fun _ => pure ⟨true, ADRS.hashTree 0 0 0 0 0, List.replicate 96 0, [0],
        List.replicate 96 0, [0]⟩
    Game.succProbability (xmssCollisionGame xmssConstZeroSpec params B₀) = 0 ∧
      Game.succProbability
        (xmssEufCmaGame xmssConstZeroSpec params rfl 0 0 1 Nat.one_le_two_pow A) = 0 ∧
      Game.succProbability
        (xmssEufCmaGameWithSeed xmssConstZeroSpec params rfl 0 0 1 Nat.one_le_two_pow A) = 0 ∧
      Game.succProbability
        (xmssEufCmaGame xmssConstZeroSpec params rfl 0 0 1 Nat.one_le_two_pow A) ≤
        Game.succProbability (xmssCollisionGame xmssConstZeroSpec params
          (xmssCollisionFinder xmssConstZeroSpec params rfl 0 0 1 Nat.one_le_two_pow A)) +
        ∑ u : Fin (2 ^ params.h), Game.succProbability
          (wotsOneTimeEufCmaGame xmssConstZeroSpec.toWOTSHashSpec params.wots rfl
            (ADRS.ots 0 0 ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
            (xmssWOTSForgerAt xmssConstZeroSpec params rfl 0 0 1 Nat.one_le_two_pow u A)) := by
  suffices hgen : ∀ (params : XMSSParams) (hspec : xmssConstZeroSpec.n = params.wots.n),
      let idx0 : Fin (2 ^ params.h) := ⟨0, Nat.two_pow_pos _⟩
      let dummySig : XMSSFixedSig params :=
        ⟨idx0, zeroFixedBytes _, fun _ => zeroFixedBytes _, fun _ => zeroFixedBytes _⟩
      let A : XMSSStatefulForger params Unit := {
        init := fun _ _ => pure (), queryMsg := fun _ => pure ([0], ()),
        receiveSig := fun _ _ => pure (), finish := fun _ => pure ([0], dummySig)
      }
      let B₀ : FixedBytes params.wots.n → ProbComp XMSSCollision :=
        fun _ => pure ⟨true, ADRS.hashTree 0 0 0 0 0, List.replicate 96 0, [0],
          List.replicate 96 0, [0]⟩
      Game.succProbability (xmssCollisionGame xmssConstZeroSpec params B₀) = 0 ∧
        Game.succProbability
          (xmssEufCmaGame xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A) = 0 ∧
        Game.succProbability
          (xmssEufCmaGameWithSeed xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A) = 0 ∧
        Game.succProbability
          (xmssEufCmaGame xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A) ≤
          Game.succProbability (xmssCollisionGame xmssConstZeroSpec params
            (xmssCollisionFinder xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A)) +
          ∑ u : Fin (2 ^ params.h), Game.succProbability
            (wotsOneTimeEufCmaGame xmssConstZeroSpec.toWOTSHashSpec params.wots hspec
              (ADRS.ots 0 0 ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
              (xmssWOTSForgerAt xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow u A)) by
    exact hgen XMSSParams.sha256H10 rfl
  intro params hspec idx0 dummySig A B₀
  have hcol0 : xmssCollisionGame xmssConstZeroSpec params B₀ = PMF.pure false := by
    simp only [xmssCollisionGame, B₀, XMSSCollision.wins, ↓reduceIte, ne_eq, not_true_eq_false,
      false_and, decide_false, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    exact PMF.bind_const _ (PMF.pure false)
  have hbody0 : ∀ leafSKs seed skPRF,
      ProbComp.eval (xmssEufCmaBody xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A
        leafSKs seed skPRF) = PMF.pure false := fun leafSKs seed skPRF => by
    simp only [xmssEufCmaBody, runXMSSRounds, runSeqRounds, xmssRoundBody, A, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    have hnf : xmssFresh params
        (Function.update (emptyXMSSLog params).1 ⟨0, Nat.two_pow_pos _⟩ true,
          Function.update (emptyXMSSLog params).2 ⟨0, Nat.two_pow_pos _⟩ [0]) [0] = false := by
      simp only [xmssFresh, decide_eq_false_iff_not, not_forall, Classical.not_not]
      exact ⟨idx0, Function.update_self .., Function.update_self ..⟩
    simp only [hnf, Bool.false_and]
  have heuf0 : xmssEufCmaGame xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A =
      PMF.pure false := by
    simp only [xmssEufCmaGame, ProbComp.eval_bind, hbody0, PMF.bind_const]
  have hseed0 : xmssEufCmaGameWithSeed xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A =
      PMF.pure false := by
    simp only [xmssEufCmaGameWithSeed, ProbComp.eval_bind, hbody0, PMF.bind_const]
  refine ⟨?_, ?_, ?_, xmss_eufCma_of_cr_le xmssConstZeroSpec hspec 0 0 1 Nat.one_le_two_pow A⟩ <;>
    simp only [Game.succProbability, hcol0, heuf0, hseed0, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toNNReal_zero]

/-- End-to-end collision-extraction witness for any 32-byte `XMSSParams` (including
`XMSSParams.sha256H10`, `q = 1`): when `spec.hMsg` collapses `[0]` and `[1]` to the same digest,
`xmssCollisionFinder` on a 1-query replay-to-fresh-message forger wins `xmssCollisionGame` with
probability `1`. -/
private example (params : XMSSParams) (hspec : xmssConstZeroSpec.n = params.wots.n) :
    let idx0 : Fin (2 ^ params.h) := ⟨0, Nat.two_pow_pos _⟩
    let dummySig : XMSSFixedSig params :=
      ⟨idx0, zeroFixedBytes _, fun _ => zeroFixedBytes _, fun _ => zeroFixedBytes _⟩
    let A : XMSSStatefulForger params (XMSSFixedSig params) := {
      init := fun _ _ => pure dummySig, queryMsg := fun st => pure ([0], st),
      receiveSig := fun _ sig => pure sig, finish := fun sig => pure ([1], sig)
    }
    Game.succProbability (xmssCollisionGame xmssConstZeroSpec params
      (xmssCollisionFinder xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A)) = 1 := by
  intro idx0 dummySig A
  have hdm : ∀ r root idx,
      xmssMessageDigestFixed xmssConstZeroSpec params hspec r root idx [0] =
        xmssMessageDigestFixed xmssConstZeroSpec params hspec r root idx [1] := fun _ _ _ => rfl
  have hcol1 : xmssCollisionGame xmssConstZeroSpec params
      (xmssCollisionFinder xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A) =
        PMF.pure true := by
    simp only [xmssCollisionGame, xmssCollisionFinder, runXMSSRounds, runSeqRounds, xmssRoundBody,
      A, xmssExtractCollision, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, Function.update_self, hdm, decide_true, Bool.and_self, ↓reduceIte,
      XMSSCollision.wins]
    refine (PMF.bind_congr_on_support _ _ _ fun _ _ =>
      (PMF.bind_congr_on_support _ _ _ fun _ _ =>
        (PMF.bind_congr_on_support _ _ _ fun _ _ => congrArg PMF.pure ?_).trans
          (PMF.bind_const _ (PMF.pure true))).trans
        (PMF.bind_const _ (PMF.pure true))).trans (PMF.bind_const _ (PMF.pure true))
    refine decide_eq_true ⟨fun h => absurd (Prod.mk.inj h).2 (by decide), ?_, ?_, rfl⟩ <;>
      · simp only [List.length_append, FixedBytes.length_toList]
        omega
  simp only [Game.succProbability, hcol1, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- End-to-end positive forgery witness for any 32-byte `XMSSParams` (including
`XMSSParams.sha256H10`, `q = 1`): when `spec.hMsg` collapses `[0]` and `[1]` to the same digest,
a 1-query forger replaying leaf `0`'s signature onto `[1]` wins `xmssEufCmaGame` with
probability `1`. -/
private example (params : XMSSParams) (hspec : xmssConstZeroSpec.n = params.wots.n) :
    let idx0 : Fin (2 ^ params.h) := ⟨0, Nat.two_pow_pos _⟩
    let dummySig : XMSSFixedSig params :=
      ⟨idx0, zeroFixedBytes _, fun _ => zeroFixedBytes _, fun _ => zeroFixedBytes _⟩
    let A : XMSSStatefulForger params (XMSSFixedSig params) := {
      init := fun _ _ => pure dummySig, queryMsg := fun st => pure ([0], st),
      receiveSig := fun _ sig => pure sig, finish := fun sig => pure ([1], sig)
    }
    Game.succProbability
      (xmssEufCmaGame xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A) = 1 := by
  intro idx0 dummySig A
  have hdm : ∀ r root idx,
      xmssMessageDigestFixed xmssConstZeroSpec params hspec r root idx [0] =
        xmssMessageDigestFixed xmssConstZeroSpec params hspec r root idx [1] := fun _ _ _ => rfl
  have heuf1 : xmssEufCmaGame xmssConstZeroSpec params hspec 0 0 1 Nat.one_le_two_pow A =
      PMF.pure true := by
    simp only [xmssEufCmaGame, xmssEufCmaBody, runXMSSRounds, runSeqRounds, xmssRoundBody, A,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun leafSKs _ =>
      (PMF.bind_congr_on_support _ _ _ fun seed _ =>
        (PMF.bind_congr_on_support _ _ _ fun skPRF _ => congrArg PMF.pure ?_).trans
          (PMF.bind_const _ (PMF.pure true))).trans
        (PMF.bind_const _ (PMF.pure true))).trans (PMF.bind_const _ (PMF.pure true))
    have hfr : xmssFresh params (Function.update (emptyXMSSLog params).1 idx0 true,
        Function.update (emptyXMSSLog params).2 idx0 [0]) [1] = true := by
      simp only [xmssFresh, decide_eq_true_eq]
      intro u hu
      rcases eq_or_ne u idx0 with rfl | hne
      · simp only [Function.update_self]
        decide
      · simp only [Function.update_of_ne hne, emptyXMSSLog, Bool.false_eq_true] at hu
    rw [hfr, Bool.true_and, xmssVerify_toByteSig xmssConstZeroSpec hspec, decide_eq_true_eq, hdm]
    have hpkEq : (fun u => toByteListVec
        (xmssHonestWotsPKsFixed xmssConstZeroSpec params hspec 0 0 seed leafSKs u)) =
        xmssHonestWotsPKs xmssConstZeroSpec params seed.toList 0 0 leafSKs :=
      funext fun _ => funext fun _ => FixedBytes.toList_ofListExact _ _
    set root := xmssTreeRootFixed xmssConstZeroSpec params hspec 0 0 seed
      (xmssHonestWotsPKsFixed xmssConstZeroSpec params hspec 0 0 seed leafSKs)
    set d1 := xmssMessageDigestFixed xmssConstZeroSpec params hspec
      (xmssLeafRandomizer xmssConstZeroSpec params hspec skPRF idx0) root idx0 [1]
    have hts := xmssRootFromSig_xmssTreeSig xmssConstZeroSpec params 0 0 seed.toList leafSKs idx0
      (FixedBytes.length_toList d1)
    have hsigEq : ReducedXMSSSig.mk
        (toByteListVec (wotsSignFixed xmssConstZeroSpec.toWOTSHashSpec params.wots hspec
          (leafSKs idx0) d1 seed (ADRS.ots 0 0 ⟨idx0.val, lt_trans idx0.isLt params.h_lt⟩ 0 0 0)))
        (toByteListVec (xmssAuthPathFixed xmssConstZeroSpec params hspec 0 0 seed
          (xmssHonestWotsPKsFixed xmssConstZeroSpec params hspec 0 0 seed leafSKs) idx0)) =
        xmssTreeSig xmssConstZeroSpec params 0 0 seed.toList leafSKs idx0 d1.toList
          (FixedBytes.length_toList d1) := by
      refine congrArg₂ ReducedXMSSSig.mk (funext fun _ => ?_) (funext fun l => ?_)
      · simp only [toByteListVec, wotsSignFixed, wotsSign, toList_wotsChainFixed]
      · exact (FixedBytes.toList_ofListExact _ _).trans (by rw [hpkEq])
    rw [hsigEq, hts]
    exact (by rw [xmssGenPK, ← hpkEq] : _ = xmssTreeRoot _ _ _ _ _ _).trans
      (FixedBytes.toList_ofListExact _ _).symm
  simp only [Game.succProbability, heuf1, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.Protocols.HashSig
