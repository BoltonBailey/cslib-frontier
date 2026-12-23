/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.ROM.FsPresample
public import CslibFrontier.Crypto.Protocols.Ligero.UnindexedLeafIOP
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Un-indexed salted-leaf BCS ROM overlay reduction and HVZK lift for Ligero

Completes the classical-ROM hiding / HVZK lift for `unindexedSaltedIOP` (advancing #643), building
on the length-separated codec and soundness results in
`CslibFrontier.Crypto.Protocols.Ligero.UnindexedLeafIOP` and the generic Fiat–Shamir pre-sampling
and hidden-overlay lemmas in `CslibFrontier.Crypto.Protocols.BCS.ROM.{FsPresample,UnindexedLeaf}`:

1. **Exact injective-nonce hybrid (`unindexed_fixed_inj_nonce_eq_overlay`)**: for every
   pairwise-distinct nonce vector, running `bcsProveROM` on `unindexedSaltedIOP` from an empty
   two-channel cache equals sampling Fiat–Shamir challenges uniformly upfront, running the
   witness-free `buildUnindexedProofProg` from the opened-leaf cache, and keeping the unopened leaf
   entries as a hidden Merkle-channel `cacheOverlay`.
2. **Per-challenge overlay removal (`unindexed_overlay_step_closeTo_of_card`)**: when a challenge
   vector opens at least `t'` distinct Round-0 columns, dropping all unopened leaf entries shifts
   any `q_MT`-query distinguisher by at most `q_MT * (n - t') / 2 ^ nonceBits`.
3. **Full reduction and HVZK lift (`unindexed_bcsProve_closeTo_view`,
   `unindexed_bcs_rom_hvzk_lift`, `unindexed_bcs_rom_hvzk_adv_le`)**: combining the nonce-collision
   birthday bound with overlay removal puts `unindexedProveGame` within
   `n.choose 2 / 2 ^ nonceBits + q_MT * n / 2 ^ nonceBits` of the witness-free opened-view
   continuation `unindexedRunFromView`, lifting any `ε_hvzk`-HVZK simulator for `mkUnindexedView`
   to single-proof post-proof-adaptive classical-ROM BCS zero knowledge.

An inline private example over `ZMod 11` (`n = 2`, `d = 1`, `t = 1`, `nonceBits = 8`, `σ = 16`,
`q_MT = 4`, constant equal witness columns) checks `0 < Pr[¬ Injective] ≤ 1 / 256`,
`0 < totalRhs < 1`, `unindexed_bcsProve_closeTo_view`, the tighter `t' = 1`
`unindexed_overlay_step_closeTo_of_card` bound, and `unindexed_bcs_rom_hvzk_adv_le`.

## Scope

* **Single-proof, post-proof-adaptive distinguisher:** `unindexedProveGame` starts from an empty
  two-channel random-oracle cache (no pre-proof Merkle or Fiat–Shamir queries). The distinguisher
  `D` runs adaptively after receiving the proof, with `q_MT` bounding only Merkle-channel queries
  (`bcsMTCost`); Fiat–Shamir queries are unbounded.
* **External HVZK simulator:** `unindexed_bcs_rom_hvzk_lift` and `unindexed_bcs_rom_hvzk_adv_le`
  take an `ε_hvzk`-HVZK simulator `simView` for the opened transcript `mkUnindexedView` as a
  hypothesis; constructing the concrete Ligero IOP HVZK simulator itself is separate (#643).
* **Equal-column support:** no distinctness assumption is placed on the witness columns `V` or
  masks `m0`; inter-column separation comes solely from uniform nonces and fixed-width length
  separation (`UnindexedLeafCodec.encProdNode_ne`, `UnindexedLeafCodec.pub_len_ne`).
* **Source correspondence:** original explicit-constant supporting bounds motivated by
  [ChiesaYogev2024] (Version 1.2, Sections 18.6 and 26.2, printed pp. 211-217, 297-301 /
  PDF pp. 227-233, 313-317), [BenSassonChiesaSpooner2016], and
  [AmesHazayIshaiVenkitasubramaniam2017] (locators not verified for the latter two).

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.UnindexedView`, `mkUnindexedView`: opened interactive transcript
  view of the composed `(μ + 3)`-round IOP.
* `Cslib.Crypto.Protocols.Ligero.unindexedQuerySet`, `unindexedColAtQuerySet`: distinct queried
  Round-0 column indices and column lookup over the opened set.
* `Cslib.Crypto.Protocols.Ligero.unindexedLvl0`, `unindexedViewPubSym`, `unindexedOpeningsProg`,
  `buildUnindexedProofProg`: padded Round-0 leaf-digest level, round-`j ≠ 0` public-symbol lookup,
  and Merkle-only proof builder from pre-sampled Round-0 leaf digests, opened nonces, and an
  `UnindexedView`.
* `Cslib.Crypto.Protocols.Ligero.UnindexedBcsDist`, `unindexedRunFromView`, `unindexedProveGame`,
  `unindexedOverlayAtChal`: post-proof-adaptive distinguisher, witness-free simulated continuation,
  real `bcsProveROM` game, and per-challenge hidden-overlay hybrid.

## Main results

* `Cslib.Crypto.Protocols.Ligero.unindexed_fixed_inj_nonce_eq_overlay`: exact equivalence between
  `bcsProveROM` and the pre-sampled-FS hidden-overlay hybrid on injective nonces.
* `Cslib.Crypto.Protocols.Ligero.unindexed_overlay_step_closeTo_of_card`: per-challenge overlay
  removal bound `q_MT * (n - t') / 2 ^ nonceBits`.
* `Cslib.Crypto.Protocols.Ligero.unindexed_bcsProve_closeTo_view`: full single-proof reduction to
  `unindexedRunFromView` with error `n.choose 2 / 2 ^ nonceBits + q_MT * n / 2 ^ nonceBits`.
* `Cslib.Crypto.Protocols.Ligero.unindexed_bcs_rom_hvzk_lift`, `unindexed_bcs_rom_hvzk_adv_le`:
  classical-ROM HVZK lift in `CloseTo` and real-valued distinguishing advantage.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 18, Section 18.6 (Lemmas 18.6.1 and 18.6.3, Constructions
  18.6.4-18.6.5, printed pp. 211-217 / PDF pp. 227-233) and Chapter 26, Section 26.2
  (Theorem 26.2.1 and Construction 26.2.2, printed pp. 297-301 / PDF pp. 313-317).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Cslib.Probability Cslib.Probability.PMF Cslib.OracleComp Cslib.RandomOracle
open scoped ENNReal BigOperators

/-! ### Opened view, proof builder, and ROM experiments -/

section OverlayHvzkLift

/-- Opened interactive transcript view of the composed `(μ + 3)`-round IOP. -/
structure UnindexedView (F : Type) (μ dSc m n rRep t : ℕ) where
  /-- Sumcheck univariate round-polynomial coefficient vectors. -/
  scPolys : Fin μ → Fin (dSc + 1) → F
  /-- Round-`(μ + 2)` Ligero response symbol. -/
  resp : LigeroRespSym F n rRep
  /-- The `t` opened Round-0 Ligero column symbols. -/
  cols : Fin t → LigeroColSym F m rRep

/-- Set of distinct Round-0 column indices queried by `qIdx : Fin t → Fin n`. -/
@[expose] def unindexedQuerySet {t n : ℕ} (qIdx : Fin t → Fin n) : Finset (Fin n) :=
  Finset.univ.image qIdx

/-- Every queried index `qIdx q` belongs to `unindexedQuerySet qIdx`. -/
theorem mem_unindexedQuerySet {t n : ℕ} (qIdx : Fin t → Fin n) (q : Fin t) :
    qIdx q ∈ unindexedQuerySet qIdx :=
  Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩

/-- Honest opened transcript view produced by `(V, m0)` at challenge vector `chals`. -/
@[expose] noncomputable def mkUnindexedView {F : Type} [Field F]
    {μ dSc m nLin nQuad w n k rRep t : ℕ} {α : Fin n → F}
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) :
    UnindexedView F μ dSc m n rRep t :=
  let ρ : Fin μ → F := fun i => (chals ⟨i.val + 1, by omega⟩).scChal
  { scPolys := fun i => Polynomial.toFn (dSc + 1)
      (Cslib.Interactive.Sumcheck.roundPoly (x.scPoly V) (fun j : Fin i.val => ρ ⟨j.val, by omega⟩))
    resp := ligeroHonestResp (x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V)))
      V m0 (chals ⟨μ + 1, by omega⟩).ligRep
    cols := fun q => ligeroHonestCol m0 V ((chals ⟨μ + 2, by omega⟩).colQuery q) }

variable {F : Type} {μ dSc m nLin nQuad w n k d rRep t nonceBits σ : ℕ} {α : Fin n → F}

/-- Compute all `μ + 1 + t` un-indexed Merkle openings from `lvl0`, `tr`, `qIdx`, and `openNu`. -/
@[expose] def unindexedOpeningsProg (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ)
    (d : ℕ) (lvl0 : List (List Bool)) (tr : UnindexedView F μ dSc m n rRep t)
    (qIdx : Fin t → Fin n) (openNu : ↥(unindexedQuerySet qIdx) → BitString nonceBits) :
    OracleComp MerkleHashSpec
      (List (MerkleOpening (UnindexedSaltedSym F dSc m n rRep nonceBits))) := do
  let opSc ← (List.finRange μ).mapM fun i : Fin μ => do
    let s := ComposedOracleSym.scPolySym (tr.scPolys i)
    let p ← merklePathProg (oracleLeaves (encUnindexedSym codec) d (fun _ => .pubSym s)) 0
    pure (⟨.pubSym s, p⟩ : MerkleOpening (UnindexedSaltedSym F dSc m n rRep nonceBits))
  let sResp : ComposedOracleSym F dSc m n rRep := .respSym tr.resp
  let pResp ← merklePathProg (oracleLeaves (encUnindexedSym codec) d (fun _ => .pubSym sResp)) 0
  let opCol ← (List.finRange t).mapM fun q : Fin t => do
    let (_, _, path) ← merklePathLoopProg d (lvl0, (qIdx q).val, [])
    pure (⟨.leafCol (openNu ⟨qIdx q, mem_unindexedQuerySet qIdx q⟩) (tr.cols q), path⟩ :
      MerkleOpening (UnindexedSaltedSym F dSc m n rRep nonceBits))
  pure (opSc ++ [⟨.pubSym (.respSym tr.resp), pResp⟩] ++ opCol)

/-- Padded Round-0 leaf-digest level of length `2 ^ d` from `n` column digests and a padding
digest. -/
@[expose] def unindexedLvl0 (colH : Fin n → List Bool) (padH : List Bool) (d : ℕ) :
    List (List Bool) :=
  List.ofFn fun idx : Fin (2 ^ d) => if h : idx.val < n then colH ⟨idx.val, h⟩ else padH

/-- Public oracle symbol for round `j ≠ 0` of the composed IOP, read from an `UnindexedView`. -/
@[expose] def unindexedViewPubSym (tr : UnindexedView F μ dSc m n rRep t)
    (j : Fin (μ + 3)) (h0 : j.val ≠ 0) : ComposedOracleSym F dSc m n rRep :=
  if hsc : j.val ≤ μ then .scPolySym (tr.scPolys ⟨j.val - 1, by omega⟩)
  else if j.val = μ + 1 then .syncSym else .respSym tr.resp

/-- Build a full un-indexed `BCSProof` from Round-0 leaf digests, opened nonces, and `tr`. -/
@[expose] def buildUnindexedProofProg (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ)
    (d : ℕ) (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (tr : UnindexedView F μ dSc m n rRep t) (colH : Fin n → List Bool)
    (openNu : ↥(unindexedQuerySet (chals ⟨μ + 2, by omega⟩).colQuery) → BitString nonceBits) :
    OracleComp MerkleHashSpec
      (BCSProof (μ + 3) (UnindexedSaltedSym F dSc m n rRep nonceBits)) := do
  let padH ← OracleComp.query (encUnindexedSym codec (.pubSym .syncSym))
  let lvl0 := unindexedLvl0 colH padH d
  let roots ← bcsRootsLoop (r := μ + 3) (fun j _ =>
    if h0 : j.val = 0 then merkleRootFromLvlProg d lvl0
    else merkleRootProg (oracleLeaves (encUnindexedSym codec) d
      (fun _ => .pubSym (unindexedViewPubSym tr j h0))))
    (μ + 3) le_rfl chals
  let ops ← unindexedOpeningsProg codec d lvl0 tr (chals ⟨μ + 2, by omega⟩).colQuery openNu
  pure { roots := roots, openings := ops }

/-- Column symbol at `s ∈ unindexedQuerySet qIdx` extracted from `cols : Fin t → LigeroColSym`. -/
@[expose] noncomputable def unindexedColAtQuerySet (qIdx : Fin t → Fin n)
    (cols : Fin t → LigeroColSym F m rRep) (s : ↥(unindexedQuerySet qIdx)) :
    LigeroColSym F m rRep :=
  cols (Classical.choose (Finset.mem_image.mp s.property))

/-- `unindexedColAtQuerySet` on `fun q => f (qIdx q)` recovers `f s.val`. -/
theorem unindexedColAtQuerySet_comp (qIdx : Fin t → Fin n) (f : Fin n → LigeroColSym F m rRep)
    (s : ↥(unindexedQuerySet qIdx)) :
    unindexedColAtQuerySet qIdx (fun q => f (qIdx q)) s = f s.val :=
  congrArg f (Classical.choose_spec (Finset.mem_image.mp s.property)).2

/-- Single-proof, post-proof-adaptive two-channel BCS ROM distinguisher for
`unindexedSaltedIOP`. -/
abbrev UnindexedBcsDist (F : Type) [Field F] (μ dSc m nLin nQuad w n k rRep t nonceBits : ℕ)
    (α : Fin n → F) : Type :=
  BCSProof (μ + 3) (UnindexedSaltedSym F dSc m n rRep nonceBits) →
    OracleComp (BCSROMSpec (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t)) Bool

/-- Witness-free post-view BCS ROM continuation programming only opened leaf keys and Fiat–Shamir
entries. -/
@[expose] noncomputable def unindexedRunFromView [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (d : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (tr : UnindexedView F μ dSc m n rRep t)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) : PMF Bool := do
  let qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
  let openNu ← PMF.uniformOfFintype (↥(unindexedQuerySet qIdx) → BitString nonceBits)
  let y ← PMF.uniformOfFintype (Fin n → BitString σ)
  let cOpen := idxCache (fun s : ↥(unindexedQuerySet qIdx) =>
      encUnindexedLeaf codec.colEnc (openNu s) (unindexedColAtQuerySet qIdx tr.cols s))
    (fun s => List.ofFn (y s.val))
  let pc ← runWith (answer (fun _ => BitString.uniformList σ))
    (buildUnindexedProofProg codec d chals tr (fun i => List.ofFn (y i)) openNu) cOpen
  (runWith (answer (bcsOracleDist _ _ σ)) (D pc.1)
    (Cache.sum pc.2 (bcsProgramFS x pc.1.roots chals))).map Prod.fst

/-- Real single-proof un-indexed `bcsProveROM` experiment for fixed `(V, m0)` and uniform nonces,
starting from an empty two-channel random-oracle cache. -/
@[expose] noncomputable def unindexedProveGame [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) : PMF Bool := do
  let nonces ← PMF.uniformOfFintype (Fin n → BitString nonceBits)
  (runWith (answer (bcsOracleDist _ _ σ))
    (bcsProveROM (unindexedSaltedIOP (t := t) α hnd m0 nonces)
      (encUnindexedSym codec) x V >>= D) (fun _ => none)).map Prod.fst

/-- Per-challenge hybrid distribution keeping unopened leaf entries as a hidden Merkle-channel
`cacheOverlay`. -/
@[expose] noncomputable def unindexedOverlayAtChal [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (d : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) : PMF Bool := do
  let tr := mkUnindexedView x V m0 chals
  let qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
  let y ← PMF.uniformOfFintype (Fin n → BitString σ)
  let cOpen := idxCache (fun s : ↥(unindexedQuerySet qIdx) =>
      encUnindexedLeaf codec.colEnc (nonces s.val) (unindexedColAtQuerySet qIdx tr.cols s))
    (fun s => List.ofFn (y s.val))
  let ov := idxCache (fun u : {i : Fin n // i ∉ unindexedQuerySet qIdx} =>
      encUnindexedLeaf codec.colEnc (nonces u.val) (ligeroHonestCol m0 V u.val))
    (fun u => List.ofFn (y u.val))
  let pc ← runWith (answer (fun _ => BitString.uniformList σ))
    (buildUnindexedProofProg codec d chals tr (fun i => List.ofFn (y i))
      (fun s => nonces s.val)) cOpen
  (runWith (answer (bcsOracleDist _ _ σ)) (D pc.1)
    (cacheOverlay (Cache.sum pc.2 (bcsProgramFS x pc.1.roots chals))
      (Cache.sum ov (fun _ => none)))).map Prod.fst

/-! ### Length-separation safety and pure-oracle equivalence -/

private theorem lengthSafeMT_buildUnindexedProof
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ)
    (d : ℕ) (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (tr : UnindexedView F μ dSc m n rRep t) (colH : Fin n → List Bool)
    (hcolLen : ∀ i, (colH i).length = σ)
    (openNu : ↥(unindexedQuerySet (chals ⟨μ + 2, by omega⟩).colQuery) → BitString nonceBits) :
    LengthSafeMT σ codec.leafLen (buildUnindexedProofProg codec d chals tr colH openNu)
      (fun _ => True) := by
  dsimp only [buildUnindexedProofProg, unindexedOpeningsProg]
  have hsep : codec.leafLen ≠ 3 * σ + 1 := codec.encProdNode_ne
  refine lengthSafeMT_bind (lengthSafeMT_query (encUnindexedSym_pub_len_ne codec .syncSym))
    fun padH hpad => ?_
  have hlvl : ∀ z ∈ unindexedLvl0 colH padH d, z.length = σ := fun z hz => by
    rcases List.mem_ofFn.mp hz with ⟨idx, rfl⟩
    by_cases h : idx.val < n <;> simp only [h, ↓reduceDIte, hcolLen, hpad]
  refine lengthSafeMT_bind (lengthSafeMT_bcsRootsLoop _ (fun j _ => by
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte]; exact lengthSafeMT_merkleRootFromLvlProg hsep d hlvl
    · simp only [h0, ↓reduceDIte]
      exact lengthSafeMT_merkleRootProg hsep _ _ (fun _ => encUnindexedSym_pub_len_ne codec _))
    _ _ _) fun _ _ => lengthSafeMT_bind (p₁ := fun _ => True) ?_ fun _ _ =>
      lengthSafeMT_pure trivial
  refine lengthSafeMT_bind (lengthSafeMT_mapM (p := fun _ => True) _ fun _ _ =>
    lengthSafeMT_bind (lengthSafeMT_merklePathProg hsep _ _
      (fun _ => encUnindexedSym_pub_len_ne codec _) 0) fun _ _ => lengthSafeMT_pure trivial)
    fun _ _ => lengthSafeMT_bind (lengthSafeMT_merklePathProg hsep _ _
      (fun _ => encUnindexedSym_pub_len_ne codec _) 0) fun _ _ =>
    lengthSafeMT_bind (lengthSafeMT_mapM (p := fun _ => True) _ fun _ _ =>
      lengthSafeMT_bind (lengthSafeMT_merklePathLoopProg hsep d _ hlvl) fun _ _ =>
        lengthSafeMT_pure trivial) fun _ _ => lengthSafeMT_pure trivial

private theorem composed_proveRound_eq_viewPubSym [Field F] [DecidableEq F]
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (V : Fin m → Fin n → F) (m0 : LigeroBlinding F n rRep)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (j : Fin (μ + 3)) (h0 : j.val ≠ 0) :
    (composedSumcheckLigeroIOP (t := t) α hnd m0).proveRound j x V
        (prefixChallenges chals j) =
      fun _ => unindexedViewPubSym (mkUnindexedView x V m0 chals) j h0 := by
  funext idx
  rcases j with ⟨s, hs⟩
  dsimp only [composedSumcheckLigeroIOP, prefixChallenges, unindexedViewPubSym,
    mkUnindexedView] at h0 ⊢
  by_cases hsc : s ≤ μ
  · simp only [h0, hsc, ↓reduceDIte]
  · by_cases hsy : s = μ + 1
    · subst hsy; simp only [Nat.succ_ne_zero, Nat.not_succ_le_self, ↓reduceDIte, ↓reduceIte]
    · simp only [h0, hsc, hsy, ↓reduceDIte, ↓reduceIte]

private noncomputable def honestRoundRoot [Field F] [DecidableEq F]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep) (lvl0 : List (List Bool))
    (j : Fin (μ + 3)) (prev : Fin j.val → ComposedChal F m nLin nQuad n rRep t) :
    OracleComp MerkleHashSpec (List Bool) :=
  if j.val = 0 then merkleRootFromLvlProg d lvl0
  else merkleRootProg (oracleLeaves (encUnindexedSym codec) d (fun idx => .pubSym
    ((composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin) (nQuad := nQuad)
      (w := w) (k := k) (rRep := rRep) (t := t) α hnd m0).proveRound j x V prev idx)))

private noncomputable def bcsProveUnindexedExposed [Field F] [DecidableEq F]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits) :
    OracleComp (BCSROMSpec (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t))
      (BCSProof (μ + 3) (UnindexedSaltedSym F dSc m n rRep nonceBits)) := do
  let colH ← liftLeft (OracleComp.pi fun i : Fin n =>
    OracleComp.query (spec := MerkleHashSpec)
      (encUnindexedLeaf codec.colEnc (nonces i) (ligeroHonestCol m0 V i)))
  let padH ← liftLeft (OracleComp.query (encUnindexedSym codec (.pubSym .syncSym)))
  let lvl0 := unindexedLvl0 colH padH d
  let rc ← bcsFsLoop x (honestRoundRoot codec hnd x V m0 lvl0) (μ + 3) le_rfl
  let tr := mkUnindexedView x V m0 rc.2
  let ops ← liftLeft (unindexedOpeningsProg codec d lvl0 tr
    (rc.2 ⟨μ + 2, by omega⟩).colQuery (fun s => nonces s.val))
  pure { roots := rc.1, openings := ops }

private theorem unindexedLvl0_eq_leafLevel [Field F] [DecidableEq F]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hTree : List Bool → List Bool)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (V : Fin m → Fin n → F) (m0 : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits) :
    unindexedLvl0
        (fun i => hTree (encUnindexedLeaf codec.colEnc (nonces i) (ligeroHonestCol m0 V i)))
        (hTree (encUnindexedSym codec (.pubSym .syncSym))) d =
      merkleLeafLevel (fun _ => hTree) [] (oracleLeaves (encUnindexedSym codec) d
        ((unindexedSaltedIOP (t := t) α hnd m0 nonces).proveRound
          ⟨0, by omega⟩ x V Fin.elim0)) := by
  dsimp only [unindexedLvl0, merkleLeafLevel]
  rw [clog_length_oracleLeaves]
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_range])
    fun idx h1 _ => ?_
  have hlt : idx < 2 ^ d := by rwa [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [show (oracleLeaves (encUnindexedSym codec) d _).getD idx [] = _ from
    getD_oracleLeaves (encUnindexedSym codec) d _ ⟨idx, hlt⟩]
  dsimp only [unindexedSaltedIOP]
  by_cases hn : idx < n <;> simp only [↓reduceIte, hn, ↓reduceDIte, encUnindexedSym]

private theorem evalPure_honestRoundRoot [Field F] [DecidableEq F]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hTree : List Bool → List Bool)
    (f : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ComposedChal F m nLin nQuad n rRep t)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (V : Fin m → Fin n → F) (m0 : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits)
    (j : Fin (μ + 3)) :
    let iop := unindexedSaltedIOP (t := t) α hnd m0 nonces
    let lvl0 := merkleLeafLevel (fun _ => hTree) [] (oracleLeaves (encUnindexedSym codec) d
      (iop.proveRound ⟨0, by omega⟩ x V Fin.elim0))
    let hRts := bcsHonestRoots iop (fun _ => hTree) [] (encUnindexedSym codec) (chainedFS f) x V
    evalPure hTree (honestRoundRoot codec hnd x V m0 lvl0 j
        (prefixChallenges (bcsChallenge (chainedFS f) x hRts) j)) = hRts j := by
  intro iop lvl0 hRts
  dsimp only [honestRoundRoot, hRts, bcsHonestRoots]
  rw [congrFun (bcsHonestTables_eq_iopProverOracles iop (fun _ => hTree) []
    (encUnindexedSym codec) (chainedFS f) x V) j]
  rcases j with ⟨s, hs⟩
  by_cases h0 : s = 0
  · subst h0
    simp only [↓reduceIte, evalPure_merkleRootFromLvlProg, merkleRoot, merkleLevel,
      clog_length_oracleLeaves, iopProverOracles, lvl0]
    rw [show prefixChallenges _ ⟨0, hs⟩ = Fin.elim0 from Subsingleton.elim _ _]
  · simp only [h0, ↓reduceIte, evalPure_merkleRootProg, iopProverOracles, iop, unindexedSaltedIOP,
      bcsHonestChallenges]

private theorem evalPure_bcsProveUnindexedExposed [Field F] [DecidableEq F]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hTree : List Bool → List Bool)
    (f : BCSFSQuery (ComposedStmt F μ dSc m nLin nQuad w n k α)
      (ComposedChal F m nLin nQuad n rRep t) → ComposedChal F m nLin nQuad n rRep t)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (V : Fin m → Fin n → F) (m0 : LigeroBlinding F n rRep) (nonces : Fin n → BitString nonceBits) :
    evalPure (bcsOracle hTree f) (bcsProveUnindexedExposed codec hnd x V m0 nonces) =
      evalPure (bcsOracle hTree f) (bcsProveROM
        (unindexedSaltedIOP (t := t) α hnd m0 nonces) (encUnindexedSym codec) x V) := by
  rw [evalPure_bcsProveROM]
  set iop := unindexedSaltedIOP (t := t) α hnd m0 nonces
  set hRts := bcsHonestRoots iop (fun _ => hTree) [] (encUnindexedSym codec) (chainedFS f) x V
  set hCs := bcsHonestChallenges iop (fun _ => hTree) [] (encUnindexedSym codec) (chainedFS f) x V
  have htabs := bcsHonestTables_eq_iopProverOracles iop (fun _ => hTree) []
    (encUnindexedSym codec) (chainedFS f) x V
  have htab_ne (j : Fin (μ + 3)) (h0 : j.val ≠ 0) :
      bcsHonestTables iop (fun _ => hTree) [] (encUnindexedSym codec) (chainedFS f) x V j =
        fun _ => .pubSym (unindexedViewPubSym (mkUnindexedView x V m0 hCs) j h0) := by
    rw [htabs]; dsimp only [iopProverOracles, iop, unindexedSaltedIOP]
    simp only [h0, ↓reduceIte]
    exact funext fun idx => congrArg UnindexedSaltedSym.pubSym
      (congrFun (composed_proveRound_eq_viewPubSym hnd x V m0 hCs j h0) idx)
  have htab0 : bcsHonestTables iop (fun _ => hTree) [] (encUnindexedSym codec) (chainedFS f) x V
      ⟨0, by omega⟩ = iop.proveRound ⟨0, by omega⟩ x V Fin.elim0 := by
    rw [htabs]; exact congrArg (iop.proveRound ⟨0, by omega⟩ x V) (Subsingleton.elim _ _)
  rcases evalPure_bcsFsLoop_eq hTree f x _ hRts
    (evalPure_honestRoundRoot codec hTree f hnd x V m0 nonces) (μ + 3) le_rfl with ⟨hr, hc, _⟩
  have hloop : evalPure (bcsOracle hTree f) (bcsFsLoop x (honestRoundRoot codec hnd x V m0
      (merkleLeafLevel (fun _ => hTree) [] (oracleLeaves (encUnindexedSym codec) d
        (iop.proveRound ⟨0, by omega⟩ x V Fin.elim0)))) (μ + 3) le_rfl) = (hRts, hCs) :=
    Prod.ext (funext hr) (funext hc)
  dsimp only [bcsProveUnindexedExposed, unindexedOpeningsProg, bcsProve, bcsHonestOpenings]
  simp only [evalPure_bind, evalPure_liftLeft, evalPure_pi, evalPure_query, evalPure_pure]
  rw [unindexedLvl0_eq_leafLevel (t := t) codec hTree hnd x V m0 nonces, hloop]
  simp only [evalPure_mapM, evalPure_bind, evalPure_merklePathProg, evalPure_merklePathLoopProg,
    evalPure_pure]
  refine congrArg (BCSProof.mk hRts) ?_
  change _ = (List.ofFn (fun i : Fin μ => ((⟨i.val + 1, by omega⟩ : Fin (μ + 3)),
        (0 : Fin (2 ^ d)))) ++
    [((⟨μ + 2, by omega⟩ : Fin (μ + 3)), (0 : Fin (2 ^ d)))] ++
    List.ofFn (fun q : Fin t => ((⟨0, by omega⟩ : Fin (μ + 3)),
      (⟨((hCs ⟨μ + 2, by omega⟩).colQuery q).val,
        lt_of_lt_of_le ((hCs ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩ : Fin (2 ^ d))))).map _
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, ← List.ofFn_eq_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) ?_)
    (congrArg List.ofFn (funext fun q => ?_))
  · dsimp only [Function.comp_apply]
    rw [htab_ne ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero _), Fin.val_zero]
    simp only [unindexedViewPubSym, show i.val + 1 ≤ μ by omega, ↓reduceDIte, Nat.add_sub_cancel]
  · rw [htab_ne ⟨μ + 2, by omega⟩ (Nat.succ_ne_zero _), Fin.val_zero]
    simp only [unindexedViewPubSym, show ¬ (μ + 2 ≤ μ) by omega,
      show μ + 2 ≠ μ + 1 by omega, ↓reduceDIte, ↓reduceIte]
  · dsimp only [Function.comp_apply, mkUnindexedView]
    rw [htab0]
    exact congrArg₂ MerkleOpening.mk
      (by simp only [iop, unindexedSaltedIOP, ↓reduceIte,
        ((hCs ⟨μ + 2, by omega⟩).colQuery q).isLt, ↓reduceDIte, Fin.eta])
      (by simp only [merklePath, clog_length_oracleLeaves, iop])

private theorem buildUnindexedProof_cache_split_eq [Field F]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (d : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep) {nonces : Fin n → BitString nonceBits}
    (hkinj : Function.Injective fun i : Fin n =>
      encUnindexedLeaf codec.colEnc (nonces i) (ligeroHonestCol m0 V i))
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) (y : Fin n → BitString σ) :
    let tr := mkUnindexedView x V m0 chals
    let qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
    let cOpen := idxCache (fun s : ↥(unindexedQuerySet qIdx) =>
        encUnindexedLeaf codec.colEnc (nonces s.val) (unindexedColAtQuerySet qIdx tr.cols s))
      (fun s => List.ofFn (y s.val))
    let ov := idxCache (fun u : {i : Fin n // i ∉ unindexedQuerySet qIdx} =>
        encUnindexedLeaf codec.colEnc (nonces u.val) (ligeroHonestCol m0 V u.val))
      (fun u => List.ofFn (y u.val))
    runWith (answer (fun _ => BitString.uniformList σ))
        (buildUnindexedProofProg codec d chals tr (fun i => .ofFn (y i)) (fun s => nonces s.val))
        (idxCache (fun i : Fin n =>
            encUnindexedLeaf codec.colEnc (nonces i) (ligeroHonestCol m0 V i))
          (fun i => List.ofFn (y i))) =
      (runWith (answer (fun _ => BitString.uniformList σ))
        (buildUnindexedProofProg codec d chals tr (fun i => .ofFn (y i)) (fun s => nonces s.val))
        cOpen).map fun p => (p.1, cacheOverlay p.2 ov) := by
  intro tr qIdx cOpen ov
  have hcSplit : idxCache (fun i : Fin n =>
        encUnindexedLeaf codec.colEnc (nonces i) (ligeroHonestCol m0 V i))
      (fun i => List.ofFn (y i)) = cacheOverlay cOpen ov := by
    rw [idxCache_split (unindexedQuerySet qIdx) _ _ hkinj]
    exact congrArg (cacheOverlay · ov) (congrArg (idxCache · _) (funext fun s =>
      congrArg (encUnindexedLeaf codec.colEnc (nonces s.val))
        (unindexedColAtQuerySet_comp qIdx (ligeroHonestCol m0 V) s).symm))
  rw [hcSplit]
  exact ((lengthSafeMT_buildUnindexedProof codec d chals tr (fun i => List.ofFn (y i))
    (fun _ => List.length_ofFn) (fun s => nonces s.val)) cOpen
    (fun _ _ hv => by obtain ⟨_, _, rfl⟩ := idxCache_eq_some hv; exact List.length_ofFn)).1 ov
    (fun _ hq => by
      obtain ⟨_, hv⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨_, rfl, _⟩ := idxCache_eq_some hv
      exact encUnindexedLeaf_length codec.colEnc _ _)

/-! ### Overlay reduction and classical-ROM HVZK lift -/

/-- For any injective nonce vector, `bcsProveROM` on `unindexedSaltedIOP` from an empty cache equals
the pre-sampled-FS hidden-overlay hybrid `unindexedOverlayAtChal` exactly (by lazy-RO extensionality
and `LengthSafeMT` length separation). -/
theorem unindexed_fixed_inj_nonce_eq_overlay [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep) {nonces : Fin n → BitString nonceBits}
    (hnu : Function.Injective nonces)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) :
    (runWith (answer (bcsOracleDist _ _ σ))
        (bcsProveROM (unindexedSaltedIOP (t := t) α hnd m0 nonces)
          (encUnindexedSym codec) x V >>= D) (fun _ => none)).map Prod.fst =
      (PMF.uniformOfFintype (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)).bind fun chals =>
        unindexedOverlayAtChal codec d x V m0 nonces chals D := by
  rw [OracleComp.map_fst_runWith_answer_eq_of_evalPure (bcsOracleDist _ _ σ)
    (prog₂ := bcsProveUnindexedExposed codec hnd x V m0 nonces >>= D)
    (fun _ => none) (fun _ _ h => by cases h) (fun h _ => by
      have hh : h = bcsOracle (fun q => h (.inl q)) (fun q => h (.inr q)) :=
        funext fun | .inl _ => rfl | .inr _ => rfl
      rw [evalPure_bind, evalPure_bind, hh,
        (evalPure_bcsProveUnindexedExposed codec _ _ hnd x V m0 nonces).symm])]
  have hinit : (fun _ => none : Cache (BCSROMSpec (ComposedStmt F μ dSc m nLin nQuad w n k α)
        (ComposedChal F m nLin nQuad n rRep t))) = Cache.sum (fun _ => none) (fun _ => none) :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have hkinj := encUnindexedLeaf_injective_of_nonce_inj codec.colEnc (ligeroHonestCol m0 V) hnu
  rw [hinit]
  dsimp only [bcsProveUnindexedExposed, unindexedOverlayAtChal]
  simp only [Probability.PMF.monad_bind_eq_bind, runWith_bind, runWith_bcs_liftLeft,
    runWith_pi_query_empty σ n _ hkinj, runWith_bcsFsLoop_presample, runWith_pure, pmf_norm]
  pmf_swap with chals y
  have hsum : ∀ (c' ov : Cache MerkleHashSpec)
        (cFS : Cache (BCSFSSpec (ComposedStmt F μ dSc m nLin nQuad w n k α)
          (ComposedChal F m nLin nQuad n rRep t))),
      cacheOverlay (Cache.sum c' cFS) (Cache.sum ov (fun _ => none)) =
        Cache.sum (cacheOverlay c' ov) cFS :=
    fun _ _ _ => funext fun | .inl _ => rfl | .inr _ => rfl
  simp_rw [hsum]
  refine Eq.trans ?_ ((congrArg (PMF.bind · fun pc =>
      (runWith (answer (bcsOracleDist _ _ σ)) (D pc.1)
        (Cache.sum pc.2 (bcsProgramFS x pc.1.roots chals))).map Prod.fst)
    (buildUnindexedProof_cache_split_eq codec d x V m0 hkinj chals y)).trans
      (PMF.bind_map _ _ _))
  dsimp only [buildUnindexedProofProg]
  simp only [runWith_bind, PMF.bind_bind, runWith_pure, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨padH, _⟩ =>
    congrArg (fun p => (runWith _ p _).bind _) ?_)
  exact bcsRootsLoop_congr chals (fun j => by
    dsimp only [honestRoundRoot]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
    · simp only [h0, ↓reduceIte, ↓reduceDIte,
        composed_proveRound_eq_viewPubSym hnd x V m0 chals j h0]) (μ + 3) le_rfl

/-- Per-challenge unopened-column overlay removal: when `chals` opens at least `t'` distinct
columns (`t' ≤ |unindexedQuerySet qIdx|`), dropping all hidden un-indexed leaf entries shifts any
`q_MT`-query distinguisher by at most `q_MT * (n - t') / 2 ^ nonceBits`. -/
theorem unindexed_overlay_step_closeTo_of_card [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (d : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep) (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    {t' q_MT : ℕ} (ht' : t' ≤ (unindexedQuerySet (chals ⟨μ + 2, by omega⟩).colQuery).card)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α)
    (hMT : ∀ prf, IsCostBounded bcsMTCost (D prf) q_MT) :
    CloseTo
      ((PMF.uniformOfFintype (Fin n → BitString nonceBits)).bind fun nonces =>
        unindexedOverlayAtChal codec d x V m0 nonces chals D)
      (unindexedRunFromView codec d x chals (mkUnindexedView x V m0 chals) D)
      (((q_MT * (n - t') : ℕ) : ℝ≥0∞) / 2 ^ nonceBits) := by
  let S := unindexedQuerySet (chals ⟨μ + 2, by omega⟩).colQuery
  let eSplit := (Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S)
    (fun _ => BitString nonceBits)).symm
  have hsplit : (PMF.uniformOfFintype _).map eSplit =
      PMF.uniformOfFintype (Fin n → BitString nonceBits) := by relabel_uniform eSplit
  rw [← hsplit, PMF.bind_map, ← uniformOfFintype_prod, PMF.bind_bind]
  dsimp only [unindexedOverlayAtChal, unindexedRunFromView, Function.comp_def]
  simp only [Probability.PMF.monad_bind_eq_bind]
  peel_binds openNu
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  have ho : ∀ unopNu (s : ↥S), eSplit (openNu, unopNu) s.val = openNu s := fun _ s => by
    simp only [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, s.property, ↓reduceDIte]
  have hu : ∀ unopNu (u : {i : Fin n // i ∉ S}), eSplit (openNu, unopNu) u.val = unopNu u :=
    fun _ u => by simp only [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, u.property, ↓reduceDIte]
  simp_rw [ho, hu]
  peel_binds y pc
  simpa only [Fintype.card_fin, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    closeTo_runWith_unindexedOverlay_unopened S ht'
      (fun u r => encUnindexedLeaf codec.colEnc r (ligeroHonestCol m0 V u.val))
      (fun _ _ _ h => (encUnindexedLeaf_inj codec.colEnc h).1)
      (fun u => List.ofFn (y u.val)) (hMT pc.1) _

/-- Original explicit-constant reduction from `unindexedProveGame` to the witness-free opened-view
continuation `unindexedRunFromView` (motivated by [ChiesaYogev2024], Version 1.2, Sections 18.6
and 26.2, and [BenSassonChiesaSpooner2016], locator not verified): for every fixed `(V, m0)`
(including constant/equal
columns), single-proof length-separated un-indexed `H(nonce || col)` execution from an empty cache
is within `n.choose 2 / 2 ^ nonceBits + q_MT * n / 2 ^ nonceBits` of `unindexedRunFromView` against
any `q_MT`-query post-proof-adaptive distinguisher. -/
theorem unindexed_bcsProve_closeTo_view [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (m0 : LigeroBlinding F n rRep)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) {q_MT : ℕ}
    (hMT : ∀ prf, IsCostBounded bcsMTCost (D prf) q_MT) :
    CloseTo (unindexedProveGame codec hnd x V m0 D)
      ((PMF.uniformOfFintype (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)).bind fun chals =>
        unindexedRunFromView codec d x chals (mkUnindexedView x V m0 chals) D)
      (((n.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ nonceBits + ((q_MT * n : ℕ) : ℝ≥0∞) / 2 ^ nonceBits) := by
  let hyb : (Fin n → BitString nonceBits) → PMF Bool := fun nonces =>
    (PMF.uniformOfFintype (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)).bind fun chals =>
      unindexedOverlayAtChal codec d x V m0 nonces chals D
  have hcoll : (PMF.uniformOfFintype (Fin n → BitString nonceBits)).toOuterMeasure
      {nu | ¬ Function.Injective nu} ≤ ((n.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ nonceBits := by
    simpa only [Fintype.card_fin, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      toOuterMeasure_not_injective_uniformOfFintype_le (Fin n) (BitString nonceBits)
  have h1 : CloseTo (unindexedProveGame codec hnd x V m0 D)
      ((PMF.uniformOfFintype (Fin n → BitString nonceBits)).bind hyb)
      (((n.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ nonceBits) := by
    dsimp only [unindexedProveGame]
    until_bad {nu | ¬ Function.Injective nu} using hcoll
    intro nu _ hnu
    simp only [Set.mem_ofPred_eq, not_not] at hnu
    exact unindexed_fixed_inj_nonce_eq_overlay codec hnd x V m0 hnu D
  have h2 : CloseTo ((PMF.uniformOfFintype (Fin n → BitString nonceBits)).bind hyb)
      ((PMF.uniformOfFintype (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)).bind fun chals =>
        unindexedRunFromView codec d x chals (mkUnindexedView x V m0 chals) D)
      (((q_MT * n : ℕ) : ℝ≥0∞) / 2 ^ nonceBits) := by
    dsimp only [hyb]; rw [PMF.bind_comm]
    refine CloseTo.bind_right _ fun chals _ => ?_
    simpa only [Nat.sub_zero] using
      unindexed_overlay_step_closeTo_of_card codec d x V m0 chals (Nat.zero_le _) D hMT
  exact h1.trans h2

/-- Generic classical-ROM HVZK lift for un-indexed `H(nonce || col)` BCS proofs (original
explicit-constant bound, motivated by [ChiesaYogev2024], Version 1.2, Sections 18.6 and 26.2, and
[BenSassonChiesaSpooner2016], locator not verified; does not construct `simView`, see #643): any
`ε_hvzk`-HVZK simulator `simView` for
the opened transcript `mkUnindexedView` lifts to a single-proof post-proof-adaptive ROM simulator
within `n.choose 2 / 2 ^ nonceBits + q_MT * n / 2 ^ nonceBits + ε_hvzk`. -/
theorem unindexed_bcs_rom_hvzk_lift [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (μWit : PMF ((Fin m → Fin n → F) × LigeroBlinding F n rRep))
    (simView : (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) →
      PMF (UnindexedView F μ dSc m n rRep t)) {ε_hvzk : ℝ≥0∞}
    (hhvzk : ∀ chals, CloseTo (μWit.map fun vm => mkUnindexedView x vm.1 vm.2 chals)
      (simView chals) ε_hvzk)
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) {q_MT : ℕ}
    (hMT : ∀ prf, IsCostBounded bcsMTCost (D prf) q_MT) :
    CloseTo (μWit.bind fun vm => unindexedProveGame codec hnd x vm.1 vm.2 D)
      ((PMF.uniformOfFintype (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)).bind fun chals =>
        (simView chals).bind fun tr => unindexedRunFromView codec d x chals tr D)
      (((n.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ nonceBits + ((q_MT * n : ℕ) : ℝ≥0∞) / 2 ^ nonceBits +
        ε_hvzk) := by
  have h1 := CloseTo.bind_right μWit fun vm _ =>
    unindexed_bcsProve_closeTo_view codec hnd x vm.1 vm.2 D hMT
  refine h1.trans ?_
  peel_binds chals
  have hmap : (μWit.bind fun vm =>
        unindexedRunFromView codec d x chals (mkUnindexedView x vm.1 vm.2 chals) D) =
      (μWit.map fun vm => mkUnindexedView x vm.1 vm.2 chals).bind
        (fun tr => unindexedRunFromView codec d x chals tr D) := by
    rw [PMF.bind_map]; rfl
  rw [hmap]
  exact (hhvzk chals).bind_left _

/-- Real-valued distinguishing-advantage bound for un-indexed `H(nonce || col)` BCS proofs from an
`ε_hvzk`-HVZK simulator `simView` (`0 ≤ ε_hvzk`; specialize `ε_hvzk = 0` for exact HVZK):
`|Pr[real = true] - Pr[sim = true]| ≤ n.choose 2 / 2 ^ nonceBits + q_MT * n / 2 ^ nonceBits +
ε_hvzk`. -/
theorem unindexed_bcs_rom_hvzk_adv_le [Field F] [DecidableEq F] [Fintype F] [NeZero n]
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (codec : UnindexedLeafCodec F dSc m n rRep nonceBits σ) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (μWit : PMF ((Fin m → Fin n → F) × LigeroBlinding F n rRep))
    (simView : (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) →
      PMF (UnindexedView F μ dSc m n rRep t)) {ε_hvzk : ℝ} (hε : 0 ≤ ε_hvzk)
    (hhvzk : ∀ chals, CloseTo (μWit.map fun vm => mkUnindexedView x vm.1 vm.2 chals)
      (simView chals) (ENNReal.ofReal ε_hvzk))
    (D : UnindexedBcsDist F μ dSc m nLin nQuad w n k rRep t nonceBits α) {q_MT : ℕ}
    (hMT : ∀ prf, IsCostBounded bcsMTCost (D prf) q_MT) :
    |((μWit.bind fun vm => unindexedProveGame codec hnd x vm.1 vm.2 D) true).toReal -
        (((PMF.uniformOfFintype (Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)).bind
          fun chals =>
            (simView chals).bind fun tr => unindexedRunFromView codec d x chals tr D)
          true).toReal| ≤
      ((n.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ nonceBits +
        ((q_MT * n : ℕ) : ℝ) / (2 : ℝ) ^ nonceBits + ε_hvzk := by
  have hcl := unindexed_bcs_rom_hvzk_lift codec hnd x μWit simView hhvzk D hMT
  have heq : ((n.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ nonceBits +
        ((q_MT * n : ℕ) : ℝ≥0∞) / 2 ^ nonceBits + ENNReal.ofReal ε_hvzk =
      ENNReal.ofReal (((n.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ nonceBits +
        ((q_MT * n : ℕ) : ℝ) / (2 : ℝ) ^ nonceBits + ε_hvzk) := by
    rw [ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have habs := (heq ▸ hcl).abs_toReal_sub_le (by positivity) {true}
  rwa [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at habs

end OverlayHvzkLift

/-! ### Inline non-vacuity check over `ZMod 11` -/

section NonVacuity

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev z11Alpha : Fin 2 → ZMod 11 := ![0, 1]

private noncomputable def z11Stmt : ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha where
  scPoly _ := 0
  hScDeg _ _ _ := by simp
  claimedSum := 0
  baseRel _ := True
  derivedLigero _ claim :=
    { A := fun _ _ _ => 0, hA := fun _ _ => Submodule.zero_mem _, b := fun _ => claim
      xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0
      slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
  hBind _ _ _ hRel := ⟨trivial, by simpa [LigeroFullStmt.verTarget] using hRel.2.1 0⟩
  hComplete _ hVrs _ _ _ := ⟨hVrs, fun _ => by simp [LigeroFullStmt.verTarget],
    fun q => Fin.elim0 q⟩

private noncomputable local instance :
    DecidableEq (ComposedStmt (ZMod 11) 1 1 1 1 0 1 2 1 z11Alpha) :=
  Classical.decEq _

-- Non-vacuity check over `ZMod 11` (`n = 2`, `d = 1`, `t = 1`, `nonceBits = 8`, `σ = 16`,
-- `q_MT = 4`) with constant equal witness columns `V = 0`: strictly positive nonce-collision
-- probability bounded by `1 / 256`, `0 < totalRhs < 1`, `unindexed_bcsProve_closeTo_view`, the
-- tighter `t' = 1` per-challenge overlay bound `4 / 256`, and `unindexed_bcs_rom_hvzk_adv_le`.
private example :
    let hnd : (2 : ℕ) ≤ 2 ^ 1 := by decide
    let codec := canonicalUnindexedCodec (ZMod 11) 1 1 2 1 8 16
    let V : Fin 1 → Fin 2 → ZMod 11 := 0
    let m0 : LigeroBlinding (ZMod 11) 2 1 := zeroBlinding (ZMod 11) 2 1
    let collTerm : ℝ≥0∞ := (((2 : ℕ).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 8
    let totalRhs : ℝ≥0∞ := collTerm + ((4 * 2 : ℕ) : ℝ≥0∞) / 2 ^ 8
    let chals0 : Fin 4 → ComposedChal (ZMod 11) 1 1 0 2 1 1 :=
      fun _ => ⟨0, fun _ => ⟨0, 0, Fin.elim0⟩, fun _ => 0⟩
    let μWit : PMF ((Fin 1 → Fin 2 → ZMod 11) × LigeroBlinding (ZMod 11) 2 1) := PMF.pure (V, m0)
    let simView : (Fin 4 → ComposedChal (ZMod 11) 1 1 0 2 1 1) →
        PMF (UnindexedView (ZMod 11) 1 1 1 2 1 1) :=
      fun chals => PMF.pure (mkUnindexedView z11Stmt V m0 chals)
    composedRel z11Stmt V ∧
      0 < (PMF.uniformOfFintype (Fin 2 → BitString 8)).toOuterMeasure
        {nu | ¬ Function.Injective nu} ∧
      (PMF.uniformOfFintype (Fin 2 → BitString 8)).toOuterMeasure
        {nu | ¬ Function.Injective nu} ≤ collTerm ∧
      0 < totalRhs ∧ totalRhs < 1 ∧
      (∀ D : UnindexedBcsDist (ZMod 11) 1 1 1 1 0 1 2 1 1 1 8 z11Alpha,
        (∀ prf, IsCostBounded bcsMTCost (D prf) 4) →
        CloseTo (unindexedProveGame codec hnd z11Stmt V m0 D)
          ((PMF.uniformOfFintype _).bind fun chals =>
            unindexedRunFromView codec 1 z11Stmt chals (mkUnindexedView z11Stmt V m0 chals) D)
          totalRhs ∧
        CloseTo
          ((PMF.uniformOfFintype (Fin 2 → BitString 8)).bind fun nonces =>
            unindexedOverlayAtChal codec 1 z11Stmt V m0 nonces chals0 D)
          (unindexedRunFromView codec 1 z11Stmt chals0 (mkUnindexedView z11Stmt V m0 chals0) D)
          (((4 * (2 - 1) : ℕ) : ℝ≥0∞) / 2 ^ 8) ∧
        |((μWit.bind fun vm => unindexedProveGame codec hnd z11Stmt vm.1 vm.2 D) true).toReal -
            (((PMF.uniformOfFintype _).bind fun chals =>
              (simView chals).bind fun tr => unindexedRunFromView codec 1 z11Stmt chals tr D)
              true).toReal| ≤
          (((2 : ℕ).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ 8 + ((4 * 2 : ℕ) : ℝ) / (2 : ℝ) ^ 8 + 0) := by
  intro hnd codec V m0 collTerm totalRhs chals0 μWit simView
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  have hrel : composedRel z11Stmt V :=
    ⟨fun _ => Submodule.zero_mem _, by simp [z11Stmt, Cslib.Interactive.Sumcheck.partialSum],
      trivial⟩
  have hpos : 0 < (PMF.uniformOfFintype (Fin 2 → BitString 8)).toOuterMeasure
      {nu | ¬ Function.Injective nu} :=
    toOuterMeasure_not_injective_uniformOfFintype_pos (Fin 2) (BitString 8) (by simp)
  have hcoll : (PMF.uniformOfFintype (Fin 2 → BitString 8)).toOuterMeasure
      {nu | ¬ Function.Injective nu} ≤ collTerm := by
    simpa only [collTerm, Fintype.card_fin, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      toOuterMeasure_not_injective_uniformOfFintype_le (Fin 2) (BitString 8)
  have ht1 : 1 ≤ (unindexedQuerySet (chals0 ⟨1 + 2, by omega⟩).colQuery).card :=
    Finset.one_le_card.mpr ⟨0, mem_unindexedQuerySet _ 0⟩
  refine ⟨hrel, hpos, hcoll, ?_, ?_, fun D hMT => ⟨
    unindexed_bcsProve_closeTo_view codec hnd z11Stmt V m0 D hMT,
    unindexed_overlay_step_closeTo_of_card codec 1 z11Stmt V m0 chals0 ht1 D hMT,
    unindexed_bcs_rom_hvzk_adv_le codec hnd z11Stmt μWit simView le_rfl
      (fun chals => by
        simp only [μWit, simView, PMF.pure_map, ENNReal.ofReal_zero]
        exact CloseTo.refl _) D hMT⟩⟩
  · dsimp only [totalRhs, collTerm]
    rw [hc2]
    norm_num
  · dsimp only [totalRhs, collTerm]
    rw [hc2, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    exact ENNReal.div_lt_of_lt_mul (by norm_num)

end NonVacuity

end Cslib.Crypto.Protocols.Ligero
