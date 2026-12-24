/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Plookup.KZG
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.LinearCombination

/-!
# Fiat–Shamir Random-Oracle Compilation for KZG-Compiled Plookup

Original formalization (advancing `#13158` Item 3) compiling the interactive KZG-Plookup protocol
(`CslibFrontier.Crypto.Protocols.Plookup.KZG`, motivated by [GabizonWilliamson2020],
[KateZaveruchaGoldberg2010], and [FiatShamir1986]) into a non-interactive argument in the lazy
list-memoized random-oracle model:

1. **Domain-separated sequential transcript derivation (`FSPlookupPubInput`, `fsPlookupPubInput`,
   `FSPlookupQuery`, `FSPlookupProof`, `fsPlookupKZGVerifyROM`, `fsPlookupKZGProveROM`)**:
   binds the full public instance `pub = fsPlookupPubInput srs d ω commT` (encoded group
   descriptor, SRS degree bound and encoded powers, subgroup parameters `(d, ω)`, and table
   commitment `commT`) together with the prover's commitments
   `c₁ = (commF, commH₁, commH₂)`, `c₂ = commZ`, `c₃ = commQ`, deriving challenges
   `(β, γ) ← H(.round1 pub c₁)`, `v ← H(.round2 pub c₁ β γ c₂).1`, and
   `ζ ← H(.round3 pub c₁ β γ c₂ v c₃).1` sequentially. `fsPlookupKZGVerifyROM` rejects immediately
   whenever `¬ (d + 1 ≤ tSrs)`.
2. **Completeness (`fsPlookupKZG_complete_rom_of_polyIdentity_of_cache`,
   `fsPlookupKZG_complete_rom_of_polyIdentity_advantage_le`,
   `fsPlookupKZG_complete_rom_of_cache`, `fsPlookupKZG_complete_rom_advantage_le`)**:
   proves zero-error completeness conditioned on nonzero round-1 grand-product denominators and
   statistical completeness in `Game.advantage` against `PMF.pure true` within
   `(2 * (d + 1) + 1) / q` from the empty RO cache, both for an explicit merged vector `s`
   satisfying `plookupLHS f t = plookupRHS s` and with a single `τ`-independent `s` quantified
   outside `∀ τ`.
3. **`Q`-query algebraic / known-polynomial ROM soundness (`DegBoundPoly`, `FSPlookupAlgQuery`,
   `FSPlookupAlgProof`, `FSPlookupAlgRecord`, `fsPlookupAlgHandler`,
   `fsPlookupAlgHandler_strip_eq_memoize`, `extractProofCommitCollision`,
   `extractProofTrapdoorAnnihilator`, `exists_kzgCommit_collision_of_hasProofCommitCollision`,
   `exists_trapdoor_annihilator_of_hasProofCommitCollision`, `fsPlookupKZGEscapeGame_advantage_le`,
   `fsPlookupKZGCheatGame_advantage_le`)**:
   models a `Q`-query algebraic ROM prover whose RO queries and output proofs carry polynomials
   structurally degree-bounded by `≤ tSrs` (`DegBoundPoly tSrs F`), stripped down to KZG commitments
   `kzgCommit srs` before memoized lookup (identical in output and commitment-cache law to
   commitment-keyed `memoize`). Because degree `≤ tSrs` is enforced on every query, any
   `HasProofCommitCollision` makes the explicit `τ`-free extractor `extractProofCommitCollision`
   return two distinct degree-`≤ tSrs` polynomials with equal KZG commitments, and makes
   `extractProofTrapdoorAnnihilator` return a nonzero degree-`≤ tSrs` polynomial annihilating the
   SRS trapdoor `τ`.
   Proves that for every `Q`-query prover, the non-interactive soundness escape probability
   (accepting an invalid lookup without extracting a shifted trapdoor via `plookupKZGExtract` or
   witnessing a degree-`≤ tSrs` KZG commitment collision) is at most
   `(Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q` in canonical `Game.advantage` (`ℝ≥0`), and
   decomposes total cheating advantage into this ROM escape bound plus the
   trapdoor-extraction-or-commitment-collision advantage.
4. **Checked uncommitted-challenge soundness-failure witness (`UncommittedFSPlookupQuery`,
   `UncommittedFSChallenges`, `uncommittedFSPlookupKZGChalROM`, `uncommittedFSForgeProver`,
   `uncommittedFSPlookupKZG_forge_advantage_eq_one`)**:
   when all prover commitments `(c₁, c₂, c₃)` are omitted from the transcript deriving
   `(β, γ, v, ζ)` while retaining `commT` (static / uncommitted challenges, not
   Bernhard-Pereira-Warinschi weak Fiat-Shamir which omits the public statement), constructs an
   explicit 3-query degree-`≤ 1` forging prover that passes all 10 honest KZG openings and
   `plookupCheckEq` on an out-of-table witness while `plookupKZGExtract` returns `none`, giving
   exact `Game.advantage = 1` in `uncommittedFSPlookupKZGCheatGame`.

## Scope

* This module is a fixed-instance algebraic / known-polynomial `Q`-query lazy-ROM compilation step
  toward `#13158` Item 3; it does not prove a uniform strict-PPT `q`-SDH reduction (even for
  algebraic provers). See `CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.Soundness` for the
  word-level uniform strict-PPT AGM + ROM reduction to `BonehBoyenSig.QSDHHard`.
* `FSPlookupQuery` binds the full public instance `fsPlookupPubInput srs d ω commT` (covering
  `desc`, `tSrs`, `srs`, `d`, `ω`, and `commT`), and `fsPlookupKZGVerifyROM` checks `d + 1 ≤ tSrs`.
* In `fsPlookupAlgHandler`, queries carry explicit `DegBoundPoly tSrs F` polynomials whose KZG
  commitments serve as the sole memoization lookup key (`fsPlookupAlgHandler_strip_eq_memoize`); a
  query that hits an existing commitment key with a different polynomial triggers
  `HasProofCommitCollision`, on which the explicit `τ`-free extractors
  `extractProofCommitCollision` and `extractProofTrapdoorAnnihilator` output distinct degree-`≤
  tSrs` polynomials with equal KZG commitments and a nonzero degree-`≤ tSrs` polynomial vanishing
  at `τ` (`exists_kzgCommit_collision_of_hasProofCommitCollision`,
  `exists_trapdoor_annihilator_of_hasProofCommitCollision`). When reducing an annihilator to `q`-SDH
  over `ZMod q`, the additional condition `tSrs < q` is needed to exclude universal vanishing
  polynomials such as `X ^ q - X`.
* Part 3 witnesses soundness failure under uncommitted/static challenges (prover commitments
  omitted while retaining `commT`); this is distinct from Bernhard-Pereira-Warinschi weak
  Fiat-Shamir (where prover commitments remain hashed and the public statement is omitted).
* Zero-knowledge blinding and multi-point KZG batching are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.FSPlookupPubInput`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupPubInput`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupQuery`, `Cslib.Crypto.Protocols.Plookup.FSPlookupProof`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGVerifyROM`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGProveROM`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCompleteGame`: instance-bound Fiat-Shamir ROM
  queries, non-interactive proof, verifier, honest prover, and completeness game.
* `Cslib.Crypto.Protocols.Plookup.DegBoundPoly`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupAlgQuery`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupAlgProof`,
  `Cslib.Crypto.Protocols.Plookup.FSPlookupAlgRecord`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupAlgHandler`,
  `Cslib.Crypto.Protocols.Plookup.extractAlgQueryCollision`,
  `Cslib.Crypto.Protocols.Plookup.extractProofCommitCollision`,
  `Cslib.Crypto.Protocols.Plookup.extractProofTrapdoorAnnihilator`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCheatGame`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGEscapeGame`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGExtractOrCollGame`: degree-bounded algebraic
  `Q`-query ROM interface, explicit `τ`-free collision/annihilator extractors, and soundness /
  escape / extraction-or-collision games.
* `Cslib.Crypto.Protocols.Plookup.UncommittedFSPlookupQuery`,
  `Cslib.Crypto.Protocols.Plookup.UncommittedFSChallenges`,
  `Cslib.Crypto.Protocols.Plookup.uncommittedFSPlookupKZGChalROM`,
  `Cslib.Crypto.Protocols.Plookup.uncommittedFSForgeProver`,
  `Cslib.Crypto.Protocols.Plookup.uncommittedFSPlookupKZGCheatGame`: uncommitted/static challenge
  derivation (omitting prover commitments, not BPW12 weak Fiat-Shamir) and explicit forging prover.

## Main results

* `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGVerifyROM_eq_pure_false_of_lt`: immediate rejection
  when `tSrs < d + 1`.
* `Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_of_polyIdentity_of_cache`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_of_polyIdentity_advantage_le`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_of_cache`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZG_complete_rom_advantage_le`: `τ`-independent
  denominator-guarded completeness and statistical `Game.advantage` completeness bounds.
* `Cslib.Crypto.Protocols.Plookup.fsPlookupAlgHandler_strip_eq_memoize`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupAlgRunPMF_cache_valid`,
  `Cslib.Crypto.Protocols.Plookup.exists_kzgCommit_collision_of_hasProofCommitCollision`,
  `Cslib.Crypto.Protocols.Plookup.exists_trapdoor_annihilator_of_hasProofCommitCollision`,
  `Cslib.Crypto.Protocols.Plookup.extractProofCommitCollision_eq_none`:
  commitment-only RO equivalence, cache well-formedness invariant, and explicit `τ`-free
  commitment-collision and trapdoor-annihilator extraction.
* `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGEscapeGame_advantage_le`,
  `Cslib.Crypto.Protocols.Plookup.fsPlookupKZGCheatGame_advantage_le`: concrete `Q`-query
  algebraic ROM Fiat-Shamir soundness bounds in canonical `Game.advantage`.
* `Cslib.Crypto.Protocols.Plookup.uncommittedFSPlookupKZG_forge_advantage_eq_one`: exact
  `Game.advantage = 1` soundness failure (with `plookupKZGExtract = none`) under
  uncommitted/static challenges omitting all prover commitments.

## References

* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986], CRYPTO 1986.
* [A. Gabizon, Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], ASIACRYPT 2010.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.ProbComp
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Domain-Separated Sequential RO Transcript and Non-Interactive Verifier/Prover -/

section CoreFS

/-- Public instance parameters bound into every Fiat-Shamir random-oracle query:
encoded pairing-group descriptor `descWord`, SRS degree bound `tSrs`, encoded SRS powers
`g0PowWords`, `g1TauWord`, `g1PowWords`, subgroup parameter `d`, primitive root `ω`, and
table commitment `commT`. -/
structure FSPlookupPubInput (G₀ F : Type) where
  /-- Encoded pairing-group descriptor `P.G₀.encDesc desc`. -/
  descWord : List Bool
  /-- SRS degree bound `tSrs`. -/
  tSrs : ℕ
  /-- Encoded `G₀` SRS powers `[τ ^ i]₀` for `i ≤ tSrs`. -/
  g0PowWords : List (List Bool)
  /-- Encoded `G₁` trapdoor point `[τ]₁`. -/
  g1TauWord : List Bool
  /-- Encoded `G₁` SRS powers `[τ ^ i]₁` for `i ≤ tSrs`. -/
  g1PowWords : List (List Bool)
  /-- Witness-size parameter `d` (subgroup size `d + 2`). -/
  d : ℕ
  /-- Primitive `(d + 2)`-th root of unity `ω`. -/
  ω : F
  /-- Commitment to the interpolated lookup table `t`. -/
  commT : G₀
  deriving DecidableEq

/-- Domain-separated sequential random-oracle query type for Fiat-Shamir KZG-Plookup:
`round1` hashes `(pub, commF, commH₁, commH₂)` to derive `(β, γ)`;
`round2` chains `(β, γ, commZ)` to derive `v`;
`round3` chains `(v, commQ)` to derive `ζ`. -/
inductive FSPlookupQuery (G₀ F : Type) where
  /-- Round-1 query deriving `(β, γ)` from `(pub, commF, commH₁, commH₂)`. -/
  | round1 (pub : FSPlookupPubInput G₀ F) (commF commH₁ commH₂ : G₀)
  /-- Round-2 query deriving `v` from `(pub, commF, commH₁, commH₂, β, γ, commZ)`. -/
  | round2 (pub : FSPlookupPubInput G₀ F) (commF commH₁ commH₂ : G₀) (β γ : F) (commZ : G₀)
  /-- Round-3 query deriving `ζ` from `(pub, commF, commH₁, commH₂, β, γ, commZ, v, commQ)`. -/
  | round3 (pub : FSPlookupPubInput G₀ F) (commF commH₁ commH₂ : G₀) (β γ : F) (commZ : G₀)
      (v : F) (commQ : G₀)
  deriving DecidableEq

/-- Non-interactive Fiat–Shamir KZG-Plookup proof (5 prover commitments, 10 scalar evaluations, and
10 KZG opening proofs; challenges `(β, γ, v, ζ)` are derived from the RO). -/
structure FSPlookupProof (F G₀ : Type) where
  /-- Commitment to witness polynomial `f`. -/
  commF : G₀
  /-- Commitment to first merged half `h₁`. -/
  commH₁ : G₀
  /-- Commitment to second merged half `h₂`. -/
  commH₂ : G₀
  /-- Commitment to grand-product accumulator `Z`. -/
  commZ : G₀
  /-- Commitment to subgroup quotient `Q`. -/
  commQ : G₀
  /-- Claimed evaluations at `ζ` and `ω * ζ`. -/
  evals : PlookupEvaluations F
  /-- KZG opening proofs for all 10 evaluations. -/
  opens : PlookupOpenings G₀

/-- Random-oracle specification returning uniform field pairs `F × F` for every domain-separated
`FSPlookupQuery G₀ F` (`round1` consumes `(β, γ)`, while `round2` and `round3` consume `.1`). -/
abbrev FSPlookupROSpec (G₀ F : Type) : FSPlookupQuery G₀ F → Type :=
  fun _ => F × F

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Canonical public-instance tag bound into `FSPlookupQuery` from `(srs, d, ω, commT)`. -/
@[expose] def fsPlookupPubInput (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc) :
    FSPlookupPubInput (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) where
  descWord := P.G₀.encDesc desc
  tSrs := tSrs
  g0PowWords := List.ofFn fun i => P.G₀.encode desc (srs.g0Pow i)
  g1TauWord := P.G₁.encode desc srs.g1Tau
  g1PowWords := List.ofFn fun i => P.G₁.encode desc (srs.g1Pow i)
  d := d
  ω := ω
  commT := commT

/-- Non-interactive Fiat-Shamir KZG-Plookup verifier in the random-oracle model: checks
`d + 1 ≤ tSrs`, sequentially derives `(β, γ)`, `v`, and `ζ` from
`(fsPlookupPubInput srs d ω commT, pf)` via domain-separated RO queries, and runs
`plookupKZGVerify`. -/
noncomputable def fsPlookupKZGVerifyROM (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (pf : FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) :
    ProbOracleComp (FSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))) Bool :=
  if decide (d + 1 ≤ tSrs) then do
    let pub := fsPlookupPubInput srs d ω commT
    let bg ← ProbOracleComp.query (.round1 pub pf.commF pf.commH₁ pf.commH₂)
    let vPair ← ProbOracleComp.query
      (.round2 pub pf.commF pf.commH₁ pf.commH₂ bg.1 bg.2 pf.commZ)
    let zPair ← ProbOracleComp.query
      (.round3 pub pf.commF pf.commH₁ pf.commH₂ bg.1 bg.2 pf.commZ vPair.1 pf.commQ)
    let comms : PlookupCommitments (P.G₀.Carrier desc) :=
      ⟨pf.commF, commT, pf.commH₁, pf.commH₂, pf.commZ, pf.commQ⟩
    return plookupKZGVerify srs d ω bg.1 bg.2 vPair.1 zPair.1 comms pf.evals pf.opens
  else
    return false

/-- `fsPlookupKZGVerifyROM` rejects immediately whenever `tSrs < d + 1`. -/
theorem fsPlookupKZGVerifyROM_eq_pure_false_of_lt (srs : KZGSRS P desc tSrs) {d : ℕ}
    (hlt : tSrs < d + 1) (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (pf : FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) :
    fsPlookupKZGVerifyROM srs d ω commT pf = pure false := by
  have hnot : ¬ (d + 1 ≤ tSrs) := Nat.not_le.mpr hlt
  simp [fsPlookupKZGVerifyROM, hnot]

/-- Honest non-interactive Fiat-Shamir KZG-Plookup prover given witness `f`, public table `t`, and
merged sorted vector `s`. -/
noncomputable def fsPlookupKZGProveROM (srs : KZGSRS P desc tSrs) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) :
    ProbOracleComp (FSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (FSPlookupProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) := do
  let fPoly := plookupInterp d ω (Fin.snoc f 0)
  let tPoly := plookupInterp d ω t
  let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
  let commT := kzgCommit srs tPoly
  let pub := fsPlookupPubInput srs d ω commT
  let commF := kzgCommit srs fPoly
  let commH₁ := kzgCommit srs h₁Poly
  let commH₂ := kzgCommit srs h₂Poly
  let bg ← ProbOracleComp.query (.round1 pub commF commH₁ commH₂)
  let zPoly := plookupInterp d ω
    (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2)
  let commZ := kzgCommit srs zPoly
  let vPair ← ProbOracleComp.query (.round2 pub commF commH₁ commH₂ bg.1 bg.2 commZ)
  let qPoly := plookupQuotPoly d ω bg.1 bg.2 vPair.1 fPoly tPoly h₁Poly h₂Poly zPoly
  let commQ := kzgCommit srs qPoly
  let zPair ← ProbOracleComp.query
    (.round3 pub commF commH₁ commH₂ bg.1 bg.2 commZ vPair.1 commQ)
  return {
    commF := commF
    commH₁ := commH₁
    commH₂ := commH₂
    commZ := commZ
    commQ := commQ
    evals := plookupKZGEvals ω zPair.1 fPoly tPoly h₁Poly h₂Poly zPoly qPoly
    opens := plookupKZGOpen srs ω zPair.1 fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  }

/-- Completeness `Game` for non-interactive Fiat–Shamir KZG-Plookup starting from initial RO cache
`cache`: runs `fsPlookupKZGProveROM` followed by `fsPlookupKZGVerifyROM` under lazy memoized
uniform random oracle answers. -/
noncomputable def fsPlookupKZGCompleteGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc))
    (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  (ProbOracleComp.runWith
    (memoize fun _ : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) =>
      PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))
    (do
      let pf ← fsPlookupKZGProveROM srs ω f t s
      fsPlookupKZGVerifyROM srs d ω commT pf) cache).map Prod.fst

private theorem fsPlookup_denBad_measure_le {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (h₁ h₂ : Fin (d + 2) → F) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
        {bg : F × F | ¬ ∀ k : Fin (d + 1), plookupDen h₁ h₂ bg.1 bg.2 k ≠ 0} ≤
      ((2 * (d + 1) + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl (F × F))
    (fun β : F => β ≠ -1) _
    (p_top := (1 : ℝ≥0∞) / Fintype.card F)
    (p_bot := ((2 * (d + 1) : ℕ) : ℝ≥0∞) / Fintype.card F) ?_ ?_).trans ?_
  · simp only [not_not, show {β : F | β = -1} = {-1} from rfl,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div, le_rfl]
  · intro β hβ
    have h1β : 1 + β ≠ 0 := fun h0 => hβ (by linear_combination h0)
    let root (h : Fin (d + 2) → F) (k : Fin (d + 1)) : F :=
      -(h k.castSucc + β * h k.succ) / (1 + β)
    have eq_root {h γ k} (h0 : γ * (1 + β) + h k.castSucc + β * h k.succ = 0) : γ = root h k :=
      (eq_div_iff h1β).mpr (by linear_combination h0)
    let targets : List F :=
      (List.finRange (d + 1)).map (root h₁) ++ (List.finRange (d + 1)).map (root h₂)
    refine (MeasureTheory.measure_mono fun γ hγ => ?_).trans
      ((PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets).trans_eq
        (by simp [targets, two_mul, div_eq_mul_inv]))
    rcases not_forall.mp hγ with ⟨k, hk⟩
    rcases mul_eq_zero.mp (not_not.mp hk) with h1 | h2
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, (eq_root h1).symm⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, (eq_root h2).symm⟩)
  · simp only [← ENNReal.add_div, add_comm (1 : ℝ≥0∞), Nat.cast_add, Nat.cast_one, le_rfl]

private theorem fsPlookup_prove_verify_eval_of_den {τ : ZMod (P.G₀.order desc)} {d : ℕ}
    (hd1 : d + 1 ≤ tSrs)
    {ω : ZMod (P.G₀.order desc)} {f : Fin (d + 1) → ZMod (P.G₀.order desc)}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : ∀ (β γ v ζ : ZMod (P.G₀.order desc)),
      (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
      let srs := KZGSRS.setup P desc tSrs τ
      let fPoly := plookupInterp d ω (Fin.snoc f 0)
      let tPoly := plookupInterp d ω t
      let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
      let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
      let zPoly := plookupInterp d ω
        (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
      let qPoly := plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly
      plookupKZGVerify srs d ω β γ v ζ
        (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true)
    (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))))
    (hres : ∀ bg,
      let srs := KZGSRS.setup P desc tSrs τ
      let pub := fsPlookupPubInput srs d ω (kzgCommit srs (plookupInterp d ω t))
      let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) :=
        .round1 pub
          (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
      cache.lookup q1 = some bg →
      ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0)
    (hmiss :
      let srs := KZGSRS.setup P desc tSrs τ
      let pub := fsPlookupPubInput srs d ω (kzgCommit srs (plookupInterp d ω t))
      let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) :=
        .round1 pub
          (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
      cache.lookup q1 ≠ none) :
    fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s cache = PMF.pure true := by
  let srs := KZGSRS.setup P desc tSrs τ
  let pub := fsPlookupPubInput srs d ω (kzgCommit srs (plookupInterp d ω t))
  let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) :=
    .round1 pub
      (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
  obtain ⟨bg, hlu1⟩ := Option.ne_none_iff_exists'.mp hmiss
  have hden := hres bg hlu1
  rw [fsPlookupKZGCompleteGame, PMF.map_eq_pure_iff]
  rintro ⟨b, cEnd⟩ hrun
  simp only [fsPlookupKZGProveROM, fsPlookupKZGVerifyROM, hd1, decide_true, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hrun
  supp_cases hrun with ⟨⟨pf, cP⟩, hP, hV⟩
  rcases hP with ⟨⟨bg1, c1⟩, hm1, ⟨v1, c2⟩, hm2, ⟨z1, c3⟩, hm3, hpf⟩
  rcases Prod.mk.inj hpf with ⟨rfl, rfl⟩
  rcases hV with ⟨⟨bg2, c4⟩, hm4, ⟨v2, c5⟩, hm5, ⟨z2, c6⟩, hm6, hok⟩
  rcases hok with ⟨rfl, rfl⟩
  dsimp only at hm1 hm2 hm3 hm4 hm5 hm6 ⊢
  rw [memoize_of_some _ _ _ _ hlu1, PMF.monad_pure_eq_pure] at hm1
  supp_cases hm1 with ⟨rfl, rfl⟩
  obtain ⟨hlu2, hpres2, _⟩ := RandomOracle.mem_support_memoize_lookup _ _ hm2
  obtain ⟨hlu3, hpres3, _⟩ := RandomOracle.mem_support_memoize_lookup _ _ hm3
  rw [memoize_of_some _ _ _ _ (hpres3 _ _ (hpres2 _ _ hlu1)), PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm4
  rcases hm4 with ⟨hbg, hc4⟩
  rw [hbg, hc4, memoize_of_some _ _ _ _ (hpres3 _ _ hlu2), PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm5
  rcases hm5 with ⟨hv, hc5⟩
  rw [hbg, hv, hc5, memoize_of_some _ _ _ _ hlu3, PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm6
  rcases hm6 with ⟨hz, _⟩
  rw [hbg, hv, hz]
  exact hs bg1.1 bg1.2 v1.1 z1.1 hden

/-- **Zero-error completeness of Fiat-Shamir KZG-Plookup** for an explicit merged vector `s`
satisfying `plookupLHS f t = plookupRHS s`: whenever `IsPrimitiveRoot ω (d + 2)`,
`2 * d + 2 ≤ tSrs`, and the RO cache maps the round-1 query to a denominator-valid `(β, γ)`,
`fsPlookupKZGCompleteGame` has `0` advantage against `PMF.pure true` for every trapdoor `τ`. -/
theorem fsPlookupKZG_complete_rom_of_polyIdentity_of_cache {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)} (hs : plookupLHS f t = plookupRHS s)
    (τ : ZMod (P.G₀.order desc))
    (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))))
    (bg : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let q1 := FSPlookupQuery.round1
      (fsPlookupPubInput srs d ω (kzgCommit srs (plookupInterp d ω t)))
      (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
    cache.lookup q1 = some bg →
    (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0) →
    Game.advantage (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s cache)
      (PMF.pure true) = 0 := by
  intro srs q1 hlu hden
  have hcomp := plookupKZG_complete_of_polyIdentity (P := P) (desc := desc) (tSrs := tSrs)
    τ hω htSrs hs
  have hpure := fsPlookup_prove_verify_eval_of_den (by omega : d + 1 ≤ tSrs) hcomp cache
    (fun bg' hlu' => by
      have : bg' = bg := Option.some.inj (hlu'.symm.trans hlu)
      exact this ▸ hden)
    (by simp [q1, srs, hlu])
  rw [hpure, Game.advantage_self]

/-- **Statistical completeness of Fiat-Shamir KZG-Plookup from the empty RO cache** for an explicit
merged vector `s` satisfying `plookupLHS f t = plookupRHS s`: for every trapdoor `τ`, starting
from `[]`, the honest non-interactive prover is accepted except when the fresh uniform round-1
sample `(β, γ)` hits a zero grand-product denominator, giving `Game.advantage` at most
`(2 * (d + 1) + 1) / q` against `PMF.pure true`. -/
theorem fsPlookupKZG_complete_rom_of_polyIdentity_advantage_le {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)} (hs : plookupLHS f t = plookupRHS s)
    (τ : ZMod (P.G₀.order desc)) :
    Game.advantage (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s []) (PMF.pure true) ≤
      ((2 * (d + 1) + 1 : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  have hcomp := plookupKZG_complete_of_polyIdentity (P := P) (desc := desc) (tSrs := tSrs)
    τ hω htSrs hs
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let q1 : FSPlookupQuery (P.G₀.Carrier desc) (ZMod q) :=
    .round1 (fsPlookupPubInput srs d ω (kzgCommit srs (plookupInterp d ω t)))
      (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
      (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le, ENNReal.coe_div hq0,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ← PMF.toOuterMeasure_apply_singleton]
  have hstep : fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s [] =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun bg =>
        fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s [(q1, bg)] := by
    simp only [fsPlookupKZGCompleteGame, fsPlookupKZGProveROM, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.bind_bind, PMF.map_bind,
      memoize_of_none _ _ _ List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun bg => ?_)
    simp only [q1, srs, memoize_of_some _ _ _ _ List.lookup_cons_self, PMF.monad_pure_eq_pure,
      PMF.pure_bind]
  rw [hstep]
  refine (PMF.toOuterMeasure_bind_le_add _ _
    {bg | ¬ ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0}
    {false} 0 fun bg _ hden => ?_).trans ?_
  · rw [fsPlookup_prove_verify_eval_of_den (by omega : d + 1 ≤ tSrs) hcomp [(q1, bg)]
      (fun bg' hlu' => Option.some.inj (List.lookup_cons_self.symm.trans hlu') ▸ not_not.mp hden)
      (by simp [q1, srs]), PMF.toOuterMeasure_pure_apply]
    simp
  · rw [add_zero]
    simpa only [q, ZMod.card (P.G₀.order desc)] using
      fsPlookup_denBad_measure_le (plookupSplitH₁ s) (plookupSplitH₂ s)

/-- **Zero-error completeness of Fiat-Shamir KZG-Plookup** given nonzero round-1 denominators:
whenever `∀ i, f i ∈ Set.range t`, `IsPrimitiveRoot ω (d + 2)`, and `2 * d + 2 ≤ tSrs`, there
exists a single `τ`-independent merged vector `s` satisfying `plookupLHS f t = plookupRHS s` such
that for every SRS trapdoor `τ` and any RO cache whose round-1 query maps to a denominator-valid
`(β, γ)`, `fsPlookupKZGCompleteGame` has `0` advantage against `PMF.pure true`. -/
theorem fsPlookupKZG_complete_rom_of_cache {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc),
      plookupLHS f t = plookupRHS s ∧
      ∀ (τ : ZMod (P.G₀.order desc))
        (cache : List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
          (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))) (bg),
        let srs := KZGSRS.setup P desc tSrs τ
        let q1 := FSPlookupQuery.round1
          (fsPlookupPubInput srs d ω (kzgCommit srs (plookupInterp d ω t)))
          (kzgCommit srs (plookupInterp d ω (Fin.snoc f 0)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₁ s)))
          (kzgCommit srs (plookupInterp d ω (plookupSplitH₂ s)))
        cache.lookup q1 = some bg →
        (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) bg.1 bg.2 k ≠ 0) →
        Game.advantage (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s cache)
          (PMF.pure true) = 0 := by
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  exact ⟨s, hs, fun τ cache bg =>
    fsPlookupKZG_complete_rom_of_polyIdentity_of_cache hω htSrs hs τ cache bg⟩

/-- **Statistical completeness of Fiat-Shamir KZG-Plookup from the empty RO cache**: whenever
`∀ i, f i ∈ Set.range t`, `IsPrimitiveRoot ω (d + 2)`, and `2 * d + 2 ≤ tSrs`, there exists a
single `τ`-independent merged vector `s` satisfying `plookupLHS f t = plookupRHS s` such that for
every SRS trapdoor `τ`, starting from `[]`, the honest non-interactive prover is accepted except
when the fresh uniform round-1 sample `(β, γ)` hits a zero grand-product denominator, giving
`Game.advantage` at most `(2 * (d + 1) + 1) / q` against `PMF.pure true`. -/
theorem fsPlookupKZG_complete_rom_advantage_le {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc),
      plookupLHS f t = plookupRHS s ∧
      ∀ (τ : ZMod (P.G₀.order desc)),
        Game.advantage (fsPlookupKZGCompleteGame (tSrs := tSrs) τ ω f t s []) (PMF.pure true) ≤
          ((2 * (d + 1) + 1 : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  exact ⟨s, hs, fun τ =>
    fsPlookupKZG_complete_rom_of_polyIdentity_advantage_le hω htSrs hs τ⟩

end CoreFS

/-! ### Part 2: `Q`-Query Algebraic / Known-Polynomial Fiat–Shamir ROM Soundness -/

section AlgebraicROM

/-- Polynomial over `F` structurally bounded to degree `≤ tSrs` (matching the KZG SRS degree
bound so `kzgCommit srs` never silently truncates higher-degree terms). -/
abbrev DegBoundPoly (tSrs : ℕ) (F : Type) [Semiring F] : Type :=
  {p : Polynomial F // p.natDegree ≤ tSrs}

/-- Algebraic random-oracle query for Fiat–Shamir KZG-Plookup: carries explicit polynomials
structurally degree-bounded by `≤ tSrs` alongside transcript challenges. The lazy ROM handler
`fsPlookupAlgHandler` strips polynomials down to their KZG commitments `kzgCommit srs` before cache
lookup, so oracle answers depend solely on the commitment tuple `FSPlookupQuery`. -/
inductive FSPlookupAlgQuery (tSrs : ℕ) (F : Type) [Semiring F] where
  /-- Algebraic round-1 query for `(fPoly, h₁Poly, h₂Poly)`. -/
  | algRound1 (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs F)
  /-- Algebraic round-2 query for `(fPoly, h₁Poly, h₂Poly, β, γ, zPoly)`. -/
  | algRound2 (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs F) (β γ : F)
      (zPoly : DegBoundPoly tSrs F)
  /-- Algebraic round-3 query for `(fPoly, h₁Poly, h₂Poly, β, γ, zPoly, v, qPoly)`. -/
  | algRound3 (fPoly h₁Poly h₂Poly : DegBoundPoly tSrs F) (β γ : F)
      (zPoly : DegBoundPoly tSrs F) (v : F) (qPoly : DegBoundPoly tSrs F)

/-- Algebraic non-interactive Fiat–Shamir KZG-Plookup proof carrying five degree-`≤ tSrs` prover
polynomials together with evaluations and opening proofs. -/
structure FSPlookupAlgProof (tSrs : ℕ) (F G₀ : Type) [Semiring F] where
  /-- Degree-`≤ tSrs` witness polynomial `f`. -/
  fPoly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` first merged-half polynomial `h₁`. -/
  h₁Poly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` second merged-half polynomial `h₂`. -/
  h₂Poly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` grand-product polynomial `Z`. -/
  zPoly : DegBoundPoly tSrs F
  /-- Degree-`≤ tSrs` subgroup quotient polynomial `Q`. -/
  qPoly : DegBoundPoly tSrs F
  /-- Claimed evaluations at `ζ` and `ω * ζ`. -/
  evals : PlookupEvaluations F
  /-- Claimed KZG opening proofs. -/
  opens : PlookupOpenings G₀

/-- Random-oracle specification for degree-bounded algebraic queries returning uniform `F × F`. -/
abbrev FSPlookupAlgROSpec (tSrs : ℕ) (F : Type) [Semiring F] : FSPlookupAlgQuery tSrs F → Type :=
  fun _ => F × F

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Commit all polynomials in a degree-bounded algebraic RO query to obtain its instance-bound
commitment-only `FSPlookupQuery`. -/
@[expose] def commitAlgQuery (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc) :
    FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)) →
      FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))
  | .algRound1 fP h1P h2P =>
      .round1 (fsPlookupPubInput srs d ω commT)
        (kzgCommit srs fP.val) (kzgCommit srs h1P.val) (kzgCommit srs h2P.val)
  | .algRound2 fP h1P h2P β γ zP =>
      .round2 (fsPlookupPubInput srs d ω commT)
        (kzgCommit srs fP.val) (kzgCommit srs h1P.val) (kzgCommit srs h2P.val) β γ
        (kzgCommit srs zP.val)
  | .algRound3 fP h1P h2P β γ zP v qP =>
      .round3 (fsPlookupPubInput srs d ω commT)
        (kzgCommit srs fP.val) (kzgCommit srs h1P.val) (kzgCommit srs h2P.val) β γ
        (kzgCommit srs zP.val) v (kzgCommit srs qP.val)

/-- Algebraic cache entry pairing the first recorded degree-bounded algebraic query with its
sampled random-oracle response. -/
structure FSPlookupAlgRecord (tSrs : ℕ) (F : Type) [Semiring F] where
  /-- First degree-bounded algebraic query recorded at this commitment key. -/
  algQuery : FSPlookupAlgQuery tSrs F
  /-- Uniform random-oracle response sampled for this commitment key. -/
  response : F × F

/-- Cache type for `fsPlookupAlgHandler`: maps commitment keys `FSPlookupQuery` to
`FSPlookupAlgRecord` entries. -/
abbrev FSPlookupAlgCache (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ) : Type :=
  List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
    FSPlookupAlgRecord tSrs (ZMod (P.G₀.order desc)))

/-- Commitment-keyed lazy ROM handler with algebraic trace: lookups match ONLY on the commitment
tuple `commitAlgQuery srs d ω commT algQ`; fresh queries sample uniform `(ZMod q × ZMod q)` and
record the accompanying degree-bounded algebraic query as ghost state. -/
@[expose] noncomputable def fsPlookupAlgHandler (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))) :
    StateT (FSPlookupAlgCache P desc tSrs) PMF
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)) := fun cache =>
  let key := commitAlgQuery srs d ω commT algQ
  match cache.lookup key with
  | some rec => pure (rec.response, cache)
  | none => do
      let resp ← PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))
      pure (resp, (key, ⟨algQ, resp⟩) :: cache)

/-- Strip the ghost algebraic queries from an `FSPlookupAlgCache`, leaving the raw commitment-keyed
RO cache. -/
@[expose] def stripAlgCache (cache : FSPlookupAlgCache P desc tSrs) :
    List (FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) ×
      (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))) :=
  cache.map fun (key, rec) => (key, rec.response)

private theorem lookup_stripAlgCache (cache : FSPlookupAlgCache P desc tSrs)
    (key : FSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc))) :
    (stripAlgCache cache).lookup key = (cache.lookup key).map FSPlookupAlgRecord.response := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, rec⟩
    simp only [stripAlgCache, List.map_cons, List.lookup_cons]
    cases (key == k)
    · exact ih
    · rfl

/-- **Commitment-only RO equivalence**: dropping ghost algebraic queries from `fsPlookupAlgHandler`
produces the exact same response-and-cache distribution as standard commitment-keyed `memoize`. -/
theorem fsPlookupAlgHandler_strip_eq_memoize (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)))
    (cache : FSPlookupAlgCache P desc tSrs) :
    (fsPlookupAlgHandler srs d ω commT algQ cache).map (fun r => (r.1, stripAlgCache r.2)) =
      memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))
        (commitAlgQuery srs d ω commT algQ) (stripAlgCache cache) := by
  simp only [fsPlookupAlgHandler, memoize, lookup_stripAlgCache]
  cases h : cache.lookup (commitAlgQuery srs d ω commT algQ) with
  | none =>
    simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, stripAlgCache]
  | some v =>
    simp [PMF.monad_pure_eq_pure]

/-- Predicate that a proof's commitment-keyed RO lookup matched an earlier query carrying a
different degree-`≤ tSrs` polynomial tuple (`rec.algQuery ≠ algQ`). -/
@[expose] def HasProofCommitCollision (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (cache : FSPlookupAlgCache P desc tSrs)
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (β γ v : ZMod (P.G₀.order desc)) : Prop :=
  let q1 := FSPlookupAlgQuery.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly
  let q2 := FSPlookupAlgQuery.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly
  let q3 := FSPlookupAlgQuery.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly v pf.qPoly
  (∃ rec, cache.lookup (commitAlgQuery srs d ω commT q1) = some rec ∧ rec.algQuery ≠ q1) ∨
  (∃ rec, cache.lookup (commitAlgQuery srs d ω commT q2) = some rec ∧ rec.algQuery ≠ q2) ∨
  (∃ rec, cache.lookup (commitAlgQuery srs d ω commT q3) = some rec ∧ rec.algQuery ≠ q3)

open Classical in
/-- Explicit `τ`-free extractor returning the first disagreeing degree-`≤ tSrs` polynomial pair
between two algebraic queries of the same round, or `none` if their polynomials coincide (or their
rounds differ). -/
@[expose] noncomputable def extractAlgQueryCollision {tSrs : ℕ} {F : Type} [Semiring F] :
    FSPlookupAlgQuery tSrs F → FSPlookupAlgQuery tSrs F →
      Option (DegBoundPoly tSrs F × DegBoundPoly tSrs F)
  | .algRound1 f₁ h1₁ h2₁, .algRound1 f₂ h1₂ h2₂ =>
      if f₁ ≠ f₂ then some (f₁, f₂)
      else if h1₁ ≠ h1₂ then some (h1₁, h1₂)
      else if h2₁ ≠ h2₂ then some (h2₁, h2₂)
      else none
  | .algRound2 f₁ h1₁ h2₁ _ _ z₁, .algRound2 f₂ h1₂ h2₂ _ _ z₂ =>
      if f₁ ≠ f₂ then some (f₁, f₂)
      else if h1₁ ≠ h1₂ then some (h1₁, h1₂)
      else if h2₁ ≠ h2₂ then some (h2₁, h2₂)
      else if z₁ ≠ z₂ then some (z₁, z₂)
      else none
  | .algRound3 f₁ h1₁ h2₁ _ _ z₁ _ q₁, .algRound3 f₂ h1₂ h2₂ _ _ z₂ _ q₂ =>
      if f₁ ≠ f₂ then some (f₁, f₂)
      else if h1₁ ≠ h1₂ then some (h1₁, h1₂)
      else if h2₁ ≠ h2₂ then some (h2₁, h2₂)
      else if z₁ ≠ z₂ then some (z₁, z₂)
      else if q₁ ≠ q₂ then some (q₁, q₂)
      else none
  | _, _ => none

/-- Explicit `τ`-free extractor returning the first disagreeing degree-`≤ tSrs` polynomial pair
`(p₁, p₂)` between the proof's three algebraic queries and the recorded cache entries at their
commitment keys, or `none` if no disagreement occurs. -/
@[expose] noncomputable def extractProofCommitCollision (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (cache : FSPlookupAlgCache P desc tSrs)
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (β γ v : ZMod (P.G₀.order desc)) :
    Option (DegBoundPoly tSrs (ZMod (P.G₀.order desc)) ×
      DegBoundPoly tSrs (ZMod (P.G₀.order desc))) :=
  let q1 := FSPlookupAlgQuery.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly
  let q2 := FSPlookupAlgQuery.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly
  let q3 := FSPlookupAlgQuery.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly v pf.qPoly
  let slot (q : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))) :=
    match cache.lookup (commitAlgQuery srs d ω commT q) with
    | some rec => extractAlgQueryCollision rec.algQuery q
    | none => none
  match slot q1 with
  | some p => some p
  | none =>
    match slot q2 with
    | some p => some p
    | none => slot q3

/-- Explicit `τ`-free extractor returning the difference polynomial `p₁.val - p₂.val` of the first
disagreeing degree-`≤ tSrs` polynomial pair returned by `extractProofCommitCollision`, or `none`
if no collision occurs. -/
@[expose] noncomputable def extractProofTrapdoorAnnihilator (srs : KZGSRS P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (commT : P.G₀.Carrier desc)
    (cache : FSPlookupAlgCache P desc tSrs)
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (β γ v : ZMod (P.G₀.order desc)) :
    Option (Polynomial (ZMod (P.G₀.order desc))) :=
  (extractProofCommitCollision srs d ω commT cache pf β γ v).map fun (p₁, p₂) => p₁.val - p₂.val

private theorem extractAlgQueryCollision_self {tSrs : ℕ} {F : Type} [Semiring F]
    (q : FSPlookupAlgQuery tSrs F) : extractAlgQueryCollision q q = none := by
  cases q <;> simp [extractAlgQueryCollision]

private theorem extractAlgQueryCollision_sound {srs : KZGSRS P desc tSrs} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} {commT : P.G₀.Carrier desc}
    {q₁ q₂ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))}
    {p₁ p₂ : DegBoundPoly tSrs (ZMod (P.G₀.order desc))}
    (hcomm : commitAlgQuery srs d ω commT q₁ = commitAlgQuery srs d ω commT q₂)
    (hext : extractAlgQueryCollision q₁ q₂ = some (p₁, p₂)) :
    p₁ ≠ p₂ ∧ kzgCommit srs p₁.val = kzgCommit srs p₂.val := by
  cases q₁ <;> cases q₂ <;> simp only [commitAlgQuery, FSPlookupQuery.round1.injEq,
    FSPlookupQuery.round2.injEq, FSPlookupQuery.round3.injEq, reduceCtorEq] at hcomm
  · rcases hcomm with ⟨_, hF, h1, h2⟩
    simp only [extractAlgQueryCollision] at hext
    split_ifs at hext with hne1 hne2 hne3 <;>
      cases hext <;> exact ⟨by assumption, by assumption⟩
  · rcases hcomm with ⟨_, hF, h1, h2, _, _, hZ⟩
    simp only [extractAlgQueryCollision] at hext
    split_ifs at hext with hne1 hne2 hne3 hne4 <;>
      cases hext <;> exact ⟨by assumption, by assumption⟩
  · rcases hcomm with ⟨_, hF, h1, h2, _, _, hZ, _, hQ⟩
    simp only [extractAlgQueryCollision] at hext
    split_ifs at hext with hne1 hne2 hne3 hne4 hne5 <;>
      cases hext <;> exact ⟨by assumption, by assumption⟩

private theorem extractAlgQueryCollision_ne_none {srs : KZGSRS P desc tSrs} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} {commT : P.G₀.Carrier desc}
    {q₁ q₂ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))}
    (hne : q₁ ≠ q₂)
    (hcomm : commitAlgQuery srs d ω commT q₁ = commitAlgQuery srs d ω commT q₂) :
    extractAlgQueryCollision q₁ q₂ ≠ none := by
  intro hnone
  cases q₁ <;> cases q₂ <;> simp only [commitAlgQuery, FSPlookupQuery.round1.injEq,
    FSPlookupQuery.round2.injEq, FSPlookupQuery.round3.injEq, reduceCtorEq] at hcomm
  · simp only [extractAlgQueryCollision] at hnone
    split_ifs at hnone with h1 h2 h3
    exact hne (by rw [not_not.mp h1, not_not.mp h2, not_not.mp h3])
  · rcases hcomm with ⟨_, _, _, _, rfl, rfl, _⟩
    simp only [extractAlgQueryCollision] at hnone
    split_ifs at hnone with h1 h2 h3 h4
    exact hne (by rw [not_not.mp h1, not_not.mp h2, not_not.mp h3, not_not.mp h4])
  · rcases hcomm with ⟨_, _, _, _, rfl, rfl, _, rfl, _⟩
    simp only [extractAlgQueryCollision] at hnone
    split_ifs at hnone with h1 h2 h3 h4 h5
    exact hne (by rw [not_not.mp h1, not_not.mp h2, not_not.mp h3, not_not.mp h4, not_not.mp h5])

/-- Any `HasProofCommitCollision` on a well-formed cache makes the explicit `τ`-free extractor
`extractProofCommitCollision` output two distinct degree-`≤ tSrs` polynomials with equal KZG
commitments. -/
theorem exists_kzgCommit_collision_of_hasProofCommitCollision {srs : KZGSRS P desc tSrs} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} {commT : P.G₀.Carrier desc}
    {cache : FSPlookupAlgCache P desc tSrs}
    (hvalid : ∀ key rec, (key, rec) ∈ cache → key = commitAlgQuery srs d ω commT rec.algQuery)
    {pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {β γ v : ZMod (P.G₀.order desc)}
    (hcoll : HasProofCommitCollision srs d ω commT cache pf β γ v) :
    ∃ p₁ p₂ : DegBoundPoly tSrs (ZMod (P.G₀.order desc)),
      extractProofCommitCollision srs d ω commT cache pf β γ v = some (p₁, p₂) ∧
        p₁ ≠ p₂ ∧ kzgCommit srs p₁.val = kzgCommit srs p₂.val := by
  let q1 := FSPlookupAlgQuery.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly
  let q2 := FSPlookupAlgQuery.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly
  let q3 := FSPlookupAlgQuery.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly β γ pf.zPoly v pf.qPoly
  let slot (q : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))) :=
    match cache.lookup (commitAlgQuery srs d ω commT q) with
    | some rec => extractAlgQueryCollision rec.algQuery q
    | none => none
  have hmem_of_lu : ∀ {q rec}, cache.lookup (commitAlgQuery srs d ω commT q) = some rec →
      commitAlgQuery srs d ω commT rec.algQuery = commitAlgQuery srs d ω commT q := by
    intro q rec hlu
    obtain ⟨_, _, h, _⟩ := List.lookup_eq_some_iff.mp hlu
    exact (hvalid _ _ (by simp [h])).symm
  have hslot_sound : ∀ {q p₁ p₂}, slot q = some (p₁, p₂) →
      p₁ ≠ p₂ ∧ kzgCommit srs p₁.val = kzgCommit srs p₂.val := by
    intro q p₁ p₂ h
    dsimp only [slot] at h
    cases hlu : cache.lookup (commitAlgQuery srs d ω commT q) with
    | none => simp [hlu] at h
    | some rec => exact extractAlgQueryCollision_sound (hmem_of_lu hlu) (by simpa [hlu] using h)
  change ∃ p₁ p₂, (match slot q1 with
    | some p => some p
    | none => match slot q2 with | some p => some p | none => slot q3) = some (p₁, p₂) ∧ _
  cases h1 : slot q1 with
  | some p => exact ⟨p.1, p.2, rfl, hslot_sound h1⟩
  | none =>
    cases h2 : slot q2 with
    | some p => exact ⟨p.1, p.2, rfl, hslot_sound h2⟩
    | none =>
      cases h3 : slot q3 with
      | some p => exact ⟨p.1, p.2, rfl, hslot_sound h3⟩
      | none =>
        rcases hcoll with ⟨rec, hlu, hq⟩ | ⟨rec, hlu, hq⟩ | ⟨rec, hlu, hq⟩
        · exact (extractAlgQueryCollision_ne_none hq (hmem_of_lu hlu)
            (by simpa [slot, q1, hlu] using h1)).elim
        · exact (extractAlgQueryCollision_ne_none hq (hmem_of_lu hlu)
            (by simpa [slot, q2, hlu] using h2)).elim
        · exact (extractAlgQueryCollision_ne_none hq (hmem_of_lu hlu)
            (by simpa [slot, q3, hlu] using h3)).elim

/-- Any `HasProofCommitCollision` on a well-formed cache under `KZGSRS.setup P desc tSrs τ` makes
the explicit `τ`-free extractor `extractProofTrapdoorAnnihilator` output a nonzero degree-`≤ tSrs`
polynomial vanishing at the SRS trapdoor `τ`. Note: when reducing an annihilator to `q`-SDH over
`ZMod q`, the additional guard `tSrs < q` is needed to exclude universal vanishing polynomials such
as `X ^ q - X`. -/
theorem exists_trapdoor_annihilator_of_hasProofCommitCollision {τ : ZMod (P.G₀.order desc)}
    {d : ℕ} {ω : ZMod (P.G₀.order desc)} {commT : P.G₀.Carrier desc}
    {cache : FSPlookupAlgCache P desc tSrs}
    (hvalid : ∀ key rec, (key, rec) ∈ cache →
      key = commitAlgQuery (KZGSRS.setup P desc tSrs τ) d ω commT rec.algQuery)
    {pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {β γ v : ZMod (P.G₀.order desc)}
    (hcoll : HasProofCommitCollision (KZGSRS.setup P desc tSrs τ) d ω commT cache pf β γ v) :
    ∃ r : Polynomial (ZMod (P.G₀.order desc)),
      extractProofTrapdoorAnnihilator (KZGSRS.setup P desc tSrs τ) d ω commT cache pf β γ v =
          some r ∧
        r ≠ 0 ∧ r.natDegree ≤ tSrs ∧ r.eval τ = 0 := by
  obtain ⟨p₁, p₂, hext, hne, hcomm⟩ :=
    exists_kzgCommit_collision_of_hasProofCommitCollision hvalid hcoll
  rw [kzgCommit_setup p₁.property, kzgCommit_setup p₂.property] at hcomm
  have heval : p₁.val.eval τ = p₂.val.eval τ := (P.G₀.smul_generator_bijective desc).1 hcomm
  refine ⟨p₁.val - p₂.val, by simp [extractProofTrapdoorAnnihilator, hext],
    sub_ne_zero.mpr (mt Subtype.ext hne),
    (Polynomial.natDegree_sub_le p₁.val p₂.val).trans (max_le p₁.property p₂.property), ?_⟩
  rw [Polynomial.eval_sub, heval, sub_self]

/-- On a collision-free cache (`¬ HasProofCommitCollision`), `extractProofCommitCollision` returns
`none`. -/
theorem extractProofCommitCollision_eq_none
    {srs : KZGSRS P desc tSrs} {d : ℕ} {ω : ZMod (P.G₀.order desc)} {commT : P.G₀.Carrier desc}
    {cache : FSPlookupAlgCache P desc tSrs}
    {pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {β γ v : ZMod (P.G₀.order desc)}
    (hno : ¬ HasProofCommitCollision srs d ω commT cache pf β γ v) :
    extractProofCommitCollision srs d ω commT cache pf β γ v = none := by
  simp only [HasProofCommitCollision, not_or, not_exists, not_and, not_not] at hno
  have hslot : ∀ (q : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))),
      (∀ rec, cache.lookup (commitAlgQuery srs d ω commT q) = some rec → rec.algQuery = q) →
      (match cache.lookup (commitAlgQuery srs d ω commT q) with
        | some rec => extractAlgQueryCollision rec.algQuery q
        | none => none) = none := fun q h => by
    cases hlu : cache.lookup (commitAlgQuery srs d ω commT q) with
    | none => rfl
    | some rec =>
      dsimp only
      rw [h rec hlu, extractAlgQueryCollision_self]
  unfold extractProofCommitCollision
  dsimp only
  rw [hslot _ hno.1, hslot _ hno.2.1, hslot _ hno.2.2]

/-- Shifted-trapdoor extraction witness predicate for a degree-bounded algebraic Fiat–Shamir
proof. -/
@[expose] def IsValidFSPlookupTrapdoor (τ : ZMod (P.G₀.order desc)) (d : ℕ)
    (ω ζ : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (pf : FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) : Prop :=
  let srs := KZGSRS.setup P desc tSrs τ
  ∃ z w, plookupKZGExtract srs ω ζ pf.fPoly.val (plookupInterp d ω t) pf.h₁Poly.val pf.h₂Poly.val
      pf.zPoly.val pf.qPoly.val pf.evals pf.opens = some (z, w) ∧
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
    P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc

/-- Outcome record of running an algebraic ROM prover followed by the 3 verifier RO queries. -/
structure FSPlookupRunResult (tSrs : ℕ) (F G₀ : Type) [Semiring F] where
  /-- Prover's degree-bounded algebraic proof. -/
  proof : FSPlookupAlgProof tSrs F G₀
  /-- Derived round-1 challenge `β`. -/
  β : F
  /-- Derived round-1 challenge `γ`. -/
  γ : F
  /-- Derived round-2 challenge `v`. -/
  v : F
  /-- Derived round-3 challenge `ζ`. -/
  ζ : F

/-- Execute a degree-bounded algebraic ROM prover `prover` and then derive the verifier's three
Fiat–Shamir challenges `(β, γ)`, `v`, `ζ` via the RO. -/
@[expose] noncomputable def fsPlookupAlgRunProg
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) :
    ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) := do
  let pf ← prover
  let bg ← ProbOracleComp.query (.algRound1 pf.fPoly pf.h₁Poly pf.h₂Poly)
  let vPair ← ProbOracleComp.query (.algRound2 pf.fPoly pf.h₁Poly pf.h₂Poly bg.1 bg.2 pf.zPoly)
  let zPair ← ProbOracleComp.query
    (.algRound3 pf.fPoly pf.h₁Poly pf.h₂Poly bg.1 bg.2 pf.zPoly vPair.1 pf.qPoly)
  return ⟨pf, bg.1, bg.2, vPair.1, zPair.1⟩

/-- Joint execution distribution of `fsPlookupAlgRunProg prover` under `fsPlookupAlgHandler` from
the empty cache `[]`. -/
@[expose] noncomputable def fsPlookupAlgRunPMF (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) :
    PMF (FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) ×
      FSPlookupAlgCache P desc tSrs) :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  ProbOracleComp.runWith (fsPlookupAlgHandler srs d ω commT) (fsPlookupAlgRunProg prover) []

/-- Cheating `Game` for Fiat–Shamir KZG-Plookup against a degree-bounded algebraic ROM prover:
accepts iff `plookupKZGVerify` accepts against the derived Fiat–Shamir challenges and some witness
node `fPoly(ω^i)` lies outside `Set.range t`. -/
noncomputable def fsPlookupKZGCheatGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω t
  (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).map fun ⟨res, _⟩ =>
    let pf := res.proof
    let comms := plookupKZGCommit srs pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
      pf.qPoly.val
    @decide (plookupKZGVerify srs d ω res.β res.γ res.v res.ζ comms pf.evals pf.opens = true ∧
      ∃ i : Fin (d + 1), pf.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) (Classical.propDecidable _)

/-- Escape `Game` for Fiat–Shamir KZG-Plookup against a degree-bounded algebraic ROM prover: the
prover wins `fsPlookupKZGCheatGame` while neither `plookupKZGExtract` returns a valid shifted
trapdoor nor a degree-`≤ tSrs` commitment collision occurred on any of the three proof queries. -/
noncomputable def fsPlookupKZGEscapeGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω t
  let commT := kzgCommit srs tPoly
  (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).map fun ⟨res, cache⟩ =>
    let pf := res.proof
    let comms := plookupKZGCommit srs pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
      pf.qPoly.val
    @decide (plookupKZGVerify srs d ω res.β res.γ res.v res.ζ comms pf.evals pf.opens = true ∧
      (∃ i : Fin (d + 1), pf.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
      ¬ IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω res.ζ t pf ∧
      ¬ HasProofCommitCollision srs d ω commT cache pf res.β res.γ res.v)
      (Classical.propDecidable _)

/-- Trapdoor-extraction or degree-bounded commitment-collision `Game` for Fiat–Shamir KZG-Plookup.
-/
noncomputable def fsPlookupKZGExtractOrCollGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).map fun ⟨res, cache⟩ =>
    @decide (IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω res.ζ t res.proof ∨
      HasProofCommitCollision srs d ω commT cache res.proof res.β res.γ res.v)
      (Classical.propDecidable _)

/-- Single-entry ROM soundness-escape bad event across all three domain-separated query types. -/
private def fsPlookupBadEntry {d : ℕ} (ω : ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)))
    (resp : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)) : Prop :=
  match algQ with
  | .algRound1 fPoly h₁Poly h₂Poly =>
      (∃ i : Fin (d + 1), fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
        plookupEvalLHS (fun k : Fin (d + 1) => fPoly.val.eval (ω ^ k.val)) t resp.1 resp.2 =
          plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => h₁Poly.val.eval (ω ^ k.val))
            (fun k : Fin (d + 2) => h₂Poly.val.eval (ω ^ k.val))) resp.1 resp.2
  | .algRound2 fPoly h₁Poly h₂Poly β γ zPoly =>
      ¬ PlookupSubgroupCheck d ω β γ fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val ∧
        X ^ (d + 2) - 1 ∣
          plookupAggPoly d ω β γ resp.1 fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
            zPoly.val
  | .algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly =>
      ¬ (X ^ (d + 2) - 1 ∣
        plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val) ∧
      (plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val).eval resp.1 =
        qPoly.val.eval resp.1 * (resp.1 ^ (d + 2) - 1)

/-- Monotone bad-cache predicate: some fresh RO sample in `cache` triggered `fsPlookupBadEntry`. -/
private def fsPlookupBadCache {d : ℕ} (ω : ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) (cache : FSPlookupAlgCache P desc tSrs) : Prop :=
  ∃ key rec, (key, rec) ∈ cache ∧ fsPlookupBadEntry ω t rec.algQuery rec.response

private theorem toOuterMeasure_and_le {α : Type*} (μ : PMF α) {p : Prop} {Q : α → Prop}
    {b : ℝ≥0∞} (h : p → μ.toOuterMeasure {x | Q x} ≤ b) :
    μ.toOuterMeasure {x | p ∧ Q x} ≤ b := by
  by_cases hp : p
  · exact (MeasureTheory.measure_mono
      (show {x | p ∧ Q x} ⊆ {x | Q x} from fun _ hx => hx.2)).trans (h hp)
  · simp [show {x | p ∧ Q x} = ∅ by ext; simp [hp]]

private theorem fsPlookupBadEntry_measure_le {d : ℕ} {ω : ZMod (P.G₀.order desc)}
    (htSrs : d + 1 ≤ tSrs) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc))).toOuterMeasure
        {resp | fsPlookupBadEntry ω t algQ resp} ≤
      ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  let q := P.G₀.order desc
  let M := max (4 * d + 4) (3 * tSrs + 1)
  cases algQ with
  | algRound1 fPoly h₁Poly h₂Poly =>
    refine toOuterMeasure_and_le _ fun hbad => ?_
    simpa only [ZMod.card] using (toOuterMeasure_plookupEval_eq_le hbad
      (plookupGlueS (fun k : Fin (d + 2) => h₁Poly.val.eval (ω ^ k.val))
        (fun k : Fin (d + 2) => h₂Poly.val.eval (ω ^ k.val)))).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega : 2 * (d + 1 + d + 1) ≤ M)) _)
  | algRound2 fPoly h₁Poly h₂Poly β γ zPoly =>
    refine toOuterMeasure_and_le _ fun hchk =>
      (PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.refl (ZMod q × ZMod q)) fun v =>
        X ^ (d + 2) - 1 ∣ plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t)
          h₁Poly.val h₂Poly.val zPoly.val).trans_le ?_
    simpa only [ZMod.card] using (toOuterMeasure_plookupAgg_dvd_le hchk).trans
      (ENNReal.div_le_div_right (by exact_mod_cast (by omega : 3 ≤ M)) _)
  | algRound3 fPoly h₁Poly h₂Poly β γ zPoly v qPoly =>
    refine toOuterMeasure_and_le _ fun hndvd =>
      (PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.refl (ZMod q × ZMod q)) fun ζ =>
        (plookupAggPoly d ω β γ v fPoly.val (plookupInterp d ω t) h₁Poly.val h₂Poly.val
          zPoly.val).eval ζ = qPoly.val.eval ζ * (ζ ^ (d + 2) - 1)).trans_le ?_
    simpa only [ZMod.card] using (toOuterMeasure_plookupQuot_eval_eq_le (qPoly := qPoly.val) hndvd
      htSrs fPoly.property ((natDegree_plookupInterp_le t).trans htSrs) h₁Poly.property
      h₂Poly.property zPoly.property (by linarith [qPoly.property])).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (le_max_right (4 * d + 4) (3 * tSrs + 1))) _)

/-- Support characterization for one `fsPlookupAlgHandler` step: the queried commitment key is
present with the returned response, all prior cache lookups are preserved, and any newly inserted
entry is keyed by `commitAlgQuery srs d ω commT`. -/
theorem mem_support_fsPlookupAlgHandler {srs : KZGSRS P desc tSrs} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)}
    {commT : P.G₀.Carrier desc} {algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc))}
    {cache cache' : FSPlookupAlgCache P desc tSrs}
    {resp : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)}
    (hmem : (resp, cache') ∈ (fsPlookupAlgHandler srs d ω commT algQ cache).support) :
    (∃ rec, cache'.lookup (commitAlgQuery srs d ω commT algQ) = some rec ∧ rec.response = resp) ∧
    (∀ k r, cache.lookup k = some r → cache'.lookup k = some r) ∧
    (∀ k r, (k, r) ∈ cache' → (k, r) ∈ cache ∨ k = commitAlgQuery srs d ω commT r.algQuery) := by
  simp only [fsPlookupAlgHandler] at hmem
  cases hlu : cache.lookup (commitAlgQuery srs d ω commT algQ) with
  | some rec =>
    simp only [hlu, PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨rfl, rfl⟩
    exact ⟨⟨rec, hlu, rfl⟩, fun _ _ h => h, fun _ _ h => Or.inl h⟩
  | none =>
    simp only [hlu, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hmem
    supp_cases hmem with ⟨r', rfl, rfl⟩
    refine ⟨⟨⟨algQ, resp⟩, by simp, rfl⟩, fun k r hk => ?_, fun k r h => ?_⟩
    · have hne : k ≠ commitAlgQuery srs d ω commT algQ := fun he => by
        subst he
        simp [hlu] at hk
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hk]
    · rcases List.mem_cons.mp h with hhd | htl
      · rcases Prod.mk.inj hhd with ⟨rfl, rfl⟩
        exact Or.inr rfl
      · exact Or.inl htl

/-- Every cache in the support of `fsPlookupAlgRunPMF` is well-formed: each stored commitment key
equals `commitAlgQuery srs d ω commT rec.algQuery`, allowing callers to feed any supported
`HasProofCommitCollision` directly into `exists_trapdoor_annihilator_of_hasProofCommitCollision`.
-/
theorem fsPlookupAlgRunPMF_cache_valid (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)))
    {res : FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {cache : FSPlookupAlgCache P desc tSrs}
    (hmem : (res, cache) ∈ (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).support) :
    ∀ key rec, (key, rec) ∈ cache →
      key = commitAlgQuery (KZGSRS.setup P desc tSrs τ) d ω
        (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω t)) rec.algQuery := by
  refine ProbOracleComp.runWith_invariant _
    (fun c => ∀ key rec, (key, rec) ∈ c →
      key = commitAlgQuery (KZGSRS.setup P desc tSrs τ) d ω
        (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω t)) rec.algQuery)
    (fun _ _ hc _ _ hstep key rec hkr => ?_) _ [] (by simp) res cache hmem
  rcases (mem_support_fsPlookupAlgHandler hstep).2.2 key rec hkr with hold | hnew
  · exact hc key rec hold
  · exact hnew

private theorem fsPlookupBadCache_of_escape {τ : ZMod (P.G₀.order desc)} {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))}
    {res : FSPlookupRunResult tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)}
    {cache' : FSPlookupAlgCache P desc tSrs}
    (hsupp : (res, cache') ∈ (fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).support)
    (hver : plookupKZGVerify (KZGSRS.setup P desc tSrs τ) d ω res.β res.γ res.v res.ζ
      (plookupKZGCommit (KZGSRS.setup P desc tSrs τ) res.proof.fPoly.val (plookupInterp d ω t)
        res.proof.h₁Poly.val res.proof.h₂Poly.val res.proof.zPoly.val res.proof.qPoly.val)
      res.proof.evals res.proof.opens = true)
    (hbad : ∃ i : Fin (d + 1), res.proof.fPoly.val.eval (ω ^ i.val) ∉ Set.range t)
    (hno_trap : ¬ IsValidFSPlookupTrapdoor (tSrs := tSrs) τ d ω res.ζ t res.proof)
    (hno_coll : ¬ HasProofCommitCollision (KZGSRS.setup P desc tSrs τ) d ω
      (kzgCommit (KZGSRS.setup P desc tSrs τ) (plookupInterp d ω t))
      cache' res.proof res.β res.γ res.v) :
    fsPlookupBadCache ω t cache' := by
  simp only [fsPlookupAlgRunPMF, fsPlookupAlgRunProg, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hsupp
  supp_cases hsupp with ⟨⟨pf, c0⟩, _, ⟨bg, c1⟩, hm1, ⟨vPair, c2⟩, hm2, ⟨zPair, c3⟩, hm3, rfl, rfl⟩
  obtain ⟨⟨rec1, hlu1, hresp1⟩, _, _⟩ := mem_support_fsPlookupAlgHandler hm1
  obtain ⟨⟨rec2, hlu2, hresp2⟩, hpres2, _⟩ := mem_support_fsPlookupAlgHandler hm2
  obtain ⟨⟨rec3, hlu3, hresp3⟩, hpres3, _⟩ := mem_support_fsPlookupAlgHandler hm3
  have hlu1_c3 := hpres3 _ _ (hpres2 _ _ hlu1)
  have hlu2_c3 := hpres3 _ _ hlu2
  have mem_of_lu : ∀ {k r}, cache'.lookup k = some r → (k, r) ∈ cache' := fun hlu => by
    obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlu
    simp [hlist]
  simp only [HasProofCommitCollision, not_or, not_exists, not_and, not_not] at hno_coll
  have hpoly_id := (plookupKZGVerify_evalCheck_or_extractTrapdoor τ d ω bg.1 bg.2 vPair.1 zPair.1
    pf.fPoly.property ((natDegree_plookupInterp_le t).trans htSrs) pf.h₁Poly.property
    pf.h₂Poly.property pf.zPoly.property pf.qPoly.property hver).resolve_right
    fun ⟨z, w, h⟩ => hno_trap ⟨z, w, h⟩
  by_cases hev :
      plookupEvalLHS (fun k : Fin (d + 1) => pf.fPoly.val.eval (ω ^ k.val)) t bg.1 bg.2 =
        plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => pf.h₁Poly.val.eval (ω ^ k.val))
          (fun k : Fin (d + 2) => pf.h₂Poly.val.eval (ω ^ k.val))) bg.1 bg.2
  · exact ⟨_, rec1, mem_of_lu hlu1_c3,
      (hno_coll.1 rec1 hlu1_c3).symm ▸ hresp1.symm ▸ ⟨hbad, hev⟩⟩
  · have hchk : ¬ PlookupSubgroupCheck d ω bg.1 bg.2 pf.fPoly.val (plookupInterp d ω t)
        pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val := fun h =>
      hev (by simpa only [eval_plookupInterp hω t] using plookupIOP_evalEq_of_subgroupCheck hω h)
    by_cases hdvd : X ^ (d + 2) - 1 ∣
        plookupAggPoly d ω bg.1 bg.2 vPair.1 pf.fPoly.val (plookupInterp d ω t)
          pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
    · exact ⟨_, rec2, mem_of_lu hlu2_c3,
        (hno_coll.2.1 rec2 hlu2_c3).symm ▸ hresp2.symm ▸ ⟨hchk, hdvd⟩⟩
    · exact ⟨_, rec3, mem_of_lu hlu3,
        (hno_coll.2.2 rec3 hlu3).symm ▸ hresp3.symm ▸ ⟨hdvd, hpoly_id⟩⟩

private theorem fsPlookupAlgHandler_bad_step_le {d : ℕ} {ω : ZMod (P.G₀.order desc)}
    (srs : KZGSRS P desc tSrs) (commT : P.G₀.Carrier desc) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (algQ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)))
    (cache : FSPlookupAlgCache P desc tSrs)
    (hgood : ¬ fsPlookupBadCache ω t cache) :
    (fsPlookupAlgHandler srs d ω commT algQ cache).toOuterMeasure
        {x | fsPlookupBadCache ω t x.2} ≤
      ((fun _ : FSPlookupAlgQuery tSrs (ZMod (P.G₀.order desc)) => 1) algQ : ℕ) *
        (((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞)) := by
  simp only [Nat.cast_one, one_mul, fsPlookupAlgHandler]
  cases hlu : cache.lookup (commitAlgQuery srs d ω commT algQ) with
  | some _ => simp [PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply, hgood]
  | none =>
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    refine (le_of_eq ?_).trans (fsPlookupBadEntry_measure_le (ω := ω) htSrs t algQ)
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun resp => ?_
    have hiff : fsPlookupBadCache ω t
        ((commitAlgQuery srs d ω commT algQ, ⟨algQ, resp⟩) :: cache) ↔
        fsPlookupBadEntry ω t algQ resp := by
      refine ⟨?_, fun hbe => ⟨_, _, List.mem_cons_self, hbe⟩⟩
      rintro ⟨k, r, hmem, hbe⟩
      rcases List.mem_cons.mp hmem with hhd | htl
      · rcases Prod.mk.inj hhd with ⟨_, rfl⟩
        exact hbe
      · exact absurd ⟨k, r, htl, hbe⟩ hgood
    by_cases hb : fsPlookupBadEntry ω t algQ resp <;> simp [hiff, hb]

/-- **Fiat–Shamir Plookup-KZG `Q`-query algebraic ROM escape soundness** in canonical
`Game.advantage` (`ℝ≥0`, advancing `#13158` Item 3): for any `Q`-query degree-`≤ tSrs` algebraic
ROM prover `prover`, primitive `(d + 2)`-th root of unity `ω`, and `d + 1 ≤ tSrs`,
`Game.advantage (fsPlookupKZGEscapeGame τ ω t prover) (PMF.pure false) ≤
(Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q`. -/
theorem fsPlookupKZGEscapeGame_advantage_le (τ : ZMod (P.G₀.order desc)) {d Q : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))}
    (hQ : prover.IsQueryBounded Q) :
    Game.advantage (fsPlookupKZGEscapeGame (tSrs := tSrs) τ ω t prover) (PMF.pure false) ≤
      ((Q + 3 : ℕ) : ℝ≥0) * ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0) /
        (P.G₀.order desc : ℝ≥0) := by
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := kzgCommit srs (plookupInterp d ω t)
  let ε : ℝ≥0∞ := ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0∞) / q
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order desc).ne_zero
  rw [Game.advantage_pure_false, fsPlookupKZGEscapeGame,
    Game.succProbability_map_le_iff_toOuterMeasure_le, ENNReal.coe_div hq0, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast, mul_div_assoc]
  have hQ_run : (fsPlookupAlgRunProg (P := P) (desc := desc) prover).IsQueryBounded (Q + 3) :=
    hQ.bind fun _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hbound := ProbOracleComp.toOuterMeasure_bad_le (bad := fsPlookupBadCache ω t) (s := [])
    (fun _ => 1) (fun _ => ε) 0
    (fun algQ cache hg => fsPlookupAlgHandler_bad_step_le srs commT htSrs t algQ cache hg)
    (fun _ _ _ _ _ _ => by simp) hQ_run hQ_run (by simp [fsPlookupBadCache])
  refine ((fsPlookupAlgRunPMF (tSrs := tSrs) τ ω t prover).toOuterMeasure_mono ?_).trans
    (by simpa only [fsPlookupAlgRunPMF, mul_zero, add_zero, ε] using hbound)
  rintro ⟨res, cache'⟩ ⟨hdec, hmem⟩
  rcases (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec with ⟨hver, hbad, hnt, hnc⟩
  exact fsPlookupBadCache_of_escape hω htSrs t hmem hver hbad hnt hnc

/-- **Fiat–Shamir Plookup-KZG `Q`-query algebraic ROM cheating decomposition** in canonical
`Game.advantage`: cheating advantage is bounded by
`(Q + 3) * max (4 * d + 4) (3 * tSrs + 1) / q` plus the probability of either extracting a valid
shifted trapdoor via `plookupKZGExtract` or triggering a degree-`≤ tSrs` KZG commitment collision
(which feeds into `extractProofTrapdoorAnnihilator` to produce a nonzero degree-`≤ tSrs` polynomial
annihilating `τ`). -/
theorem fsPlookupKZGCheatGame_advantage_le (τ : ZMod (P.G₀.order desc)) {d Q : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {prover : ProbOracleComp (FSPlookupAlgROSpec tSrs (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))}
    (hQ : prover.IsQueryBounded Q) :
    Game.advantage (fsPlookupKZGCheatGame (tSrs := tSrs) τ ω t prover) (PMF.pure false) ≤
      ((Q + 3 : ℕ) : ℝ≥0) * ((max (4 * d + 4) (3 * tSrs + 1) : ℕ) : ℝ≥0) /
        (P.G₀.order desc : ℝ≥0) +
      Game.advantage (fsPlookupKZGExtractOrCollGame (tSrs := tSrs) τ ω t prover)
        (PMF.pure false) := by
  have hsplit : Game.succProbability (fsPlookupKZGCheatGame (tSrs := tSrs) τ ω t prover) ≤
      Game.succProbability (fsPlookupKZGEscapeGame (tSrs := tSrs) τ ω t prover) +
        Game.succProbability (fsPlookupKZGExtractOrCollGame (tSrs := tSrs) τ ω t prover) := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.succProbability, Game.succProbability,
      Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      fsPlookupKZGCheatGame, fsPlookupKZGEscapeGame, fsPlookupKZGExtractOrCollGame,
      PMF.map_apply, PMF.map_apply, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun ⟨res, cache⟩ => ?_
    dsimp only
    simp only [eq_comm (a := true), decide_eq_true_eq]
    split_ifs
    · exact le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_left zero_le
    · exfalso
      rename_i hch hesc htc
      rw [eq_comm, @decide_eq_true_eq _ (Classical.propDecidable _)] at hesc htc
      rw [not_or] at htc
      exact hesc ⟨hch.1, hch.2, htc.1, htc.2⟩
    · exact zero_le
    · exact zero_le
    · exact zero_le
    · exact zero_le
  rw [Game.advantage_pure_false, Game.advantage_pure_false]
  have hesc := fsPlookupKZGEscapeGame_advantage_le (tSrs := tSrs) τ hω htSrs t hQ
  rw [Game.advantage_pure_false] at hesc
  exact hsplit.trans (add_le_add hesc le_rfl)

end AlgebraicROM

/-! ### Part 3: Checked Uncommitted-Challenge Soundness-Failure Witness -/

section UncommittedChallengesAttack

/-- Uncommitted / static-challenge query type omitting all prover commitments `(c₁, c₂, c₃)` from
the transcript hash while retaining the public table commitment `commT` (distinct from
Bernhard-Pereira-Warinschi weak Fiat-Shamir, which hashes prover commitments while omitting the
public statement). -/
inductive UncommittedFSPlookupQuery (G₀ F : Type) where
  /-- Uncommitted round-1 query omitting `c₁ = (commF, commH₁, commH₂)`. -/
  | round1 (commT : G₀)
  /-- Uncommitted round-2 query omitting `c₁, c₂`. -/
  | round2 (commT : G₀) (β γ : F)
  /-- Uncommitted round-3 query omitting `c₁, c₂, c₃`. -/
  | round3 (commT : G₀) (β γ v : F)
  deriving DecidableEq

/-- Random-oracle specification for uncommitted-challenge queries returning uniform `F × F`. -/
abbrev UncommittedFSPlookupROSpec (G₀ F : Type) : UncommittedFSPlookupQuery G₀ F → Type :=
  fun _ => F × F

/-- Static challenges `(β, γ, v, ζ)` derived solely from the public table commitment without
hashing any prover commitments. -/
structure UncommittedFSChallenges (F : Type) where
  /-- Round-1 grand-product challenge `β`. -/
  β : F
  /-- Round-1 grand-product challenge `γ`. -/
  γ : F
  /-- Round-2 aggregation challenge `v`. -/
  v : F
  /-- Round-3 KZG evaluation challenge `ζ`. -/
  ζ : F

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Uncommitted / static challenge derivation omitting all prover commitments `(c₁, c₂, c₃)` while
retaining `commT` (not Bernhard-Pereira-Warinschi weak Fiat-Shamir). -/
noncomputable def uncommittedFSPlookupKZGChalROM (commT : P.G₀.Carrier desc) :
    ProbOracleComp (UncommittedFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (UncommittedFSChallenges (ZMod (P.G₀.order desc))) := do
  let bg ← ProbOracleComp.query (.round1 commT)
  let vPair ← ProbOracleComp.query (.round2 commT bg.1 bg.2)
  let zPair ← ProbOracleComp.query (.round3 commT bg.1 bg.2 vPair.1)
  return ⟨bg.1, bg.2, vPair.1, zPair.1⟩

/-- Explicit 3-query uncommitted-challenge forging prover: queries static `(β, γ, v, ζ)` from
`commT` before committing to any polynomial, then builds a degree-`≤ 1` witness `fPoly` satisfying
`fPoly(ζ) = -γ` and `fPoly(ω ^ i₁) = yBad ∉ Set.range t`, paired with `h₁ = h₂ = -γ`, `Z = 1`,
`Q = 0`, and honest KZG commitments/openings. -/
noncomputable def uncommittedFSForgeProver (srs : KZGSRS P desc tSrs) {d : ℕ} (hd : 1 ≤ d)
    (htSrs : d + 1 ≤ tSrs) (ω : ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) (yBad : ZMod (P.G₀.order desc)) :
    ProbOracleComp (UncommittedFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc)) := do
  let tPoly := plookupInterp d ω t
  let commT := kzgCommit srs tPoly
  let chal ← uncommittedFSPlookupKZGChalROM commT
  let γ := chal.γ
  let ζ := chal.ζ
  let i₁ : Fin (d + 1) := if ζ = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let fPoly : Polynomial (ZMod (P.G₀.order desc)) :=
    C (-γ) + C ((yBad + γ) * (ω ^ i₁.val - ζ)⁻¹) * (X - C ζ)
  let h₁Poly : Polynomial (ZMod (P.G₀.order desc)) := C (-γ)
  let h₂Poly : Polynomial (ZMod (P.G₀.order desc)) := C (-γ)
  let zPoly : Polynomial (ZMod (P.G₀.order desc)) := 1
  let qPoly : Polynomial (ZMod (P.G₀.order desc)) := 0
  have hf_deg : fPoly.natDegree ≤ tSrs := by
    have h1 : fPoly.natDegree ≤ 1 := by
      unfold fPoly
      nat_degree
    omega
  return {
    fPoly := ⟨fPoly, hf_deg⟩
    h₁Poly := ⟨h₁Poly, by simp [h₁Poly]⟩
    h₂Poly := ⟨h₂Poly, by simp [h₂Poly]⟩
    zPoly := ⟨zPoly, by simp [zPoly]⟩
    qPoly := ⟨qPoly, by simp [qPoly]⟩
    evals := plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
    opens := plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  }

/-- Cheating `Game` for uncommitted / static-challenge KZG-Plookup: runs `pf ← prover`, derives
uncommitted challenges via `uncommittedFSPlookupKZGChalROM`, checks `plookupKZGVerify` on the
committed proof, checks that `pf.fPoly` evaluates outside `Set.range t` at some witness node, and
checks that `plookupKZGExtract` returns `none` (zero trapdoor extraction). -/
noncomputable def uncommittedFSPlookupKZGCheatGame (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (prover : ProbOracleComp
      (UncommittedFSPlookupROSpec (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)))
      (FSPlookupAlgProof tSrs (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω t
  let commT := kzgCommit srs tPoly
  (ProbOracleComp.runWith
    (memoize fun _ : UncommittedFSPlookupQuery (P.G₀.Carrier desc) (ZMod (P.G₀.order desc)) =>
      PMF.uniformOfFintype (ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc)))
    (do
      let pf ← prover
      let chal ← uncommittedFSPlookupKZGChalROM commT
      let comms := plookupKZGCommit srs pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val
        pf.zPoly.val pf.qPoly.val
      let ok := plookupKZGVerify srs d ω chal.β chal.γ chal.v chal.ζ comms pf.evals pf.opens
      return @decide (ok = true ∧
        (∃ i : Fin (d + 1), pf.fPoly.val.eval (ω ^ i.val) ∉ Set.range t) ∧
        plookupKZGExtract srs ω chal.ζ pf.fPoly.val tPoly pf.h₁Poly.val pf.h₂Poly.val pf.zPoly.val
          pf.qPoly.val pf.evals pf.opens = none) (Classical.propDecidable _))
    []).map Prod.fst

private theorem uncommittedFS_forged_verify (τ : ZMod (P.G₀.order desc)) {d : ℕ} (hd : 1 ≤ d)
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) {yBad : ZMod (P.G₀.order desc)}
    (hyBad : yBad ∉ Set.range t) (β γ v ζ : ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    let i₁ : Fin (d + 1) := if ζ = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let fPoly : Polynomial (ZMod (P.G₀.order desc)) :=
      C (-γ) + C ((yBad + γ) * (ω ^ i₁.val - ζ)⁻¹) * (X - C ζ)
    plookupKZGVerify srs d ω β γ v ζ
        (plookupKZGCommit srs fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
        (plookupKZGEvals ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
        (plookupKZGOpen srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0) = true ∧
      (∃ i : Fin (d + 1), fPoly.eval (ω ^ i.val) ∉ Set.range t) ∧
      plookupKZGExtract srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0
        (plookupKZGEvals ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0)
        (plookupKZGOpen srs ω ζ fPoly (plookupInterp d ω t) (C (-γ)) (C (-γ)) 1 0) = none := by
  intro srs i₁ fPoly
  have hi₁_ne : ω ^ i₁.val ≠ ζ := by
    dsimp only [i₁]
    split_ifs with hζ1
    · subst hζ1
      intro h1
      have h01 := hω.pow_inj (by omega : 1 < d + 2) (by omega : 0 < d + 2) (by simpa using h1)
      omega
    · simpa using Ne.symm hζ1
  have hf_deg : fPoly.natDegree ≤ tSrs := by
    have h1 : fPoly.natDegree ≤ 1 := by
      unfold fPoly
      nat_degree
    omega
  have hf_eval_i₁ : fPoly.eval (ω ^ i₁.val) = yBad := by
    simp only [fPoly, eval_add, eval_mul, eval_C, eval_sub, eval_X]
    rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hi₁_ne), mul_one]
    ring
  refine ⟨?_, ⟨i₁, hf_eval_i₁ ▸ hyBad⟩, by
    simp [plookupKZGExtract, plookupForgedSlotExtract, plookupKZGEvals]⟩
  rw [plookupKZGVerify_honest_iff τ d ω β γ v ζ hf_deg
    ((natDegree_plookupInterp_le t).trans htSrs) (by simp) (by simp) (by simp) (by simp),
    eval_plookupAggPoly]
  simp only [show fPoly.eval ζ = -γ by simp [fPoly], eval_C, eval_one, eval_zero, zero_mul,
    sub_self, mul_zero, add_zero, zero_add, add_neg_cancel]
  rw [show γ * (1 + β) + -γ + β * -γ = 0 by ring]
  ring

/-- **Uncommitted-challenge soundness failure (`Game.advantage = 1`)**: when all prover commitments
`(c₁, c₂, c₃)` are omitted from the hash deriving `(β, γ, v, ζ)` while retaining `commT` (static /
uncommitted challenges, not Bernhard-Pereira-Warinschi weak Fiat-Shamir which omits the public
statement), for any `1 ≤ d`, `d + 1 ≤ tSrs`, primitive `(d + 2)`-th root `ω`, and any out-of-table
value `yBad ∉ Set.range t`, the explicit 3-query prover `uncommittedFSForgeProver` produces a
degree-`≤ 1` invalid witness that verifies with `plookupKZGExtract = none` and exact
`Game.advantage = 1` in `uncommittedFSPlookupKZGCheatGame`. -/
theorem uncommittedFSPlookupKZG_forge_advantage_eq_one (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    (hd : 1 ≤ d) {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2))
    (htSrs : d + 1 ≤ tSrs) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    {yBad : ZMod (P.G₀.order desc)} (hyBad : yBad ∉ Set.range t) :
    let srs := KZGSRS.setup P desc tSrs τ
    (uncommittedFSForgeProver srs hd htSrs ω t yBad).IsQueryBounded 3 ∧
      Game.advantage
        (uncommittedFSPlookupKZGCheatGame (tSrs := tSrs) τ ω t
          (uncommittedFSForgeProver srs hd htSrs ω t yBad))
        (PMF.pure false) = 1 := by
  intro srs
  have hQ3 : (uncommittedFSForgeProver srs hd htSrs ω t yBad).IsQueryBounded 3 :=
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).bind fun _ => .pure _ 0
  refine ⟨hQ3, ?_⟩
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff,
    uncommittedFSPlookupKZGCheatGame, PMF.map_eq_pure_iff]
  rintro ⟨b, cEnd⟩ hrun
  simp only [uncommittedFSForgeProver, uncommittedFSPlookupKZGChalROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hrun
  supp_cases hrun with ⟨⟨pf, cP⟩, hP, ⟨chal, cV⟩, hV, rfl, rfl⟩
  rcases hP with ⟨⟨chal1, c3⟩, hC1, hpf⟩
  rcases Prod.mk.inj hpf with ⟨rfl, rfl⟩
  rcases hC1 with ⟨⟨bg1, c1⟩, hm1, ⟨v1, c2⟩, hm2, ⟨z1, c3'⟩, hm3, hch1⟩
  rcases Prod.mk.inj hch1 with ⟨rfl, rfl⟩
  rcases hV with ⟨⟨bg2, c4⟩, hm4, ⟨v2, c5⟩, hm5, ⟨z2, c6⟩, hm6, hch2⟩
  rcases Prod.mk.inj hch2 with ⟨rfl, rfl⟩
  obtain ⟨hlu1, _, _⟩ := RandomOracle.mem_support_memoize_lookup _ _ hm1
  obtain ⟨hlu2, hpres2, _⟩ := RandomOracle.mem_support_memoize_lookup _ _ hm2
  obtain ⟨hlu3, hpres3, _⟩ := RandomOracle.mem_support_memoize_lookup _ _ hm3
  rw [memoize_of_some _ _ _ _ (hpres3 _ _ (hpres2 _ _ hlu1)), PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm4
  rcases hm4 with ⟨rfl, rfl⟩
  rw [memoize_of_some _ _ _ _ (hpres3 _ _ hlu2), PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm5
  rcases hm5 with ⟨rfl, rfl⟩
  rw [memoize_of_some _ _ _ _ hlu3, PMF.monad_pure_eq_pure,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hm6
  rcases hm6 with ⟨rfl, rfl⟩
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr
    (uncommittedFS_forged_verify τ hd hω htSrs t hyBad bg2.1 bg2.2 v2.1 z2.1)

end UncommittedChallengesAttack

end Cslib.Crypto.Protocols.Plookup
