/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.RealizePPT

/-!
# KZG Compilation and `q`-SDH Transcript Binding for Plookup

Compiles the multiplicative-subgroup Plookup Polynomial IOP
(`CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP`, motivated by [GabizonWilliamson2020]) with
the single-point KZG polynomial commitment scheme (`CslibFrontier.Crypto.Protocols.KZG`,
[KateZaveruchaGoldberg2010]), and reduces word-level Plookup KZG transcript evaluation binding to
the `q`-Strong Diffie–Hellman assumption `Cslib.Crypto.BonehBoyenSig.QSDHHard` (Boneh–Boyen
2004/2008):

1. **Algebraic KZG compilation (`plookupKZGCommit`, `plookupKZGEvals`, `plookupKZGOpen`,
   `plookupKZGVerify`, `plookupKZG_complete`)**: commits to the six Plookup polynomials
   `(f, t, h₁, h₂, Z, Q)` under `KZGSRS`, opens all ten evaluations at `ζ` and `ω * ζ`, verifies all
   ten pairing equations together with `plookupCheckEq`, and proves zero-error completeness whenever
   `∀ i, f i ∈ Set.range t`, `IsPrimitiveRoot ω (d + 2)`, and `2 * d + 2 ≤ tSrs`.
2. **Evaluation check or trapdoor extraction (`plookupKZGExtract`,
   `plookupKZGVerify_evalCheck_or_extractTrapdoor`)**: for any verifying KZG-compiled Plookup proof
   against honest commitments to degree-`≤ tSrs` polynomials, either the committed polynomials
   satisfy the subgroup quotient identity at `ζ`, or the explicit `τ`-free extractor
   `plookupKZGExtract` (which reads only the SRS, the committed polynomials, and the proof) returns
   `some (z, w)` with `τ ≠ z`, `w = (τ - z)⁻¹ • g₀`, and `e(w, [τ]₁ - z • g₁) = g_T`.
3. **Known-polynomial escape probability (`plookupKZGEscape`, `plookupKZG_escape_prob_le`)**: for
   fixed `(fPoly, tPoly, h₁Poly, h₂Poly)` of degree `≤ tSrs` with some `fPoly(ω ^ i)` outside the
   table values `tPoly(ω ^ k)`, adaptive degree-`≤ tSrs` strategies `zStrat β γ` and `qStrat β γ v`,
   and arbitrary evaluation and opening strategies, the probability over uniform `(β, γ, v, ζ)`
   that `plookupKZGVerify` accepts without `plookupKZGExtract` returning a valid shifted-trapdoor
   witness is at most `(4 * d + 3 * tSrs + 8) / q`, by `plookupIOP_sound_le` at `D = tSrs`.
4. **Known-polynomial soundness experiment (`PlookupKZGProver`, `plookupKZGCheat`,
   `plookupKZGExtractWin`, `plookupKZG_cheat_prob_le_add_extractWin_prob`)**: for a public table
   `t` and a prover whose messages are functions of the structured reference string and that
   commits by naming polynomials of degree `≤ tSrs`, over a uniform trapdoor and uniform challenges
   the probability that the verifier accepts although the prover's witness polynomial has a
   subgroup evaluation outside `Set.range t` is at most `(4 * d + 3 * tSrs + 8) / q` plus the
   probability that `plookupKZGExtract` returns a shifted trapdoor.
5. **Word-level strict-PPT reduction to `QSDHHard` (`plookupKZGTranscriptBindGame`,
   `plookupTranscriptToQSDH`, `isPPT_plookupTranscriptToQSDH`,
   `succProbability_plookupKZGTranscriptBindGame_le_qsdhGame`,
   `negligible_plookupKZGTranscriptBindGame_of_qsdhHard`)**: exact zero-loss uniform strict-PPT
   reduction showing that under `BonehBoyenSig.QSDHHard P setup`, no strict-PPT adversary can output
   two verifying ten-slot KZG opening transcripts against the same commitments that disagree modulo
   `q` on any evaluation slot.

## Scope

This module formalizes the KZG-compiled algebraic verifier, its completeness, an
evaluation-check-or-extraction step, a known-polynomial escape-probability bound and soundness
experiment, and word-level transcript evaluation binding under `BonehBoyenSig.QSDHHard`; no
primary-source theorem or section locators or `register_result` entry are claimed. These are
original steps toward soundness of the KZG-compiled Plookup argument (tracked in #13158), not that
soundness theorem itself: none of the extraction step, the escape-probability bound, the soundness
experiment and the binding reduction extracts a lookup witness from an arbitrary prover. Key
boundaries:

* Completeness (`plookupKZG_complete`) inherits the fixed-shape subgroup padding (`n = d + 1`,
  subgroup size `d + 2`) and nonzero grand-product denominator assumption from
  `plookupIOP_complete`.
* The extraction step (`plookupKZGVerify_evalCheck_or_extractTrapdoor`) and the escape-probability
  bound (`plookupKZG_escape_prob_le`) assume the prover's six commitments arise from known
  degree-`≤ tSrs` polynomials (knowledge soundness / algebraic group model extraction is out of
  scope). The escape-probability bound fixes the trapdoor `τ` and bounds only the event that the
  extractor fails; it is not a computational reduction to `q`-SDH.
* The soundness experiment (`plookupKZG_cheat_prob_le_add_extractWin_prob`) is a game-level bound
  over a uniform trapdoor in the same known-polynomial model: `PlookupKZGProver` is an unbounded
  deterministic function of the full bilateral `KZGSRS` (no efficiency requirement), bounding the
  cheating probability by `plookupKZGExtractWin` rather than a `q`-SDH advantage. See
  `CslibFrontier.Crypto.Protocols.Plookup.AGM` for the distinct interactive uniform strict-PPT
  reduction to `BonehBoyenSig.QSDHHard` over asymmetric single-point `PlookupKZGPublicInput`
  against `PlookupKZGAlgebraicProver` (#13158).
* The computational reduction (`negligible_plookupKZGTranscriptBindGame_of_qsdhHard`) proves
  evaluation binding for the ten-slot KZG opening transcript on `QSDHInput P` (powers `[τ^i]₀` and
  `[τ]₁`); interactive Fiat–Shamir compilation and zero-knowledge blinding are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupCommitments`,
  `Cslib.Crypto.Protocols.Plookup.PlookupEvaluations`,
  `Cslib.Crypto.Protocols.Plookup.PlookupOpenings`: structured commitment, evaluation, and KZG
  opening tuples for `(f, t, h₁, h₂, Z, Q)` at `(ζ, ω * ζ)`.
* `Cslib.Crypto.Protocols.Plookup.plookupCheckLHS`,
  `Cslib.Crypto.Protocols.Plookup.plookupCheckEq`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGCommit`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGEvals`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGOpen`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGVerify`: Plookup algebraic check equation, honest KZG
  prover, and KZG-compiled verifier.
* `Cslib.Crypto.Protocols.Plookup.plookupForgedSlotExtract`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGExtract`: `τ`-free shifted-trapdoor extractor that
  compares each opened value with the honest evaluation and pairs a forged opening with the honest
  one.
* `Cslib.Crypto.Protocols.Plookup.plookupKZGEscape`: the event that the compiled verifier accepts
  while `plookupKZGExtract` returns no valid shifted-trapdoor witness.
* `Cslib.Crypto.Protocols.Plookup.PlookupKZGProver`,
  `Cslib.Crypto.Protocols.Plookup.PlookupKZGProver.DegreeLE`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGCheat`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGExtractWin`: known-polynomial prover strategies as
  functions of the structured reference string, their degree bound, and the cheating and
  extraction events of the soundness experiment for a public table.
* `Cslib.Crypto.Protocols.Plookup.PlookupSlotWord`,
  `Cslib.Crypto.Protocols.Plookup.PlookupOpenWords`,
  `Cslib.Crypto.Protocols.Plookup.PlookupTranscriptBreak`,
  `Cslib.Crypto.Protocols.Plookup.PlookupKZGTranscriptBindAdversary`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGTranscriptBindGame`,
  `Cslib.Crypto.Protocols.Plookup.plookupTranscriptExtractQSDH`,
  `Cslib.Crypto.Protocols.Plookup.plookupTranscriptToQSDH`: word-level transcript-binding game, the
  deterministic extractor of a `q`-SDH candidate from a transcript break, and the uniform strict-PPT
  reduction to `BonehBoyenSig.qsdhGame`.

## Main results

* `Cslib.Crypto.Protocols.Plookup.plookupKZGVerify_honest_iff`: on honest commitments,
  evaluations and openings, the verifier accepts exactly when the quotient identity holds at `ζ`.
* `Cslib.Crypto.Protocols.Plookup.plookupKZG_complete_of_subgroupCheck`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZG_complete`: zero-error completeness of the KZG-compiled
  Plookup verifier.
* `Cslib.Crypto.Protocols.Plookup.plookupKZGVerify_evalCheck_or_extractTrapdoor`: a verifying
  proof against honest commitments either passes the quotient identity at `ζ` or makes
  `plookupKZGExtract` return a valid shifted trapdoor witness.
* `Cslib.Crypto.Protocols.Plookup.plookupKZG_escape_prob_le`: known-polynomial
  `(4 * d + 3 * tSrs + 8) / q` bound on the probability of `plookupKZGEscape` for a witness
  polynomial with an evaluation outside the table.
* `Cslib.Crypto.Protocols.Plookup.plookupKZG_cheat_prob_le_add_extractWin_prob`: over a uniform
  trapdoor and uniform challenges, the probability of `plookupKZGCheat` is at most
  `(4 * d + 3 * tSrs + 8) / q` plus the probability of `plookupKZGExtractWin`.
* `Cslib.Crypto.Protocols.Plookup.plookupTranscriptExtractQSDH_sound`: every winning transcript
  break extracts a valid `q`-SDH witness.
* `Cslib.Crypto.Protocols.Plookup.isPPT_plookupTranscriptToQSDH`,
  `Cslib.Crypto.Protocols.Plookup.succProbability_plookupKZGTranscriptBindGame_le_qsdhGame`,
  `Cslib.Crypto.Protocols.Plookup.negligible_plookupKZGTranscriptBindGame_of_qsdhHard`: uniform
  strict-PPT zero-loss reduction from Plookup KZG transcript binding to `BonehBoyenSig.QSDHHard`.

## References

Background references motivating the KZG-compiled Plookup construction and `q`-SDH binding reduction
(primary-source text was not inspected for theorem/section locators):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], ASIACRYPT 2010.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig
open Cslib.Crypto.Protocols.KZG Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PolynomialIOP (GrandProdChallenges)
open scoped BigOperators ENNReal NNReal

/-! ### Algebraic KZG Compilation -/

section AlgebraicKZG

/-- KZG commitments to the six Plookup polynomials `(f, t, h₁, h₂, Z, Q)`. -/
structure PlookupCommitments (G₀ : Type*) where
  /-- Commitment to witness polynomial `f`. -/
  commF : G₀
  /-- Commitment to lookup table polynomial `t`. -/
  commT : G₀
  /-- Commitment to first overlapping half `h₁` of the merged vector `s`. -/
  commH₁ : G₀
  /-- Commitment to second overlapping half `h₂` of the merged vector `s`. -/
  commH₂ : G₀
  /-- Commitment to grand-product accumulator polynomial `Z`. -/
  commZ : G₀
  /-- Commitment to subgroup quotient polynomial `Q`. -/
  commQ : G₀

/-- Claimed evaluations of the six Plookup polynomials at `ζ` and shifted point `ω * ζ`. -/
structure PlookupEvaluations (F : Type*) where
  /-- Claimed value `f(ζ)`. -/
  evalF : F
  /-- Claimed value `t(ζ)`. -/
  evalT : F
  /-- Claimed value `t(ω * ζ)`. -/
  evalTShift : F
  /-- Claimed value `h₁(ζ)`. -/
  evalH₁ : F
  /-- Claimed value `h₁(ω * ζ)`. -/
  evalH₁Shift : F
  /-- Claimed value `h₂(ζ)`. -/
  evalH₂ : F
  /-- Claimed value `h₂(ω * ζ)`. -/
  evalH₂Shift : F
  /-- Claimed value `Z(ζ)`. -/
  evalZ : F
  /-- Claimed value `Z(ω * ζ)`. -/
  evalZShift : F
  /-- Claimed value `Q(ζ)`. -/
  evalQ : F

/-- KZG opening proofs for the ten Plookup evaluations at `ζ` and `ω * ζ`. -/
structure PlookupOpenings (G₀ : Type*) where
  /-- Opening proof for `f(ζ)`. -/
  proofF : G₀
  /-- Opening proof for `t(ζ)`. -/
  proofT : G₀
  /-- Opening proof for `t(ω * ζ)`. -/
  proofTShift : G₀
  /-- Opening proof for `h₁(ζ)`. -/
  proofH₁ : G₀
  /-- Opening proof for `h₁(ω * ζ)`. -/
  proofH₁Shift : G₀
  /-- Opening proof for `h₂(ζ)`. -/
  proofH₂ : G₀
  /-- Opening proof for `h₂(ω * ζ)`. -/
  proofH₂Shift : G₀
  /-- Opening proof for `Z(ζ)`. -/
  proofZ : G₀
  /-- Opening proof for `Z(ω * ζ)`. -/
  proofZShift : G₀
  /-- Opening proof for `Q(ζ)`. -/
  proofQ : G₀

/-- Left-hand side of the Plookup algebraic check equation at challenge point `ζ`. -/
@[expose] noncomputable def plookupCheckLHS {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (e : PlookupEvaluations F) : F :=
  let l0 : F := (Lagrange.basis Finset.univ (plookupNodes d ω) 0).eval ζ
  let lLast : F := (Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ
  let p1 : F := l0 * (e.evalZ - 1)
  let p2 : F := (ζ - ω ^ (d + 1)) *
    (e.evalZ * (1 + β) * (γ + e.evalF) * (γ * (1 + β) + e.evalT + β * e.evalTShift) -
      e.evalZShift * (γ * (1 + β) + e.evalH₁ + β * e.evalH₁Shift) *
        (γ * (1 + β) + e.evalH₂ + β * e.evalH₂Shift))
  let p3 : F := lLast * (e.evalH₁ - e.evalH₂Shift)
  let p4 : F := lLast * (e.evalZ - 1)
  p1 + v * p2 + v ^ 2 * p3 + v ^ 3 * p4

/-- The Plookup algebraic check equation at challenge point `ζ` given claimed evaluations `e`. -/
noncomputable abbrev plookupCheckEq {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (e : PlookupEvaluations F) : Prop :=
  plookupCheckLHS d ω β γ v ζ e = e.evalQ * (ζ ^ (d + 2) - 1)

/-- Honest evaluation tuple of six Plookup polynomials at `ζ` and `ω * ζ`. -/
@[expose] def plookupKZGEvals {F : Type*} [Semiring F] (ω ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F) : PlookupEvaluations F where
  evalF := fPoly.eval ζ
  evalT := tPoly.eval ζ
  evalTShift := tPoly.eval (ω * ζ)
  evalH₁ := h₁Poly.eval ζ
  evalH₁Shift := h₁Poly.eval (ω * ζ)
  evalH₂ := h₂Poly.eval ζ
  evalH₂Shift := h₂Poly.eval (ω * ζ)
  evalZ := zPoly.eval ζ
  evalZShift := zPoly.eval (ω * ζ)
  evalQ := qPoly.eval ζ

/-- `plookupCheckEq` on honest evaluations `plookupKZGEvals` is equivalent to the aggregated
subgroup polynomial identity at `ζ`. -/
theorem plookupCheckEq_honest {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial F) :
    plookupCheckEq d ω β γ v ζ (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) ↔
      (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
        qPoly.eval ζ * (ζ ^ (d + 2) - 1) := by
  rw [eval_plookupAggPoly]
  rfl

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Honest KZG commitment tuple for six Plookup polynomials `(f, t, h₁, h₂, Z, Q)`. -/
@[expose] def plookupKZGCommit (srs : KZGSRS P desc tSrs)
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial (ZMod (P.G₀.order desc))) :
    PlookupCommitments (P.G₀.Carrier desc) where
  commF := kzgCommit srs fPoly
  commT := kzgCommit srs tPoly
  commH₁ := kzgCommit srs h₁Poly
  commH₂ := kzgCommit srs h₂Poly
  commZ := kzgCommit srs zPoly
  commQ := kzgCommit srs qPoly

/-- Honest KZG opening proofs for six Plookup polynomials at `ζ` and `ω * ζ`. -/
@[expose] noncomputable def plookupKZGOpen (srs : KZGSRS P desc tSrs)
    (ω ζ : ZMod (P.G₀.order desc))
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial (ZMod (P.G₀.order desc))) :
    PlookupOpenings (P.G₀.Carrier desc) where
  proofF := (kzgOpenSingle srs fPoly ζ).proof
  proofT := (kzgOpenSingle srs tPoly ζ).proof
  proofTShift := (kzgOpenSingle srs tPoly (ω * ζ)).proof
  proofH₁ := (kzgOpenSingle srs h₁Poly ζ).proof
  proofH₁Shift := (kzgOpenSingle srs h₁Poly (ω * ζ)).proof
  proofH₂ := (kzgOpenSingle srs h₂Poly ζ).proof
  proofH₂Shift := (kzgOpenSingle srs h₂Poly (ω * ζ)).proof
  proofZ := (kzgOpenSingle srs zPoly ζ).proof
  proofZShift := (kzgOpenSingle srs zPoly (ω * ζ)).proof
  proofQ := (kzgOpenSingle srs qPoly ζ).proof

/-- The KZG-compiled Plookup verifier: checks all ten single-point KZG openings under
`kzgVerifySingle srs` at `ζ` and `ω * ζ`, together with `plookupCheckEq`. -/
@[expose] noncomputable def plookupKZGVerify (srs : KZGSRS P desc tSrs)
    (d : ℕ) (ω β γ v ζ : ZMod (P.G₀.order desc))
    (comms : PlookupCommitments (P.G₀.Carrier desc))
    (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) : Bool :=
  kzgVerifySingle srs comms.commF ζ evals.evalF opens.proofF &&
  kzgVerifySingle srs comms.commT ζ evals.evalT opens.proofT &&
  kzgVerifySingle srs comms.commT (ω * ζ) evals.evalTShift opens.proofTShift &&
  kzgVerifySingle srs comms.commH₁ ζ evals.evalH₁ opens.proofH₁ &&
  kzgVerifySingle srs comms.commH₁ (ω * ζ) evals.evalH₁Shift opens.proofH₁Shift &&
  kzgVerifySingle srs comms.commH₂ ζ evals.evalH₂ opens.proofH₂ &&
  kzgVerifySingle srs comms.commH₂ (ω * ζ) evals.evalH₂Shift opens.proofH₂Shift &&
  kzgVerifySingle srs comms.commZ ζ evals.evalZ opens.proofZ &&
  kzgVerifySingle srs comms.commZ (ω * ζ) evals.evalZShift opens.proofZShift &&
  kzgVerifySingle srs comms.commQ ζ evals.evalQ opens.proofQ &&
  decide (plookupCheckEq d ω β γ v ζ evals)

/-- On the honest commitments, evaluations and openings of six degree-`≤ tSrs` polynomials,
`plookupKZGVerify` accepts exactly when the aggregated subgroup quotient identity holds at `ζ`. -/
theorem plookupKZGVerify_honest_iff (τ : ZMod (P.G₀.order desc))
    (d : ℕ) (ω β γ v ζ : ZMod (P.G₀.order desc))
    {fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial (ZMod (P.G₀.order desc))}
    (hf : fPoly.natDegree ≤ tSrs) (ht : tPoly.natDegree ≤ tSrs)
    (hh₁ : h₁Poly.natDegree ≤ tSrs) (hh₂ : h₂Poly.natDegree ≤ tSrs)
    (hz : zPoly.natDegree ≤ tSrs) (hq : qPoly.natDegree ≤ tSrs) :
    plookupKZGVerify (KZGSRS.setup P desc tSrs τ) d ω β γ v ζ
        (plookupKZGCommit (KZGSRS.setup P desc tSrs τ) fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGOpen (KZGSRS.setup P desc tSrs τ) ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) =
          true ↔
      (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
        qPoly.eval ζ * (ζ ^ (d + 2) - 1) := by
  rw [← plookupCheckEq_honest]
  simp only [plookupKZGVerify, plookupKZGCommit, plookupKZGOpen, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [plookupKZGEvals, kzgVerifySingle_openSingle τ hf, kzgVerifySingle_openSingle τ ht,
    kzgVerifySingle_openSingle τ hh₁, kzgVerifySingle_openSingle τ hh₂,
    kzgVerifySingle_openSingle τ hz, kzgVerifySingle_openSingle τ hq, true_and]

/-- Completeness of `plookupKZGVerify` for any six degree-`≤ tSrs` polynomials satisfying
`PlookupSubgroupCheck` with honest quotient `qPoly = plookupQuotPoly ...`. -/
theorem plookupKZG_complete_of_subgroupCheck (τ : ZMod (P.G₀.order desc))
    (d : ℕ) (ω β γ v ζ : ZMod (P.G₀.order desc))
    {fPoly tPoly h₁Poly h₂Poly zPoly : Polynomial (ZMod (P.G₀.order desc))}
    (hf : fPoly.natDegree ≤ tSrs) (ht : tPoly.natDegree ≤ tSrs)
    (hh₁ : h₁Poly.natDegree ≤ tSrs) (hh₂ : h₂Poly.natDegree ≤ tSrs)
    (hz : zPoly.natDegree ≤ tSrs)
    (hq : (plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ tSrs)
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    let srs := KZGSRS.setup P desc tSrs τ
    let qPoly := plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly
    plookupKZGVerify srs d ω β γ v ζ
      (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      (plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      (plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  intro srs qPoly
  refine (plookupKZGVerify_honest_iff τ d ω β γ v ζ hf ht hh₁ hh₂ hz hq).mpr ?_
  have hmul := congrArg (Polynomial.eval ζ) (plookupQuotPoly_mul_vanishing (v := v) hchk)
  simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using hmul.symm

/-- Completeness of `plookupKZGVerify` for an explicit merged vector `s` satisfying
`plookupLHS f t = plookupRHS s`. -/
theorem plookupKZG_complete_of_polyIdentity (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)} (hs : plookupLHS f t = plookupRHS s)
    (β γ v ζ : ZMod (P.G₀.order desc))
    (hden : ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) :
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
      (plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  intro srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  have hd1 : d + 1 ≤ tSrs := by omega
  have hfD : fPoly.natDegree ≤ d + 1 := natDegree_plookupInterp_le _
  have htD : tPoly.natDegree ≤ d + 1 := natDegree_plookupInterp_le _
  have hh₁D : h₁Poly.natDegree ≤ d + 1 := natDegree_plookupInterp_le _
  have hh₂D : h₂Poly.natDegree ≤ d + 1 := natDegree_plookupInterp_le _
  have hzD : zPoly.natDegree ≤ d + 1 := natDegree_plookupInterp_le _
  have hqD : qPoly.natDegree ≤ tSrs :=
    (natDegree_plookupQuotPoly_le β γ v hfD htD hh₁D hh₂D hzD).trans htSrs
  exact plookupKZG_complete_of_subgroupCheck τ d ω β γ v ζ
    (hfD.trans hd1) (htD.trans hd1) (hh₁D.trans hd1) (hh₂D.trans hd1) (hzD.trans hd1) hqD
    (plookupIOP_complete_of_polyIdentity hω hs β γ v hden).1

/-- **KZG-Compiled Plookup Completeness**: whenever every entry of `f : Fin (d + 1) → ZMod q` lies
in `Set.range t` (for `t : Fin (d + 2) → ZMod q`), `ω` is a primitive `(d + 2)`-th root of unity,
and `2 * d + 2 ≤ tSrs`, there exists a merged vector `s` whose honest KZG commitments, evaluations,
and openings verify under `plookupKZGVerify` with zero error for all challenges `(β, γ, v, ζ)` with
nonzero grand-product denominators. -/
theorem plookupKZG_complete (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc),
      ∀ (β γ v ζ : ZMod (P.G₀.order desc)),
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
          (plookupKZGOpen srs ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  exact ⟨s, plookupKZG_complete_of_polyIdentity τ hω htSrs hs⟩

/-- **Forged-Evaluation Shifted-Trapdoor Extraction**: if a prover supplies a verifying KZG opening
`(z, y', π')` with `y' ≠ p.eval z` against an honest commitment `kzgCommit srs p` (`p.natDegree ≤
tSrs`), then `kzgExtractTrapdoor` yields `(τ - z)⁻¹ • g₀` with `τ ≠ z` and pairing witness
`e(w, [τ]₁ - z • g₁) = g_T`. -/
private theorem plookupKZG_extractTrapdoor_of_forgedEval (τ : ZMod (P.G₀.order desc))
    {p : Polynomial (ZMod (P.G₀.order desc))} (hp : p.natDegree ≤ tSrs)
    {z y' : ZMod (P.G₀.order desc)} {π' : P.G₀.Carrier desc} (hne : y' ≠ p.eval z)
    (hver : kzgVerifySingle (KZGSRS.setup P desc tSrs τ)
      (kzgCommit (KZGSRS.setup P desc tSrs τ) p) z y' π' = true) :
    let srs := KZGSRS.setup P desc tSrs τ
    let w := kzgExtractTrapdoor y' π' (p.eval z) (kzgOpenSingle srs p z).proof
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
      P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc :=
  extractTrapdoor_of_equivocation τ (kzgCommit (KZGSRS.setup P desc tSrs τ) p) z y' π'
    (p.eval z) (kzgOpenSingle (KZGSRS.setup P desc tSrs τ) p z).proof hne hver
    (kzgVerifySingle_openSingle τ hp z)

/-- Shifted-trapdoor candidate from one opened slot `(z, y, π)` of the committed polynomial `p`:
`none` when `y` is the honest value `p.eval z`, and otherwise `z` together with
`kzgExtractTrapdoor` applied to `(y, π)` and the honest opening `kzgOpenSingle srs p z`. Reads only
the SRS, `p`, and the opening; never the trapdoor `τ`. -/
@[expose] noncomputable def plookupForgedSlotExtract (srs : KZGSRS P desc tSrs)
    (p : Polynomial (ZMod (P.G₀.order desc))) (z y : ZMod (P.G₀.order desc))
    (π : P.G₀.Carrier desc) : Option (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  if y = p.eval z then none
  else some (z, kzgExtractTrapdoor y π (p.eval z) (kzgOpenSingle srs p z).proof)

/-- `τ`-free shifted-trapdoor extractor for a KZG-compiled Plookup proof `(evals, opens)` against
the committed polynomials `(f, t, h₁, h₂, Z, Q)`: returns `plookupForgedSlotExtract` of the first
forged slot in the order `f(ζ), t(ζ), t(ωζ), h₁(ζ), h₁(ωζ), h₂(ζ), h₂(ωζ), Z(ζ), Z(ωζ), Q(ζ)`, or
`none` when every opened value is honest. -/
@[expose] noncomputable def plookupKZGExtract (srs : KZGSRS P desc tSrs)
    (ω ζ : ZMod (P.G₀.order desc))
    (fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial (ZMod (P.G₀.order desc)))
    (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) :
    Option (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  (plookupForgedSlotExtract srs fPoly ζ evals.evalF opens.proofF).or <|
  (plookupForgedSlotExtract srs tPoly ζ evals.evalT opens.proofT).or <|
  (plookupForgedSlotExtract srs tPoly (ω * ζ) evals.evalTShift opens.proofTShift).or <|
  (plookupForgedSlotExtract srs h₁Poly ζ evals.evalH₁ opens.proofH₁).or <|
  (plookupForgedSlotExtract srs h₁Poly (ω * ζ) evals.evalH₁Shift opens.proofH₁Shift).or <|
  (plookupForgedSlotExtract srs h₂Poly ζ evals.evalH₂ opens.proofH₂).or <|
  (plookupForgedSlotExtract srs h₂Poly (ω * ζ) evals.evalH₂Shift opens.proofH₂Shift).or <|
  (plookupForgedSlotExtract srs zPoly ζ evals.evalZ opens.proofZ).or <|
  (plookupForgedSlotExtract srs zPoly (ω * ζ) evals.evalZShift opens.proofZShift).or <|
  plookupForgedSlotExtract srs qPoly ζ evals.evalQ opens.proofQ

/-- Step toward KZG-compiled Plookup soundness (#13158), not that soundness theorem: whenever
`plookupKZGVerify` accepts a proof `(evals, opens)` against honest commitments to degree-`≤ tSrs`
polynomials `(fPoly, tPoly, h₁Poly, h₂Poly, zPoly, qPoly)`, either the committed polynomials
satisfy the aggregated subgroup quotient identity at `ζ`, or the `τ`-free extractor
`plookupKZGExtract` returns `some (z, w)` with `τ ≠ z`, `w = (τ - z)⁻¹ • g₀`, and
`e(w, [τ]₁ - z • g₁) = g_T`. It assumes the commitments come from known polynomials. -/
theorem plookupKZGVerify_evalCheck_or_extractTrapdoor (τ : ZMod (P.G₀.order desc))
    (d : ℕ) (ω β γ v ζ : ZMod (P.G₀.order desc))
    {fPoly tPoly h₁Poly h₂Poly zPoly qPoly : Polynomial (ZMod (P.G₀.order desc))}
    (hf : fPoly.natDegree ≤ tSrs) (ht : tPoly.natDegree ≤ tSrs)
    (hh₁ : h₁Poly.natDegree ≤ tSrs) (hh₂ : h₂Poly.natDegree ≤ tSrs)
    (hz : zPoly.natDegree ≤ tSrs) (hq : qPoly.natDegree ≤ tSrs)
    {evals : PlookupEvaluations (ZMod (P.G₀.order desc))}
    {opens : PlookupOpenings (P.G₀.Carrier desc)}
    (hver : plookupKZGVerify (KZGSRS.setup P desc tSrs τ) d ω β γ v ζ
      (plookupKZGCommit (KZGSRS.setup P desc tSrs τ) fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      evals opens = true) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
        qPoly.eval ζ * (ζ ^ (d + 2) - 1) ∨
      ∃ (z : ZMod (P.G₀.order desc)) (w : P.G₀.Carrier desc),
        plookupKZGExtract (KZGSRS.setup P desc tSrs τ) ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
            evals opens = some (z, w) ∧
          τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
          P.pair desc w ((KZGSRS.setup P desc tSrs τ).g1Tau - z • P.G₁.generator desc) =
            P.GT.generator desc := by
  unfold plookupKZGVerify plookupKZGCommit at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  rcases hver with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvF, hvT⟩, hvTs⟩, hvH₁⟩, hvH₁s⟩, hvH₂⟩, hvH₂s⟩, hvZ⟩, hvZs⟩, hvQ⟩, hchk⟩
  by_cases h1 : evals.evalF = fPoly.eval ζ
  swap
  · refine Or.inr ⟨ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hf h1 hvF⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1]
  by_cases h2 : evals.evalT = tPoly.eval ζ
  swap
  · refine Or.inr ⟨ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ ht h2 hvT⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2]
  by_cases h3 : evals.evalTShift = tPoly.eval (ω * ζ)
  swap
  · refine Or.inr ⟨ω * ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ ht h3 hvTs⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3]
  by_cases h4 : evals.evalH₁ = h₁Poly.eval ζ
  swap
  · refine Or.inr ⟨ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hh₁ h4 hvH₁⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4]
  by_cases h5 : evals.evalH₁Shift = h₁Poly.eval (ω * ζ)
  swap
  · refine Or.inr ⟨ω * ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hh₁ h5 hvH₁s⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4, h5]
  by_cases h6 : evals.evalH₂ = h₂Poly.eval ζ
  swap
  · refine Or.inr ⟨ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hh₂ h6 hvH₂⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4, h5, h6]
  by_cases h7 : evals.evalH₂Shift = h₂Poly.eval (ω * ζ)
  swap
  · refine Or.inr ⟨ω * ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hh₂ h7 hvH₂s⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4, h5, h6, h7]
  by_cases h8 : evals.evalZ = zPoly.eval ζ
  swap
  · refine Or.inr ⟨ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hz h8 hvZ⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4, h5, h6, h7, h8]
  by_cases h9 : evals.evalZShift = zPoly.eval (ω * ζ)
  swap
  · refine Or.inr ⟨ω * ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hz h9 hvZs⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases h10 : evals.evalQ = qPoly.eval ζ
  swap
  · refine Or.inr ⟨ζ, _, ?_, plookupKZG_extractTrapdoor_of_forgedEval τ hq h10 hvQ⟩
    simp [plookupKZGExtract, plookupForgedSlotExtract, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  left
  have heq : evals = plookupKZGEvals ω ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly := by
    cases evals
    simp only [plookupKZGEvals, PlookupEvaluations.mk.injEq]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  rw [heq] at hchk
  exact (plookupCheckEq_honest d ω β γ v ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly).mp hchk

/-- Event predicate for `plookupKZG_escape_prob_le`: at challenges `ch`, `plookupKZGVerify` accepts
the proof `(evals ch, opens ch)` against the honest commitments to
`(fPoly, tPoly, h₁Poly, h₂Poly, zStrat ch.β ch.γ, qStrat ch.β ch.γ ch.α)`, while the `τ`-free
extractor `plookupKZGExtract` does not return a valid shifted-trapdoor witness `(z, w)`. -/
@[expose] def plookupKZGEscape (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) (d : ℕ)
    (ω : ZMod (P.G₀.order desc))
    (fPoly tPoly h₁Poly h₂Poly : Polynomial (ZMod (P.G₀.order desc)))
    (zStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (qStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (evals : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      PlookupOpenings (P.G₀.Carrier desc))
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) : Prop :=
  let srs := KZGSRS.setup P desc tSrs τ
  let zPoly := zStrat ch.β ch.γ
  let qPoly := qStrat ch.β ch.γ ch.α
  plookupKZGVerify srs d ω ch.β ch.γ ch.α ch.ζ
      (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly) (evals ch) (opens ch) = true ∧
    ∀ z w, plookupKZGExtract srs ω ch.ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
        (evals ch) (opens ch) = some (z, w) →
      ¬ (τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
        P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc)

/-- Known-polynomial step toward KZG-compiled Plookup soundness (#13158), not that soundness
theorem: it assumes that the prover's commitments are the honest commitments to known polynomials
of degree at most `tSrs`, the only degree bound an SRS representation gives. Fix
`(fPoly, tPoly, h₁Poly, h₂Poly)` such that some subgroup evaluation `fPoly(ω ^ i)`,
`i : Fin (d + 1)`, is not among the table values `tPoly(ω ^ k)`, `k : Fin (d + 2)`. Then for all
adaptive strategies `zStrat β γ` and `qStrat β γ v` and all evaluation and opening strategies
`evals ch` and `opens ch`, the probability over uniform challenges `ch` that `plookupKZGVerify`
accepts without `plookupKZGExtract` returning a valid shifted-trapdoor witness
(`plookupKZGEscape`) is at most `(4 * d + 3 * tSrs + 8) / q`, by `plookupIOP_sound_le` at
`D = tSrs`. -/
theorem plookupKZG_escape_prob_le (τ : ZMod (P.G₀.order desc)) {d : ℕ}
    {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    {fPoly tPoly h₁Poly h₂Poly : Polynomial (ZMod (P.G₀.order desc))}
    (hf : fPoly.natDegree ≤ tSrs) (ht : tPoly.natDegree ≤ tSrs)
    (hh₁ : h₁Poly.natDegree ≤ tSrs) (hh₂ : h₂Poly.natDegree ≤ tSrs)
    (zStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (hz : ∀ β γ, (zStrat β γ).natDegree ≤ tSrs)
    (qStrat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (hq : ∀ β γ v, (qStrat β γ v).natDegree ≤ tSrs)
    (evals : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      PlookupOpenings (P.G₀.Carrier desc))
    (hbad : ∃ i : Fin (d + 1),
      fPoly.eval (ω ^ i.val) ∉ Set.range fun k : Fin (d + 2) => tPoly.eval (ω ^ k.val)) :
    (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)))).toOuterMeasure
        {ch | plookupKZGEscape tSrs τ d ω fPoly tPoly h₁Poly h₂Poly zStrat qStrat evals opens
          ch} ≤
      ((4 * d + 3 * tSrs + 8 : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  have hsound := plookupIOP_sound_le hω htSrs hf ht hh₁ hh₂ zStrat hz qStrat
    (fun β γ v => (Nat.add_le_add_right (hq β γ v) _).trans (by omega)) hbad
  rw [ZMod.card] at hsound
  refine (MeasureTheory.measure_mono fun ch hesc => ?_).trans hsound
  obtain ⟨hver, hno⟩ := hesc
  rcases plookupKZGVerify_evalCheck_or_extractTrapdoor τ d ω ch.β ch.γ ch.α ch.ζ hf ht hh₁ hh₂
    (hz ch.β ch.γ) (hq ch.β ch.γ ch.α) hver with hid | ⟨z, w, hext, htrap⟩
  · exact hid
  · exact absurd htrap (hno z w hext)

/-- A prover for the KZG-compiled Plookup argument in the known-polynomial model. Every message is
a function of the structured reference string and of the challenges received so far, with no
efficiency requirement. The three commitment messages are polynomials: the prover's commitments are
the honest KZG commitments to them. -/
structure PlookupKZGProver (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ) where
  /-- Witness polynomial `f`, sent before `(β, γ)`. -/
  fPoly : KZGSRS P desc tSrs → Polynomial (ZMod (P.G₀.order desc))
  /-- First merged-half polynomial `h₁`, sent before `(β, γ)`. -/
  h₁Poly : KZGSRS P desc tSrs → Polynomial (ZMod (P.G₀.order desc))
  /-- Second merged-half polynomial `h₂`, sent before `(β, γ)`. -/
  h₂Poly : KZGSRS P desc tSrs → Polynomial (ZMod (P.G₀.order desc))
  /-- Grand-product polynomial `Z`, sent after `(β, γ)`. -/
  zPoly : KZGSRS P desc tSrs → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
    Polynomial (ZMod (P.G₀.order desc))
  /-- Quotient polynomial `Q`, sent after `(β, γ)` and the aggregation challenge. -/
  qPoly : KZGSRS P desc tSrs → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
    ZMod (P.G₀.order desc) → Polynomial (ZMod (P.G₀.order desc))
  /-- Claimed evaluations, sent after the evaluation point `ζ`. -/
  evals : KZGSRS P desc tSrs → GrandProdChallenges (ZMod (P.G₀.order desc)) →
    PlookupEvaluations (ZMod (P.G₀.order desc))
  /-- Opening proofs, sent after the evaluation point `ζ`. -/
  opens : KZGSRS P desc tSrs → GrandProdChallenges (ZMod (P.G₀.order desc)) →
    PlookupOpenings (P.G₀.Carrier desc)

/-- Every polynomial that the prover names has degree at most `tSrs`, so that its honest KZG
commitment represents it over the powers in the structured reference string. -/
structure PlookupKZGProver.DegreeLE (prover : PlookupKZGProver P desc tSrs) : Prop where
  /-- The witness polynomial has degree at most `tSrs`. -/
  fPoly_le : ∀ srs, (prover.fPoly srs).natDegree ≤ tSrs
  /-- The first merged-half polynomial has degree at most `tSrs`. -/
  h₁Poly_le : ∀ srs, (prover.h₁Poly srs).natDegree ≤ tSrs
  /-- The second merged-half polynomial has degree at most `tSrs`. -/
  h₂Poly_le : ∀ srs, (prover.h₂Poly srs).natDegree ≤ tSrs
  /-- The grand-product polynomial has degree at most `tSrs`. -/
  zPoly_le : ∀ srs β γ, (prover.zPoly srs β γ).natDegree ≤ tSrs
  /-- The quotient polynomial has degree at most `tSrs`. -/
  qPoly_le : ∀ srs β γ v, (prover.qPoly srs β γ v).natDegree ≤ tSrs

/-- Cheating event of the known-polynomial soundness experiment for the public table `t`: at
trapdoor `τ` and challenges `ch`, `plookupKZGVerify` accepts the prover's proof against the honest
commitments to its polynomials and to the table interpolant `plookupInterp d ω t`, although some
subgroup evaluation `fPoly(ω ^ i)`, `i : Fin (d + 1)`, of its witness polynomial is not a table
entry. -/
@[expose] def plookupKZGCheat (prover : PlookupKZGProver P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (τ : ZMod (P.G₀.order desc)) (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) : Prop :=
  let srs := KZGSRS.setup P desc tSrs τ
  plookupKZGVerify srs d ω ch.β ch.γ ch.α ch.ζ
      (plookupKZGCommit srs (prover.fPoly srs) (plookupInterp d ω t) (prover.h₁Poly srs)
        (prover.h₂Poly srs) (prover.zPoly srs ch.β ch.γ) (prover.qPoly srs ch.β ch.γ ch.α))
      (prover.evals srs ch) (prover.opens srs ch) = true ∧
    ∃ i : Fin (d + 1), (prover.fPoly srs).eval (ω ^ i.val) ∉ Set.range t

/-- Extraction event of the known-polynomial soundness experiment: at trapdoor `τ` and challenges
`ch`, the `τ`-free extractor `plookupKZGExtract`, run on the structured reference string, the
prover's polynomials and its proof, returns `(z, w)` with `τ ≠ z` and `w = (τ - z)⁻¹ • g₀`. This
is the winning condition of `q`-SDH for the candidate `(-z, w)`. -/
@[expose] def plookupKZGExtractWin (prover : PlookupKZGProver P desc tSrs) (d : ℕ)
    (ω : ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (τ : ZMod (P.G₀.order desc)) (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) : Prop :=
  let srs := KZGSRS.setup P desc tSrs τ
  ∃ z w, plookupKZGExtract srs ω ch.ζ (prover.fPoly srs) (plookupInterp d ω t)
      (prover.h₁Poly srs) (prover.h₂Poly srs) (prover.zPoly srs ch.β ch.γ)
      (prover.qPoly srs ch.β ch.γ ch.α) (prover.evals srs ch) (prover.opens srs ch) =
        some (z, w) ∧
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc

/-- Step toward KZG-compiled Plookup soundness (#13158), not that soundness theorem: a game-level
bound in the known-polynomial model, with no efficiency claim for the prover or the extractor. For
a public table `t` and every prover that names polynomials of degree at most `tSrs`, over a
uniform trapdoor `τ` and uniform challenges the probability of `plookupKZGCheat` (the verifier
accepts although the prover's witness polynomial has a subgroup evaluation outside the table) is at
most `(4 * d + 3 * tSrs + 8) / q` plus the probability of `plookupKZGExtractWin` (the extractor
returns a shifted trapdoor). The witness polynomial may depend on the structured reference
string. -/
theorem plookupKZG_cheat_prob_le_add_extractWin_prob {d : ℕ} {ω : ZMod (P.G₀.order desc)}
    (hω : IsPrimitiveRoot ω (d + 2)) (htSrs : d + 1 ≤ tSrs)
    (prover : PlookupKZGProver P desc tSrs) (hdeg : prover.DegreeLE)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc) ×
        GrandProdChallenges (ZMod (P.G₀.order desc)))).toOuterMeasure
        {x | plookupKZGCheat prover d ω t x.1 x.2} ≤
      ((4 * d + 3 * tSrs + 8 : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) +
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc) ×
          GrandProdChallenges (ZMod (P.G₀.order desc)))).toOuterMeasure
          {x | plookupKZGExtractWin prover d ω t x.1 x.2} := by
  have hsub : {x : ZMod (P.G₀.order desc) × GrandProdChallenges (ZMod (P.G₀.order desc)) |
      plookupKZGCheat prover d ω t x.1 x.2} ⊆
      {x | plookupKZGCheat prover d ω t x.1 x.2 ∧ ¬ plookupKZGExtractWin prover d ω t x.1 x.2} ∪
        {x | plookupKZGExtractWin prover d ω t x.1 x.2} := fun x hx => by
    by_cases hwin : plookupKZGExtractWin prover d ω t x.1 x.2
    · exact Or.inr hwin
    · exact Or.inl ⟨hx, hwin⟩
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _) (fun _ => True)
    (fun x => plookupKZGCheat prover d ω t x.1 x.2 ∧ ¬ plookupKZGExtractWin prover d ω t x.1 x.2)
    (p_top := 0) (by simp) fun τ _ => ?_).trans (zero_add _).le
  let srs := KZGSRS.setup P desc tSrs τ
  by_cases hbad : ∃ i : Fin (d + 1), (prover.fPoly srs).eval (ω ^ i.val) ∉ Set.range t
  · have hbad' : ∃ i : Fin (d + 1), (prover.fPoly srs).eval (ω ^ i.val) ∉
        Set.range fun k : Fin (d + 2) => (plookupInterp d ω t).eval (ω ^ k.val) := by
      simpa only [eval_plookupInterp hω] using hbad
    refine le_trans (MeasureTheory.measure_mono ?_)
      (plookupKZG_escape_prob_le τ hω htSrs (hdeg.fPoly_le srs)
        ((natDegree_plookupInterp_le t).trans htSrs) (hdeg.h₁Poly_le srs) (hdeg.h₂Poly_le srs)
        (prover.zPoly srs) (hdeg.zPoly_le srs) (prover.qPoly srs) (hdeg.qPoly_le srs)
        (prover.evals srs) (prover.opens srs) hbad')
    rintro ch ⟨⟨hver, _⟩, hnwin⟩
    exact ⟨hver, fun z w hext ⟨hne, hw, _⟩ => hnwin ⟨z, w, hext, hne, hw⟩⟩
  · refine le_trans (MeasureTheory.measure_mono (t := ∅) ?_) (by simp)
    rintro ch ⟨⟨_, hb⟩, _⟩
    exact hbad hb

end AlgebraicKZG

/-! ### Word-Level Transcript Evaluation Binding under `BonehBoyenSig.QSDHHard` -/

section TranscriptBinding

/-- Bit-string encoding of six word-level Plookup commitments. -/
enc_structure encPlookupCommitments : PlookupCommitments (List Bool) where
  commF : encBits, commT : encBits, commH₁ : encBits, commH₂ : encBits,
  commZ : encBits, commQ : encBits

/-- Word-level encoding of one `(evaluation, proofWord)` KZG opening slot. -/
structure PlookupSlotWord where
  /-- Binary-encoded claimed evaluation value read in `ZMod q`. -/
  val : ℕ
  /-- Word-level `G₀` KZG opening proof. -/
  proof : List Bool

/-- Bit-string encoding of `PlookupSlotWord`. -/
enc_structure encPlookupSlotWord : PlookupSlotWord where
  val : encNat, proof : encBits

/-- Word-level encoding of the ten KZG opening slots of a Plookup transcript at `ζ` and `ω * ζ`. -/
structure PlookupOpenWords where
  /-- Opening slot for `f(ζ)`. -/
  slotF : PlookupSlotWord
  /-- Opening slot for `t(ζ)`. -/
  slotT : PlookupSlotWord
  /-- Opening slot for `t(ω * ζ)`. -/
  slotTShift : PlookupSlotWord
  /-- Opening slot for `h₁(ζ)`. -/
  slotH₁ : PlookupSlotWord
  /-- Opening slot for `h₁(ω * ζ)`. -/
  slotH₁Shift : PlookupSlotWord
  /-- Opening slot for `h₂(ζ)`. -/
  slotH₂ : PlookupSlotWord
  /-- Opening slot for `h₂(ω * ζ)`. -/
  slotH₂Shift : PlookupSlotWord
  /-- Opening slot for `Z(ζ)`. -/
  slotZ : PlookupSlotWord
  /-- Opening slot for `Z(ω * ζ)`. -/
  slotZShift : PlookupSlotWord
  /-- Opening slot for `Q(ζ)`. -/
  slotQ : PlookupSlotWord

/-- Bit-string encoding of `PlookupOpenWords`. -/
enc_structure encPlookupOpenWords : PlookupOpenWords where
  slotF : encPlookupSlotWord, slotT : encPlookupSlotWord, slotTShift : encPlookupSlotWord,
  slotH₁ : encPlookupSlotWord, slotH₁Shift : encPlookupSlotWord,
  slotH₂ : encPlookupSlotWord, slotH₂Shift : encPlookupSlotWord,
  slotZ : encPlookupSlotWord, slotZShift : encPlookupSlotWord, slotQ : encPlookupSlotWord

/-- Word-level output of a Plookup KZG transcript evaluation-binding adversary: shared commitments,
subgroup generator `ω`, evaluation point `ζ`, and two opening transcripts. -/
structure PlookupTranscriptBreak where
  /-- Shared word-level commitments to `(f, t, h₁, h₂, Z, Q)`. -/
  comms : PlookupCommitments (List Bool)
  /-- Subgroup generator encoded as a natural number read in `ZMod q`. -/
  omega : ℕ
  /-- Evaluation point encoded as a natural number read in `ZMod q`. -/
  zeta : ℕ
  /-- First ten-slot KZG opening transcript. -/
  open₁ : PlookupOpenWords
  /-- Second ten-slot KZG opening transcript. -/
  open₂ : PlookupOpenWords

/-- Bit-string encoding of `PlookupTranscriptBreak`. -/
enc_structure encPlookupTranscriptBreak : PlookupTranscriptBreak where
  comms : encPlookupCommitments, omega : encNat, zeta : encNat,
  open₁ : encPlookupOpenWords, open₂ : encPlookupOpenWords

/-- A word-level Plookup KZG transcript evaluation-binding adversary receiving a `q`-SDH / KZG SRS
instance `QSDHInput P`. -/
abbrev PlookupKZGTranscriptBindAdversary (P : PairingGroupFamily) : Type :=
  ℕ → QSDHInput P → ProbComp PlookupTranscriptBreak

/-- Uniform strict-PPT predicate on Plookup KZG transcript evaluation-binding adversaries. -/
@[expose] def PlookupKZGTranscriptBindAdversary.IsPPT {P : PairingGroupFamily}
    (A : PlookupKZGTranscriptBindAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encQSDHInput P)) encPlookupTranscriptBreak
    (fun input => A input.1 input.2)

/-- Verification of a single word-level KZG opening slot `(commWord, z, slot)` against
`KZGSRS.setup P d deg τ`. -/
@[expose] def IsValidEncodedKZGSlot (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) (commWord : List Bool) (z : ZMod (P.G₀.order d))
    (slot : PlookupSlotWord) : Prop :=
  ∃ C π : P.G₀.Carrier d,
    commWord = P.G₀.encode d C ∧
      slot.proof = P.G₀.encode d π ∧
      kzgVerifySingle (KZGSRS.setup P d deg τ) C z (slot.val : ZMod (P.G₀.order d)) π = true

/-- All ten KZG opening slots of a word-level Plookup transcript verify at `ζ` and `ω * ζ`. -/
@[expose] def IsValidEncodedPlookupOpenings (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) (comms : PlookupCommitments (List Bool)) (ω ζ : ℕ)
    (opens : PlookupOpenWords) : Prop :=
  let q := P.G₀.order d
  let z : ZMod q := (ζ : ZMod q)
  let zs : ZMod q := ((ω * ζ : ℕ) : ZMod q)
  IsValidEncodedKZGSlot P d deg τ comms.commF z opens.slotF ∧
    IsValidEncodedKZGSlot P d deg τ comms.commT z opens.slotT ∧
    IsValidEncodedKZGSlot P d deg τ comms.commT zs opens.slotTShift ∧
    IsValidEncodedKZGSlot P d deg τ comms.commH₁ z opens.slotH₁ ∧
    IsValidEncodedKZGSlot P d deg τ comms.commH₁ zs opens.slotH₁Shift ∧
    IsValidEncodedKZGSlot P d deg τ comms.commH₂ z opens.slotH₂ ∧
    IsValidEncodedKZGSlot P d deg τ comms.commH₂ zs opens.slotH₂Shift ∧
    IsValidEncodedKZGSlot P d deg τ comms.commZ z opens.slotZ ∧
    IsValidEncodedKZGSlot P d deg τ comms.commZ zs opens.slotZShift ∧
    IsValidEncodedKZGSlot P d deg τ comms.commQ z opens.slotQ

/-- Two word-level Plookup opening transcripts disagree modulo `q` on at least one of the ten
evaluation slots. -/
@[expose] def PlookupOpeningsDisagree (q : ℕ) (o₁ o₂ : PlookupOpenWords) : Prop :=
  (o₁.slotF.val : ZMod q) ≠ (o₂.slotF.val : ZMod q) ∨
    (o₁.slotT.val : ZMod q) ≠ (o₂.slotT.val : ZMod q) ∨
    (o₁.slotTShift.val : ZMod q) ≠ (o₂.slotTShift.val : ZMod q) ∨
    (o₁.slotH₁.val : ZMod q) ≠ (o₂.slotH₁.val : ZMod q) ∨
    (o₁.slotH₁Shift.val : ZMod q) ≠ (o₂.slotH₁Shift.val : ZMod q) ∨
    (o₁.slotH₂.val : ZMod q) ≠ (o₂.slotH₂.val : ZMod q) ∨
    (o₁.slotH₂Shift.val : ZMod q) ≠ (o₂.slotH₂Shift.val : ZMod q) ∨
    (o₁.slotZ.val : ZMod q) ≠ (o₂.slotZ.val : ZMod q) ∨
    (o₁.slotZShift.val : ZMod q) ≠ (o₂.slotZShift.val : ZMod q) ∨
    (o₁.slotQ.val : ZMod q) ≠ (o₂.slotQ.val : ZMod q)

/-- Winning condition for Plookup KZG transcript evaluation binding: both transcripts verify all
ten KZG openings against the same commitments at `(ζ, ω * ζ)` and disagree modulo `q` on at least
one evaluation slot. -/
@[expose] def IsEncodedPlookupKZGTranscriptBreak (P : PairingGroupFamily) (d : P.G₀.Desc)
    (deg : ℕ) (τ : ZMod (P.G₀.order d)) (out : PlookupTranscriptBreak) : Prop :=
  IsValidEncodedPlookupOpenings P d deg τ out.comms out.omega out.zeta out.open₁ ∧
    IsValidEncodedPlookupOpenings P d deg τ out.comms out.omega out.zeta out.open₂ ∧
    PlookupOpeningsDisagree (P.G₀.order d) out.open₁ out.open₂

/-- The Plookup KZG transcript evaluation-binding game at SRS degree `deg n` over `(P, setup)`:
samples `d ← setup n` and uniform trapdoor `τ : ZMod (P.G₀.order d)`, hands the adversary the
word-level SRS `⟨d, P.G₀.powerTable d (deg n) τ, P.G₁.encode d (τ • P.G₁.generator d)⟩`, and accepts
iff `IsEncodedPlookupKZGTranscriptBreak` holds. -/
@[expose] noncomputable def plookupKZGTranscriptBindGame (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : PlookupKZGTranscriptBindAdversary P) (n : ℕ) :
    Game := do
  let d ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : QSDHInput P :=
    ⟨d, P.G₀.powerTable d (deg n) τ, P.G₁.encode d (τ • P.G₁.generator d)⟩
  let out ← ProbComp.eval (adversary n inp)
  letI := Classical.propDecidable
  return decide (IsEncodedPlookupKZGTranscriptBreak P d (deg n) τ out)

/-- Conflicting single-slot KZG equivocation tuple extracted from a Plookup transcript break. -/
private structure KZGSlotBreakWord where
  comm : List Bool
  point : ℕ
  val₁ : ℕ
  proof₁ : List Bool
  val₂ : ℕ
  proof₂ : List Bool

/-- Bit-string encoding of `KZGSlotBreakWord`. -/
private enc_structure encKZGSlotBreakWord : KZGSlotBreakWord where
  comm : encBits, point : encNat, val₁ : encNat, proof₁ : encBits,
  val₂ : encNat, proof₂ : encBits

/-- Deterministic slot-selection combinator: if `a.val % q ≠ b.val % q`, emit the conflicting KZG
opening tuple for `(c, z, a, b)`; otherwise keep `fallback`. -/
private def pickMismatchSlot (q z : ℕ) (c : List Bool) (a b : PlookupSlotWord)
    (fallback : KZGSlotBreakWord) : KZGSlotBreakWord :=
  if a.val % q = b.val % q then fallback else ⟨c, z, a.val, a.proof, b.val, b.proof⟩

/-- Deterministic word-level extractor selecting a conflicting KZG opening slot from a Plookup
transcript-binding output. -/
private def plookupTranscriptExtractSlot (P : PairingGroupFamily) (d : P.G₀.Desc)
    (out : PlookupTranscriptBreak) : KZGSlotBreakWord :=
  let q := P.G₀.order d
  let zs := out.omega * out.zeta
  let r10 : KZGSlotBreakWord :=
    ⟨out.comms.commQ, out.zeta, out.open₁.slotQ.val, out.open₁.slotQ.proof,
      out.open₂.slotQ.val, out.open₂.slotQ.proof⟩
  let r9 := pickMismatchSlot q zs out.comms.commZ out.open₁.slotZShift out.open₂.slotZShift r10
  let r8 := pickMismatchSlot q out.zeta out.comms.commZ out.open₁.slotZ out.open₂.slotZ r9
  let r7 := pickMismatchSlot q zs out.comms.commH₂ out.open₁.slotH₂Shift out.open₂.slotH₂Shift r8
  let r6 := pickMismatchSlot q out.zeta out.comms.commH₂ out.open₁.slotH₂ out.open₂.slotH₂ r7
  let r5 := pickMismatchSlot q zs out.comms.commH₁ out.open₁.slotH₁Shift out.open₂.slotH₁Shift r6
  let r4 := pickMismatchSlot q out.zeta out.comms.commH₁ out.open₁.slotH₁ out.open₂.slotH₁ r5
  let r3 := pickMismatchSlot q zs out.comms.commT out.open₁.slotTShift out.open₂.slotTShift r4
  let r2 := pickMismatchSlot q out.zeta out.comms.commT out.open₁.slotT out.open₂.slotT r3
  pickMismatchSlot q out.zeta out.comms.commF out.open₁.slotF out.open₂.slotF r2

/-- Deterministic word-level extractor mapping a Plookup KZG transcript-binding break directly to
a candidate `q`-SDH solution `(c, σWord)` representing `(-z, (τ - z)⁻¹ • g₀)`. -/
def plookupTranscriptExtractQSDH (P : PairingGroupFamily) (d : P.G₀.Desc)
    (out : PlookupTranscriptBreak) : ℕ × List Bool :=
  let q := P.G₀.order d
  let slot := plookupTranscriptExtractSlot P d out
  let c := (q - slot.point % q) % q
  let invDiff := PrimeOrderGroupFamily.extractNat q slot.val₂ 1 slot.val₁ 0
  let diffProof := P.G₀.add (d, slot.proof₁, P.G₀.smul (d, q - 1, slot.proof₂))
  (c, P.G₀.smul (d, invDiff, diffProof))

/-- Exact zero-loss reduction turning any Plookup KZG transcript-binding adversary into a
`BonehBoyenSig.QSDHAdversary P`. -/
def plookupTranscriptToQSDH (P : PairingGroupFamily)
    (adversary : PlookupKZGTranscriptBindAdversary P) : QSDHAdversary P :=
  fun n input => plookupTranscriptExtractQSDH P input.desc <$> adversary n input

private def IsRawKZGBreak (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) (slot : KZGSlotBreakWord) : Prop :=
  ∃ C π₁ π₂ : P.G₀.Carrier d,
    slot.comm = P.G₀.encode d C ∧ slot.proof₁ = P.G₀.encode d π₁ ∧
      slot.proof₂ = P.G₀.encode d π₂ ∧
      (slot.val₁ : ZMod (P.G₀.order d)) ≠ (slot.val₂ : ZMod (P.G₀.order d)) ∧
      kzgVerifySingle (KZGSRS.setup P d deg τ) C
        (slot.point : ZMod (P.G₀.order d)) (slot.val₁ : ZMod (P.G₀.order d)) π₁ = true ∧
      kzgVerifySingle (KZGSRS.setup P d deg τ) C
        (slot.point : ZMod (P.G₀.order d)) (slot.val₂ : ZMod (P.G₀.order d)) π₂ = true

private theorem isRawKZGBreak_of_validSlots (P : PairingGroupFamily) (d : P.G₀.Desc)
    (deg : ℕ) (τ : ZMod (P.G₀.order d)) {c : List Bool} {z : ℕ} {a b : PlookupSlotWord}
    (ha : IsValidEncodedKZGSlot P d deg τ c (z : ZMod (P.G₀.order d)) a)
    (hb : IsValidEncodedKZGSlot P d deg τ c (z : ZMod (P.G₀.order d)) b)
    (hne : (a.val : ZMod (P.G₀.order d)) ≠ (b.val : ZMod (P.G₀.order d))) :
    IsRawKZGBreak P d deg τ ⟨c, z, a.val, a.proof, b.val, b.proof⟩ := by
  obtain ⟨C₁, π₁, hc₁, hπ₁, hv₁⟩ := ha
  obtain ⟨C₂, π₂, hc₂, hπ₂, hv₂⟩ := hb
  have hC : C₁ = C₂ := P.G₀.encode_injective d (hc₁.symm.trans hc₂)
  subst hC
  exact ⟨C₁, π₁, π₂, hc₁, hπ₁, hπ₂, hne, hv₁, hv₂⟩

private theorem pickMismatchSlot_sound (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) {c : List Bool} {z : ℕ} {a b : PlookupSlotWord}
    {fb : KZGSlotBreakWord}
    (ha : IsValidEncodedKZGSlot P d deg τ c (z : ZMod (P.G₀.order d)) a)
    (hb : IsValidEncodedKZGSlot P d deg τ c (z : ZMod (P.G₀.order d)) b)
    (hfb : (a.val : ZMod (P.G₀.order d)) = (b.val : ZMod (P.G₀.order d)) →
      IsRawKZGBreak P d deg τ fb) :
    IsRawKZGBreak P d deg τ (pickMismatchSlot (P.G₀.order d) z c a b fb) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold pickMismatchSlot
  split_ifs with heq
  · exact hfb ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq)
  · exact isRawKZGBreak_of_validSlots P d deg τ ha hb
      (fun h => heq ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h))

@[local fun_prop]
private theorem computableInPolyTime_pickMismatchSlot {α : Type} {inp : α ↪ List Bool}
    {q z : α → ℕ} {c : α → List Bool} {a b : α → PlookupSlotWord}
    {fb : α → KZGSlotBreakWord}
    (hq : ComputableInPolyTime q inp encNat) (hz : ComputableInPolyTime z inp encNat)
    (hc : ComputableInPolyTime c inp encBits)
    (ha : ComputableInPolyTime a inp encPlookupSlotWord)
    (hb : ComputableInPolyTime b inp encPlookupSlotWord)
    (hfb : ComputableInPolyTime fb inp encKZGSlotBreakWord) :
    ComputableInPolyTime (fun x => pickMismatchSlot (q x) (z x) (c x) (a x) (b x) (fb x))
      inp encKZGSlotBreakWord := by
  realize_ppt [pickMismatchSlot]

private theorem computableInPolyTime_plookupTranscriptExtractQSDH (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × PlookupTranscriptBreak =>
        plookupTranscriptExtractQSDH P p.1.2.desc p.2)
      (encProd (encProd encUnary (encQSDHInput P)) encPlookupTranscriptBreak)
      (encProd encNat encBits) := by
  have hslot : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × PlookupTranscriptBreak =>
        plookupTranscriptExtractSlot P p.1.2.desc p.2)
      (encProd (encProd encUnary (encQSDHInput P)) encPlookupTranscriptBreak)
      encKZGSlotBreakWord := by
    realize_ppt [plookupTranscriptExtractSlot]
  realize_ppt [plookupTranscriptExtractQSDH]

/-- **Uniform strict-PPT preservation**: `plookupTranscriptToQSDH P adversary` is uniform strict
PPT whenever `adversary` is. -/
theorem isPPT_plookupTranscriptToQSDH (P : PairingGroupFamily)
    {adversary : PlookupKZGTranscriptBindAdversary P} (hA : adversary.IsPPT) :
    (plookupTranscriptToQSDH P adversary).IsPPT :=
  hA.map_with (computableInPolyTime_plookupTranscriptExtractQSDH P)

/-- Pointwise soundness of `plookupTranscriptExtractQSDH`: every winning Plookup KZG
transcript-binding output extracts a valid `q`-SDH witness `(c, (τ + c)⁻¹ • g₀)` with
`τ + c ≠ 0`. -/
theorem plookupTranscriptExtractQSDH_sound (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order d)) {out : PlookupTranscriptBreak}
    (hwin : IsEncodedPlookupKZGTranscriptBreak P d deg τ out) :
    let res := plookupTranscriptExtractQSDH P d out
    τ + (res.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
      res.2 = P.G₀.encode d ((τ + (res.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d) := by
  have hraw : IsRawKZGBreak P d deg τ (plookupTranscriptExtractSlot P d out) := by
    rcases hwin with ⟨⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩,
      ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩, hdis⟩
    unfold plookupTranscriptExtractSlot
    refine pickMismatchSlot_sound P d deg τ ha1 hb1 fun h1 => ?_
    refine pickMismatchSlot_sound P d deg τ ha2 hb2 fun h2 => ?_
    refine pickMismatchSlot_sound P d deg τ ha3 hb3 fun h3 => ?_
    refine pickMismatchSlot_sound P d deg τ ha4 hb4 fun h4 => ?_
    refine pickMismatchSlot_sound P d deg τ ha5 hb5 fun h5 => ?_
    refine pickMismatchSlot_sound P d deg τ ha6 hb6 fun h6 => ?_
    refine pickMismatchSlot_sound P d deg τ ha7 hb7 fun h7 => ?_
    refine pickMismatchSlot_sound P d deg τ ha8 hb8 fun h8 => ?_
    refine pickMismatchSlot_sound P d deg τ ha9 hb9 fun h9 => ?_
    have h10 : (out.open₁.slotQ.val : ZMod (P.G₀.order d)) ≠
        (out.open₂.slotQ.val : ZMod (P.G₀.order d)) := by
      rcases hdis with h | h | h | h | h | h | h | h | h | h
      · exact (h h1).elim
      · exact (h h2).elim
      · exact (h h3).elim
      · exact (h h4).elim
      · exact (h h5).elim
      · exact (h h6).elim
      · exact (h h7).elim
      · exact (h h8).elim
      · exact (h h9).elim
      · exact h
    exact isRawKZGBreak_of_validSlots P d deg τ ha10 hb10 h10
  rcases hext : plookupTranscriptExtractSlot P d out with ⟨cWord, z, y₁, π₁Word, y₂, π₂Word⟩
  rw [hext] at hraw
  obtain ⟨C, π₁, π₂, _, rfl, rfl, hne, hv₁, hv₂⟩ := hraw
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  obtain ⟨hτz, hw, _⟩ := extractTrapdoor_of_equivocation τ C
    (z : ZMod (P.G₀.order d)) (y₁ : ZMod (P.G₀.order d)) π₁
    (y₂ : ZMod (P.G₀.order d)) π₂ hne hv₁ hv₂
  have hc_cast :
      (((P.G₀.order d - z % P.G₀.order d) % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
        -(z : ZMod (P.G₀.order d)) := by
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg]
  have hinv_cast :
      (PrimeOrderGroupFamily.extractNat (P.G₀.order d) y₂ 1 y₁ 0 : ZMod (P.G₀.order d)) =
        ((y₂ : ZMod (P.G₀.order d)) - (y₁ : ZMod (P.G₀.order d)))⁻¹ := by
    rw [PrimeOrderGroupFamily.extractNat_cast hne.symm]
    simp
  simp only [plookupTranscriptExtractQSDH, hext, hc_cast, ← sub_eq_add_neg]
  refine ⟨sub_ne_zero.mpr hτz, ?_⟩
  rw [P.G₀.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg,
    P.G₀.smul_encode, hinv_cast]
  exact congrArg (P.G₀.encode d) hw

/-- **Exact zero-loss reduction** from Plookup KZG transcript evaluation binding to
`BonehBoyenSig.qsdhGame`. -/
theorem succProbability_plookupKZGTranscriptBindGame_le_qsdhGame (P : PairingGroupFamily)
    (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (adversary : PlookupKZGTranscriptBindAdversary P) (n : ℕ) :
    Game.succProbability (plookupKZGTranscriptBindGame P deg setup adversary n) ≤
      Game.succProbability
        (qsdhGame P deg setup (plookupTranscriptToQSDH P adversary) n) := by
  refine Game.succProbability_mono ?_
  unfold plookupKZGTranscriptBindGame qsdhGame plookupTranscriptToQSDH
  refine PMF.bind_apply_mono_on_support (setup n) true fun d _ => ?_
  refine PMF.bind_apply_mono_on_support (PMF.uniformOfFintype (ZMod (P.G₀.order d))) true
    fun τ _ => ?_
  let inp : QSDHInput P :=
    ⟨d, P.G₀.powerTable d (deg n) τ, P.G₁.encode d (τ • P.G₁.generator d)⟩
  have hmap : (do
        let res ← (plookupTranscriptExtractQSDH P d <$> adversary n inp).eval
        pure (decide (τ + (res.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
          res.2 = P.G₀.encode d ((τ + (res.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) =
      (do
        let out ← (adversary n inp).eval
        let res := plookupTranscriptExtractQSDH P d out
        pure (decide (τ + (res.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
          res.2 = P.G₀.encode d ((τ + (res.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) := by
    rw [ProbComp.eval_map]
    exact PMF.bind_map _ _ _
  rw [hmap]
  refine PMF.bind_apply_mono_on_support (ProbComp.eval (adversary n inp)) true fun out _ => ?_
  classical
  change (PMF.pure (decide (IsEncodedPlookupKZGTranscriptBreak P d (deg n) τ out))) true ≤
    (PMF.pure (decide (τ + ((plookupTranscriptExtractQSDH P d out).1 : ZMod (P.G₀.order d)) ≠ 0 ∧
      (plookupTranscriptExtractQSDH P d out).2 = P.G₀.encode d
        ((τ + ((plookupTranscriptExtractQSDH P d out).1 : ZMod (P.G₀.order d)))⁻¹ •
          P.G₀.generator d)))) true
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (plookupTranscriptExtractQSDH_sound P d (deg n) τ h₁)).elim
  · exact zero_le
  · exact le_rfl

/-- Step toward KZG-compiled Plookup soundness (#13158): under the novel assumption
`BonehBoyenSig.QSDHHard P setup` and polynomially bounded `deg`, every uniform strict-PPT adversary
breaks Plookup KZG transcript evaluation binding with negligible probability. -/
theorem negligible_plookupKZGTranscriptBindGame_of_qsdhHard (P : PairingGroupFamily)
    (deg : ℕ → ℕ) (hdeg : PolynomiallyBounded deg) (setup : ℕ → PMF P.G₀.Desc)
    (hQSDH : QSDHHard P setup) {adversary : PlookupKZGTranscriptBindAdversary P}
    (hA : adversary.IsPPT) :
    Negligible fun n =>
      Game.succProbability (plookupKZGTranscriptBindGame P deg setup adversary n) :=
  negligible_of_le
    (hQSDH deg hdeg (plookupTranscriptToQSDH P adversary) (isPPT_plookupTranscriptToQSDH P hA))
    (succProbability_plookupKZGTranscriptBindGame_le_qsdhGame P deg setup adversary)

end TranscriptBinding

end Cslib.Crypto.Protocols.Plookup
