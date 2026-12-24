/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.KZG
public import CslibFrontier.Crypto.Protocols.Plonk.PIOP

import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.FinCases

/-!
# KZG Compilation for the PLONK Univariate PIOP

Compiles the PLONK univariate Polynomial IOP (`CslibFrontier.Crypto.Protocols.Plonk.PIOP`,
motivated by [GabizonWilliamsonCiobotaru2019]) with the single-point KZG polynomial commitment
scheme (`CslibFrontier.Crypto.Protocols.KZG`, [KateZaveruchaGoldberg2010]):

1. **Preprocessing, honest prover, and `O(1)`-pairing algebraic verifier (`PlonkKZGVK`,
   `PlonkKZGProof`, `plonkKZGPreprocess`, `plonkKZGProve`, `plonkKZGVerify`, `plonkKZG_complete`)**:
   commits to the 5 selector and 3 permutation-tag polynomials during preprocessing and to
   `(a, b, c, Z, t)` during proving, opens all 13 polynomials at `ζ` via a random linear
   combination weighted by `r : Fin 13 → ZMod q` together with a single-point opening of `Z` at
   `ω * ζ`, and verifies both KZG pairing checks and the scalar PLONK identity `plonkKZGEvalCheck`.
   Proves zero-error completeness whenever `3 * n - 1 ≤ tSrs`, `PlonkGateSat C w`,
   `PlonkCopySat C w`, `IsPrimitiveRoot ω n`, and all grand-product denominators are nonzero.
2. **Known-polynomial algebraic extraction step (`plonkKZGExtract`,
   `plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl`)**: algebraic step toward KZG-compiled
   PLONK soundness (not full PLONK knowledge soundness or computational `q`-SDH soundness): for any
   verifying proof against honest commitments to known degree-`≤ tSrs` polynomials `(a, b, c, Z,
   tPoly)` with `n - 1 ≤ tSrs`, either `plonkPIOPVerify` holds at `ch`, or the explicit `τ`-free
   extractor `plonkKZGExtract` returns `some (z, w)` with `τ ≠ z`, `w = (τ - z)⁻¹ • g₀`, and
   `e(w, [τ]₁ - z • g₁) = g_T`, or the batched linear combination collides at `ζ` despite a forged
   individual evaluation.
3. **Known-polynomial algebraic escape-probability step (`plonkKZGEscape`,
   `plonkKZG_escape_prob_le`)**: algebraic step toward KZG-compiled PLONK soundness (assuming
   commitments arise from known degree-`≤ tSrs` polynomials, the only degree bound an SRS
   representation enforces, not AGM extraction or a computational `q`-SDH PPT reduction): for
   `n ≤ tSrs`, fixed degree-`≤ tSrs` witness polynomials `(a, b, c)` failing `PlonkSat C w`,
   adaptive degree-`≤ tSrs` strategies `(Z_strat, t_strat)`, faithful commitment base proofs
   `pf_base ch` fixed before `r`, and arbitrary batched opening strategies `πζ_strat ch r`, the
   probability over uniform `(ch, r)` that `plonkKZGVerify` accepts without `plonkKZGExtract`
   returning a valid shifted-trapdoor witness is at most `(3 * n + 4 * tSrs + 3) / q`
   (`(3 * n + 4 * tSrs + 2) / q` from `plonkPIOP_sound_le` at `D = tSrs` plus `1 / q` from
   `Cslib.Crypto.Protocols.toOuterMeasure_batchEval_eq`).

## Scope

This module formalizes the constant-size proof and `O(1)`-pairing algebraic verifier, its
completeness, deterministic `τ`-free shifted-trapdoor extraction, and the known-polynomial
`(3 * n + 4 * tSrs + 3) / q` escape-probability step; no primary-source section, page, or theorem
locators or `register_result` entry are claimed. Key deliberate model boundaries:

* Completeness (`plonkKZG_complete`) inherits the nonzero grand-product denominator assumption from
  `plonkPIOP_complete` and requires `3 * n - 1 ≤ tSrs` for the unsplit quotient polynomial `tPoly`.
* The extraction trichotomy (`plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl`) and the
  escape-probability bound (`plonkKZG_escape_prob_le`) operate in the known-polynomial commitment
  model (assuming the prover's commitments equal `kzgCommit srs` of known degree-`≤ tSrs`
  polynomials, without imposing sub-SRS degree bounds); algebraic group model (AGM) knowledge
  soundness, computational `t`-SDH / `q`-SDH strict-PPT reductions, Fiat-Shamir / random-oracle
  compilation, and zero-knowledge blinding are outside the model of this module.

## Main definitions

* `Cslib.Crypto.Protocols.Plonk.PlonkKZGVK`, `Cslib.Crypto.Protocols.Plonk.PlonkKZGProof`:
  preprocessed verifying key (8 commitments) and constant-size proof (5 commitments, 14 scalar
  evaluations, 2 KZG opening proofs).
* `Cslib.Crypto.Protocols.Plonk.plonkKZGPreprocess`, `Cslib.Crypto.Protocols.Plonk.plonkKZGPolys`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGComms`, `Cslib.Crypto.Protocols.Plonk.plonkKZGEvals`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGEvalCheck`, `Cslib.Crypto.Protocols.Plonk.plonkKZGVerify`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGProofOfPolys`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGProve`: KZG-compiled preprocessing, `O(1)`-pairing
  algebraic verifier, honest polynomial-tuple opener, and honest prover.
* `Cslib.Crypto.Protocols.Plonk.plonkKZGExtract`: `τ`-free shifted-trapdoor extractor checking
  `Z(ω * ζ)` and the batched opening at `ζ`.
* `Cslib.Crypto.Protocols.Plonk.plonkKZGEscape`: event that `plonkKZGVerify` accepts while
  `plonkKZGExtract` does not return a valid shifted-trapdoor witness.

## Main results

* `Cslib.Crypto.Protocols.Plonk.plonkKZGVerify_proofOfPolys`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZGExtract_proofOfPolys`,
  `Cslib.Crypto.Protocols.Plonk.plonkKZG_complete`: reduction of `plonkKZGVerify` and
  `plonkKZGExtract` on honestly opened degree-`≤ tSrs` polynomial tuples to `plonkPIOPVerify` and
  `none`, and zero-error completeness of the KZG-compiled PLONK verifier.
* `Cslib.Crypto.Protocols.Plonk.plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl`:
  known-polynomial algebraic trichotomy between PIOP acceptance, valid shifted-trapdoor extraction
  via `plonkKZGExtract`, and a linear-combination collision at `ζ`.
* `Cslib.Crypto.Protocols.Plonk.plonkKZG_escape_prob_le`: known-polynomial
  `(3 * n + 4 * tSrs + 3) / q` upper bound on the escape probability over uniform `(ch, r)`.

## References

Background references motivating KZG-compiled PLONK (primary-source PDFs were not inspected locally
for theorem or section locators):

* [A. Gabizon, Z. J. Williamson, and O. Ciobotaru, *PLONK: Permutations over Lagrange-bases for
  Oecumenical Noninteractive arguments of Knowledge*][GabizonWilliamsonCiobotaru2019], IACR
  Cryptology ePrint Archive, Paper 2019/953.
* [A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], ASIACRYPT 2010, LNCS 6477, pp. 177–194.
-/

public section

namespace Cslib.Crypto.Protocols.Plonk

open Polynomial Finset Cslib Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.KZG Cslib.Crypto.Protocols.PolynomialIOP
open scoped BigOperators ENNReal

section Compilation

/-- Preprocessed KZG commitments for a PLONK circuit `(C, k, ω)`. -/
structure PlonkKZGVK (G₀ : Type*) where
  /-- Commitment to `qL`. -/
  comQL : G₀
  /-- Commitment to `qR`. -/
  comQR : G₀
  /-- Commitment to `qM`. -/
  comQM : G₀
  /-- Commitment to `qO`. -/
  comQO : G₀
  /-- Commitment to `qC`. -/
  comQC : G₀
  /-- Commitments to `permSigPoly k ω C.σ 0..2`. -/
  comSσ : Fin 3 → G₀

/-- Constant-size KZG-compiled PLONK proof: 5 commitments, 14 scalar evaluations, and 2 KZG
opening proofs (batched at `ζ` and single-point for `Z` at `ω * ζ`). -/
structure PlonkKZGProof (F G₀ : Type*) where
  /-- Commitment to `a`. -/
  comA : G₀
  /-- Commitment to `b`. -/
  comB : G₀
  /-- Commitment to `c`. -/
  comC : G₀
  /-- Commitment to `Z`. -/
  comZ : G₀
  /-- Commitment to `t`. -/
  comT : G₀
  /-- Claimed `a(ζ)`. -/
  evalA : F
  /-- Claimed `b(ζ)`. -/
  evalB : F
  /-- Claimed `c(ζ)`. -/
  evalC : F
  /-- Claimed `Z(ζ)`. -/
  evalZ : F
  /-- Claimed `t(ζ)`. -/
  evalT : F
  /-- Claimed `qL(ζ)`. -/
  evalQL : F
  /-- Claimed `qR(ζ)`. -/
  evalQR : F
  /-- Claimed `qM(ζ)`. -/
  evalQM : F
  /-- Claimed `qO(ζ)`. -/
  evalQO : F
  /-- Claimed `qC(ζ)`. -/
  evalQC : F
  /-- Claimed `S_σ r (ζ)`. -/
  evalSσ : Fin 3 → F
  /-- Claimed `Z(ω * ζ)`. -/
  evalZω : F
  /-- Batched KZG opening proof at `ζ`. -/
  πζ : G₀
  /-- Single-point KZG opening proof for `Z` at `ω * ζ`. -/
  πZω : G₀

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}

/-- Preprocess circuit `(C, k, ω)` into KZG commitments `PlonkKZGVK`. -/
@[expose] noncomputable def plonkKZGPreprocess {n : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) : PlonkKZGVK (P.G₀.Carrier desc) where
  comQL := kzgCommit srs (subgroupInterp n ω C.qL)
  comQR := kzgCommit srs (subgroupInterp n ω C.qR)
  comQM := kzgCommit srs (subgroupInterp n ω C.qM)
  comQO := kzgCommit srs (subgroupInterp n ω C.qO)
  comQC := kzgCommit srs (subgroupInterp n ω C.qC)
  comSσ r := kzgCommit srs (permSigPoly k ω C.σ r)

/-- The 13 polynomials opened at `ζ` in the KZG-compiled PLONK proof. -/
@[expose] noncomputable def plonkKZGPolys {F : Type*} [Field F] {n : ℕ}
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (a b c Z tPoly : F[X]) : Fin 13 → F[X]
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => Z
  | 4 => tPoly
  | 5 => subgroupInterp n ω C.qL
  | 6 => subgroupInterp n ω C.qR
  | 7 => subgroupInterp n ω C.qM
  | 8 => subgroupInterp n ω C.qO
  | 9 => subgroupInterp n ω C.qC
  | 10 => permSigPoly k ω C.σ 0
  | 11 => permSigPoly k ω C.σ 1
  | 12 => permSigPoly k ω C.σ 2

/-- The 13 commitments opened at `ζ` in the KZG-compiled PLONK proof. -/
@[expose] def plonkKZGComms {F G₀ : Type*} (vk : PlonkKZGVK G₀) (pf : PlonkKZGProof F G₀) :
    Fin 13 → G₀
  | 0 => pf.comA
  | 1 => pf.comB
  | 2 => pf.comC
  | 3 => pf.comZ
  | 4 => pf.comT
  | 5 => vk.comQL
  | 6 => vk.comQR
  | 7 => vk.comQM
  | 8 => vk.comQO
  | 9 => vk.comQC
  | 10 => vk.comSσ 0
  | 11 => vk.comSσ 1
  | 12 => vk.comSσ 2

/-- The 13 claimed evaluations at `ζ` in `PlonkKZGProof`. -/
@[expose] def plonkKZGEvals {F G₀ : Type*} (pf : PlonkKZGProof F G₀) : Fin 13 → F
  | 0 => pf.evalA
  | 1 => pf.evalB
  | 2 => pf.evalC
  | 3 => pf.evalZ
  | 4 => pf.evalT
  | 5 => pf.evalQL
  | 6 => pf.evalQR
  | 7 => pf.evalQM
  | 8 => pf.evalQO
  | 9 => pf.evalQC
  | 10 => pf.evalSσ 0
  | 11 => pf.evalSσ 1
  | 12 => pf.evalSσ 2

/-- Scalar PLONK identity check at `ζ` using only the 14 claimed evaluations in `pf` and `L₀(ζ)`. -/
@[expose] def plonkKZGEvalCheck {F G₀ : Type*} [CommRing F] [DecidableEq F] (n : ℕ)
    (k : Fin 3 → F) (L₀ζ : F) (pf : PlonkKZGProof F G₀) (ch : GrandProdChallenges F) : Bool :=
  let gateVal :=
    pf.evalQL * pf.evalA + pf.evalQR * pf.evalB + pf.evalQM * pf.evalA * pf.evalB +
      pf.evalQO * pf.evalC + pf.evalQC
  let numVal :=
    (pf.evalA + ch.β * (k 0 * ch.ζ) + ch.γ) * (pf.evalB + ch.β * (k 1 * ch.ζ) + ch.γ) *
      (pf.evalC + ch.β * (k 2 * ch.ζ) + ch.γ)
  let denVal :=
    (pf.evalA + ch.β * pf.evalSσ 0 + ch.γ) * (pf.evalB + ch.β * pf.evalSσ 1 + ch.γ) *
      (pf.evalC + ch.β * pf.evalSσ 2 + ch.γ)
  let permVal := pf.evalZ * numVal - pf.evalZω * denVal
  let bdyVal := L₀ζ * (pf.evalZ - 1)
  decide (gateVal + ch.α * permVal + ch.α ^ 2 * bdyVal = pf.evalT * (ch.ζ ^ n - 1))

/-- `O(1)`-pairing algebraic KZG-compiled PLONK verifier: checks the scalar PLONK identity at
`ch.ζ`, the batched KZG opening at `ch.ζ` with weights `r : Fin 13 → ZMod q`, and the shifted
opening of `Z` at `ω * ch.ζ`. -/
noncomputable def plonkKZGVerify (n : ℕ) [NeZero n] (srs : KZGSRS P desc tSrs)
    (k : Fin 3 → ZMod (P.G₀.order desc)) (ω : ZMod (P.G₀.order desc))
    (vk : PlonkKZGVK (P.G₀.Carrier desc))
    (pf : PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) : Bool :=
  plonkKZGEvalCheck n k ((lagrangeZero (n := n) ω).eval ch.ζ) pf ch &&
    kzgVerifySingle srs (∑ i : Fin 13, r i • plonkKZGComms vk pf i) ch.ζ
      (∑ i : Fin 13, r i * plonkKZGEvals pf i) pf.πζ &&
    kzgVerifySingle srs pf.comZ (ω * ch.ζ) pf.evalZω pf.πZω

theorem plonkKZGVerify_eq_true_iff (n : ℕ) [NeZero n] (srs : KZGSRS P desc tSrs)
    (k : Fin 3 → ZMod (P.G₀.order desc)) (ω : ZMod (P.G₀.order desc))
    (vk : PlonkKZGVK (P.G₀.Carrier desc))
    (pf : PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    plonkKZGVerify n srs k ω vk pf ch r = true ↔
      plonkKZGEvalCheck n k ((lagrangeZero (n := n) ω).eval ch.ζ) pf ch = true ∧
        kzgVerifySingle srs (∑ i : Fin 13, r i • plonkKZGComms vk pf i) ch.ζ
          (∑ i : Fin 13, r i * plonkKZGEvals pf i) pf.πζ = true ∧
        kzgVerifySingle srs pf.comZ (ω * ch.ζ) pf.evalZω pf.πZω = true := by
  simp [plonkKZGVerify, and_assoc]

/-- Honest-commitment, honest-opening KZG proof for an arbitrary 5-tuple of polynomials
`(a, b, c, Z, tPoly)` at challenges `(ch, r)` (requiring no trapdoor `τ`). -/
@[expose] noncomputable def plonkKZGProofOfPolys {n : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc))
    (a b c Z tPoly : Polynomial (ZMod (P.G₀.order desc)))
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) :=
  let polys := plonkKZGPolys C k ω a b c Z tPoly
  { comA := kzgCommit srs a
    comB := kzgCommit srs b
    comC := kzgCommit srs c
    comZ := kzgCommit srs Z
    comT := kzgCommit srs tPoly
    evalA := a.eval ch.ζ
    evalB := b.eval ch.ζ
    evalC := c.eval ch.ζ
    evalZ := Z.eval ch.ζ
    evalT := tPoly.eval ch.ζ
    evalQL := (subgroupInterp n ω C.qL).eval ch.ζ
    evalQR := (subgroupInterp n ω C.qR).eval ch.ζ
    evalQM := (subgroupInterp n ω C.qM).eval ch.ζ
    evalQO := (subgroupInterp n ω C.qO).eval ch.ζ
    evalQC := (subgroupInterp n ω C.qC).eval ch.ζ
    evalSσ j := (permSigPoly k ω C.σ j).eval ch.ζ
    evalZω := Z.eval (ω * ch.ζ)
    πζ := ∑ i : Fin 13, r i • (kzgOpenSingle srs (polys i) ch.ζ).proof
    πZω := (kzgOpenSingle srs Z (ω * ch.ζ)).proof }

/-- Honest KZG-compiled PLONK prover. -/
@[expose] noncomputable def plonkKZGProve {n : ℕ} [NeZero n] (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (w : PlonkWitness (ZMod (P.G₀.order desc)) n)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) :=
  let a := subgroupInterp n ω w.a
  let b := subgroupInterp n ω w.b
  let c := subgroupInterp n ω w.c
  let Z := plonkGrandProd k ω C.σ w ch.β ch.γ
  let tPoly := plonkQuotPoly C k ω a b c Z ch.β ch.γ ch.α
  plonkKZGProofOfPolys srs C k ω a b c Z tPoly ch r

private theorem eval_sum_smul {F : Type*} [CommRing F] {m : ℕ} (r : Fin m → F)
    (p : Fin m → F[X]) (ζ : F) :
    (∑ i : Fin m, r i • p i).eval ζ = ∑ i : Fin m, r i * (p i).eval ζ := by
  change evalRingHom ζ (∑ i : Fin m, r i • p i) = _
  simp [map_sum, smul_eq_C_mul]

private theorem natDegree_sum_smul_le {F : Type*} [CommRing F] {m d : ℕ} (r : Fin m → F)
    (p : Fin m → F[X]) (hp : ∀ i, (p i).natDegree ≤ d) :
    (∑ i : Fin m, r i • p i).natDegree ≤ d :=
  (natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ =>
    (natDegree_smul_le _ _).trans (hp i)

private theorem plonkKZGPolys_natDegree_le {F : Type*} [Field F] {n d : ℕ}
    (hd : n - 1 ≤ d) (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    {a b c Z tPoly : F[X]} (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hc : c.natDegree ≤ d) (hZ : Z.natDegree ≤ d) (htp : tPoly.natDegree ≤ d) (i : Fin 13) :
    (plonkKZGPolys C k ω a b c Z tPoly i).natDegree ≤ d := by
  fin_cases i <;> first
    | exact ha | exact hb | exact hc | exact hZ | exact htp
    | exact (natDegree_subgroupInterp_le ω _).trans hd
    | exact (natDegree_permSigPoly_le k ω C.σ _).trans hd

private theorem plonkKZGComms_eq_kzgCommit {n : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (a b c Z tPoly : Polynomial (ZMod (P.G₀.order desc)))
    (pf : PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (hA : pf.comA = kzgCommit srs a) (hB : pf.comB = kzgCommit srs b)
    (hC : pf.comC = kzgCommit srs c) (hZ : pf.comZ = kzgCommit srs Z)
    (hT : pf.comT = kzgCommit srs tPoly) (i : Fin 13) :
    plonkKZGComms (plonkKZGPreprocess srs C k ω) pf i =
      kzgCommit srs (plonkKZGPolys C k ω a b c Z tPoly i) := by
  fin_cases i <;> simp [plonkKZGComms, plonkKZGPolys, plonkKZGPreprocess, hA, hB, hC, hZ, hT]

/-- For any degree-`≤ tSrs` polynomials `(a, b, c, Z, tPoly)` (with `n - 1 ≤ tSrs`),
`plonkKZGVerify` on `plonkKZGProofOfPolys` equals `plonkPIOPVerify`. -/
theorem plonkKZGVerify_proofOfPolys {n : ℕ} [NeZero n] (htSrs : n - 1 ≤ tSrs)
    (τ : ZMod (P.G₀.order desc)) (C : PlonkCircuit (ZMod (P.G₀.order desc)) n)
    (k : Fin 3 → ZMod (P.G₀.order desc)) (ω : ZMod (P.G₀.order desc))
    {a b c Z tPoly : Polynomial (ZMod (P.G₀.order desc))}
    (ha : a.natDegree ≤ tSrs) (hb : b.natDegree ≤ tSrs) (hc : c.natDegree ≤ tSrs)
    (hZ : Z.natDegree ≤ tSrs) (htp : tPoly.natDegree ≤ tSrs)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc tSrs τ
    plonkKZGVerify n srs k ω (plonkKZGPreprocess srs C k ω)
      (plonkKZGProofOfPolys srs C k ω a b c Z tPoly ch r) ch r =
    plonkPIOPVerify C k ω a b c Z tPoly ch := by
  intro srs
  let polys := plonkKZGPolys C k ω a b c Z tPoly
  let pf := plonkKZGProofOfPolys srs C k ω a b c Z tPoly ch r
  have hdeg : ∀ i : Fin 13, (polys i).natDegree ≤ tSrs :=
    plonkKZGPolys_natDegree_le htSrs C k ω ha hb hc hZ htp
  have hcomms : ∀ i : Fin 13,
      plonkKZGComms (plonkKZGPreprocess srs C k ω) pf i = kzgCommit srs (polys i) :=
    plonkKZGComms_eq_kzgCommit srs C k ω a b c Z tPoly pf rfl rfl rfl rfl rfl
  have hevals : ∀ i : Fin 13, plonkKZGEvals pf i = (polys i).eval ch.ζ := fun i => by
    fin_cases i <;> rfl
  have hbatch : kzgVerifySingle srs
      (∑ i : Fin 13, r i • plonkKZGComms (plonkKZGPreprocess srs C k ω) pf i) ch.ζ
      (∑ i : Fin 13, r i * plonkKZGEvals pf i) pf.πζ = true := by
    simp_rw [hcomms, hevals]
    rw [← kzgCommit_sum_smul Finset.univ srs r polys, ← eval_sum_smul r polys ch.ζ]
    simpa only [pf, plonkKZGProofOfPolys, polys, kzgOpenSingle_sum_smul_proof] using
      kzgVerifySingle_openSingle τ (natDegree_sum_smul_le r polys hdeg) ch.ζ
  have hZω : kzgVerifySingle srs pf.comZ (ω * ch.ζ) pf.evalZω pf.πZω = true := by
    simpa only [pf, plonkKZGProofOfPolys, srs] using kzgVerifySingle_openSingle τ hZ (ω * ch.ζ)
  change plonkKZGVerify n srs k ω (plonkKZGPreprocess srs C k ω) pf ch r =
    plonkPIOPVerify C k ω a b c Z tPoly ch
  rw [Bool.eq_iff_iff, plonkKZGVerify_eq_true_iff, hbatch, hZω, plonkPIOPVerify_eq_true_iff,
    eval_plonkAggPoly]
  simp [plonkKZGEvalCheck, pf, plonkKZGProofOfPolys]

/-- **PLONK + KZG Completeness**: for any honest SRS of degree `tSrs ≥ 3 * n - 1`, any satisfied
circuit `(C, w)` with primitive `n`-th root `ω`, and any challenges `(ch, r)` with nonzero
grand-product denominators, `plonkKZGProve` produces a proof accepted by `plonkKZGVerify`. -/
theorem plonkKZG_complete {n : ℕ} [NeZero n] (htSrs : 3 * n - 1 ≤ tSrs)
    (τ : ZMod (P.G₀.order desc)) (C : PlonkCircuit (ZMod (P.G₀.order desc)) n)
    (k : Fin 3 → ZMod (P.G₀.order desc)) {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω n)
    (w : PlonkWitness (ZMod (P.G₀.order desc)) n)
    (hgate : PlonkGateSat C w) (hcopy : PlonkCopySat C w)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) (r : Fin 13 → ZMod (P.G₀.order desc))
    (hden : ∀ p : Fin 3 × Fin n, wireVal w p + ch.β * tag k ω (C.σ p) + ch.γ ≠ 0) :
    let srs := KZGSRS.setup P desc tSrs τ
    let vk := plonkKZGPreprocess srs C k ω
    let pf := plonkKZGProve srs C k ω w ch r
    plonkKZGVerify n srs k ω vk pf ch r = true := by
  intro srs vk pf
  obtain ⟨_, hquot_mul, ht_deg⟩ :=
    plonkPIOP_complete C k hω w hgate hcopy ch.β ch.γ ch.α hden
  have hn1 : n - 1 ≤ tSrs := by omega
  change plonkKZGVerify n srs k ω vk (plonkKZGProofOfPolys srs C k ω _ _ _ _ _ ch r) ch r = true
  rw [plonkKZGVerify_proofOfPolys hn1 τ C k ω ((natDegree_subgroupInterp_le ω _).trans hn1)
    ((natDegree_subgroupInterp_le ω _).trans hn1) ((natDegree_subgroupInterp_le ω _).trans hn1)
    ((natDegree_plonkGrandProd_le k ω C.σ w ch.β ch.γ).trans hn1) (ht_deg.trans htSrs),
    plonkPIOPVerify_eq_true_iff]
  simpa only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (eval ch.ζ) hquot_mul.symm

/-- `τ`-free shifted-trapdoor extractor for a KZG-compiled PLONK proof: compares `Z(ω * ζ)` and
the batched evaluation at `ζ` against the honest polynomial evaluations and returns
`kzgExtractTrapdoor` on the first forged opening (or `none` when both match). -/
@[expose] noncomputable def plonkKZGExtract {n : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (a b c Z tPoly : Polynomial (ZMod (P.G₀.order desc)))
    (pf : PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (ζ : ZMod (P.G₀.order desc)) (r : Fin 13 → ZMod (P.G₀.order desc)) :
    Option (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  if pf.evalZω ≠ Z.eval (ω * ζ) then
    some (ω * ζ,
      kzgExtractTrapdoor pf.evalZω pf.πZω (Z.eval (ω * ζ))
        (kzgOpenSingle srs Z (ω * ζ)).proof)
  else
    let comb := ∑ i : Fin 13, r i • plonkKZGPolys C k ω a b c Z tPoly i
    let claimed := ∑ i : Fin 13, r i * plonkKZGEvals pf i
    if claimed ≠ comb.eval ζ then
      some (ζ, kzgExtractTrapdoor claimed pf.πζ (comb.eval ζ) (kzgOpenSingle srs comb ζ).proof)
    else
      none

/-- `plonkKZGExtract` always returns `none` on `plonkKZGProofOfPolys`, since every claimed scalar
evaluation equals the honest polynomial evaluation. -/
theorem plonkKZGExtract_proofOfPolys {n : ℕ} (srs : KZGSRS P desc tSrs)
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc))
    (a b c Z tPoly : Polynomial (ZMod (P.G₀.order desc)))
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc)))
    (r : Fin 13 → ZMod (P.G₀.order desc)) :
    plonkKZGExtract srs C k ω a b c Z tPoly
      (plonkKZGProofOfPolys srs C k ω a b c Z tPoly ch r) ch.ζ r = none := by
  have hevals : ∀ i : Fin 13,
      plonkKZGEvals (plonkKZGProofOfPolys srs C k ω a b c Z tPoly ch r) i =
        (plonkKZGPolys C k ω a b c Z tPoly i).eval ch.ζ := fun i => by
    fin_cases i <;> rfl
  have hbatch :
      (∑ i : Fin 13, r i * plonkKZGEvals (plonkKZGProofOfPolys srs C k ω a b c Z tPoly ch r) i) =
        (∑ i : Fin 13, r i • plonkKZGPolys C k ω a b c Z tPoly i).eval ch.ζ := by
    simp_rw [hevals]
    exact (eval_sum_smul r _ ch.ζ).symm
  rw [plonkKZGExtract, hbatch]
  simp [plonkKZGProofOfPolys]

/-- Known-polynomial algebraic step toward KZG-compiled PLONK soundness (not full PLONK knowledge
soundness or computational `q`-SDH soundness): assuming `(a, b, c, Z, tPoly)` are known degree-`≤
tSrs` polynomials (`n - 1 ≤ tSrs`) matching the commitments in `vk` and `pf`, any proof accepted by
`plonkKZGVerify` satisfies either:
1. `plonkPIOPVerify` at `ch`, or
2. the `τ`-free extractor `plonkKZGExtract` returns `some (z, w)` with `τ ≠ z`,
   `w = (τ - z)⁻¹ • g₀`, and `e(w, [τ]₁ - z • g₁) = g_T`, or
3. the batched linear combination `∑ i, r i * eval_i` collides with `∑ i, r i * (polys i).eval ζ`
   despite some individual `eval_i ≠ (polys i).eval ζ`. -/
theorem plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl {n : ℕ} [NeZero n]
    (htSrs : n - 1 ≤ tSrs) (τ : ZMod (P.G₀.order desc))
    (C : PlonkCircuit (ZMod (P.G₀.order desc)) n) (k : Fin 3 → ZMod (P.G₀.order desc))
    (ω : ZMod (P.G₀.order desc)) (a b c Z tPoly : Polynomial (ZMod (P.G₀.order desc)))
    (ha : a.natDegree ≤ tSrs) (hb : b.natDegree ≤ tSrs) (hc : c.natDegree ≤ tSrs)
    (hZ : Z.natDegree ≤ tSrs) (htp : tPoly.natDegree ≤ tSrs)
    (pf : PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (hcomA : pf.comA = kzgCommit (KZGSRS.setup P desc tSrs τ) a)
    (hcomB : pf.comB = kzgCommit (KZGSRS.setup P desc tSrs τ) b)
    (hcomC : pf.comC = kzgCommit (KZGSRS.setup P desc tSrs τ) c)
    (hcomZ : pf.comZ = kzgCommit (KZGSRS.setup P desc tSrs τ) Z)
    (hcomT : pf.comT = kzgCommit (KZGSRS.setup P desc tSrs τ) tPoly)
    (ch : GrandProdChallenges (ZMod (P.G₀.order desc))) (r : Fin 13 → ZMod (P.G₀.order desc))
    (hver : plonkKZGVerify n (KZGSRS.setup P desc tSrs τ) k ω
      (plonkKZGPreprocess (KZGSRS.setup P desc tSrs τ) C k ω) pf ch r = true) :
    let srs := KZGSRS.setup P desc tSrs τ
    plonkPIOPVerify C k ω a b c Z tPoly ch = true ∨
      (∃ z w, plonkKZGExtract srs C k ω a b c Z tPoly pf ch.ζ r = some (z, w) ∧
        τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
        P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc) ∨
      ((∃ i : Fin 13, (plonkKZGPolys C k ω a b c Z tPoly i).eval ch.ζ ≠ plonkKZGEvals pf i) ∧
        (∑ i : Fin 13, r i * (plonkKZGPolys C k ω a b c Z tPoly i).eval ch.ζ =
          ∑ i : Fin 13, r i * plonkKZGEvals pf i)) := by
  intro srs
  let polys := plonkKZGPolys C k ω a b c Z tPoly
  rw [plonkKZGVerify_eq_true_iff] at hver
  rcases hver with ⟨hev_check, hbatch_ver, hZω_ver⟩
  by_cases hZω_eq : pf.evalZω = Z.eval (ω * ch.ζ)
  · by_cases hbatch_eq : (∑ i : Fin 13, r i * plonkKZGEvals pf i) =
        (∑ i : Fin 13, r i • polys i).eval ch.ζ
    · by_cases hall_eq : ∀ i : Fin 13, (polys i).eval ch.ζ = plonkKZGEvals pf i
      · left
        have hrw : ∀ i : Fin 13, plonkKZGEvals pf i = (polys i).eval ch.ζ := fun i =>
          (hall_eq i).symm
        simp only [plonkKZGEvalCheck, decide_eq_true_eq] at hev_check
        rw [plonkPIOPVerify_eq_true_iff, eval_plonkAggPoly]
        rw [show pf.evalA = a.eval ch.ζ from hrw 0, show pf.evalB = b.eval ch.ζ from hrw 1,
          show pf.evalC = c.eval ch.ζ from hrw 2, show pf.evalZ = Z.eval ch.ζ from hrw 3,
          show pf.evalT = tPoly.eval ch.ζ from hrw 4,
          show pf.evalQL = (subgroupInterp n ω C.qL).eval ch.ζ from hrw 5,
          show pf.evalQR = (subgroupInterp n ω C.qR).eval ch.ζ from hrw 6,
          show pf.evalQM = (subgroupInterp n ω C.qM).eval ch.ζ from hrw 7,
          show pf.evalQO = (subgroupInterp n ω C.qO).eval ch.ζ from hrw 8,
          show pf.evalQC = (subgroupInterp n ω C.qC).eval ch.ζ from hrw 9,
          show pf.evalSσ 0 = (permSigPoly k ω C.σ 0).eval ch.ζ from hrw 10,
          show pf.evalSσ 1 = (permSigPoly k ω C.σ 1).eval ch.ζ from hrw 11,
          show pf.evalSσ 2 = (permSigPoly k ω C.σ 2).eval ch.ζ from hrw 12, hZω_eq] at hev_check
        exact hev_check
      · right; right
        push Not at hall_eq
        exact ⟨hall_eq, (eval_sum_smul r polys ch.ζ).symm.trans hbatch_eq.symm⟩
    · right; left
      let comb := ∑ i : Fin 13, r i • polys i
      let claimed := ∑ i : Fin 13, r i * plonkKZGEvals pf i
      have hcomms : ∀ i : Fin 13,
          plonkKZGComms (plonkKZGPreprocess srs C k ω) pf i = kzgCommit srs (polys i) :=
        plonkKZGComms_eq_kzgCommit srs C k ω a b c Z tPoly pf hcomA hcomB hcomC hcomZ hcomT
      have hcomb_comm :
          (∑ i : Fin 13, r i • plonkKZGComms (plonkKZGPreprocess srs C k ω) pf i) =
          kzgCommit srs comb := by
        simp_rw [hcomms]
        exact (kzgCommit_sum_smul Finset.univ srs r polys).symm
      rw [hcomb_comm] at hbatch_ver
      have hcomb_deg : comb.natDegree ≤ tSrs := natDegree_sum_smul_le r polys
        (plonkKZGPolys_natDegree_le htSrs C k ω ha hb hc hZ htp)
      refine ⟨ch.ζ, kzgExtractTrapdoor claimed pf.πζ (comb.eval ch.ζ)
        (kzgOpenSingle srs comb ch.ζ).proof, ?_, ?_⟩
      · simp [plonkKZGExtract, hZω_eq, hbatch_eq, comb, claimed, polys]
      · exact extractTrapdoor_of_equivocation τ (kzgCommit srs comb) ch.ζ claimed pf.πζ
          (comb.eval ch.ζ) (kzgOpenSingle srs comb ch.ζ).proof hbatch_eq hbatch_ver
          (kzgVerifySingle_openSingle τ hcomb_deg ch.ζ)
  · right; left
    rw [hcomZ] at hZω_ver
    refine ⟨ω * ch.ζ, kzgExtractTrapdoor pf.evalZω pf.πZω (Z.eval (ω * ch.ζ))
      (kzgOpenSingle srs Z (ω * ch.ζ)).proof, ?_, ?_⟩
    · simp [plonkKZGExtract, hZω_eq]
    · exact extractTrapdoor_of_equivocation τ (kzgCommit srs Z) (ω * ch.ζ) pf.evalZω pf.πZω
        (Z.eval (ω * ch.ζ)) (kzgOpenSingle srs Z (ω * ch.ζ)).proof hZω_eq hZω_ver
        (kzgVerifySingle_openSingle τ hZ (ω * ch.ζ))

/-- Event predicate for `plonkKZG_escape_prob_le`: `plonkKZGVerify` accepts while the `τ`-free
extractor `plonkKZGExtract` does not return a valid shifted-trapdoor witness `(z, w)`. -/
@[expose] def plonkKZGEscape {P : PairingGroupFamily} {desc : P.G₀.Desc} {n tSrs : ℕ} [NeZero n]
    (τ : ZMod (P.G₀.order desc)) (C : PlonkCircuit (ZMod (P.G₀.order desc)) n)
    (k : Fin 3 → ZMod (P.G₀.order desc)) (ω : ZMod (P.G₀.order desc))
    (a b c : Polynomial (ZMod (P.G₀.order desc)))
    (Z_strat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (t_strat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (pf_base : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (πζ_strat : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → P.G₀.Carrier desc)
    (x : GrandProdChallenges (ZMod (P.G₀.order desc)) × (Fin 13 → ZMod (P.G₀.order desc))) : Prop :=
  let ch := x.1
  let r := x.2
  let srs := KZGSRS.setup P desc tSrs τ
  let pf := { pf_base ch with πζ := πζ_strat ch r }
  plonkKZGVerify n srs k ω (plonkKZGPreprocess srs C k ω) pf ch r = true ∧
    ∀ z w, plonkKZGExtract srs C k ω a b c (Z_strat ch.β ch.γ) (t_strat ch.β ch.γ ch.α)
        pf ch.ζ r = some (z, w) →
      ¬ (τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
        P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc)

/-- Known-polynomial algebraic escape-probability step toward KZG-compiled PLONK soundness (not
full AGM knowledge soundness or a computational `q`-SDH PPT reduction): assuming commitments arise
from known polynomials of degree at most `tSrs` (the only degree bound an SRS representation gives,
with `n ≤ tSrs`), for fixed degree-`≤ tSrs` witness polynomials `(a, b, c)` failing `PlonkSat C w`,
adaptive degree-`≤ tSrs` strategies `(Z_strat, t_strat)`, faithful base proof commitments fixed
before `r`, and arbitrary batched opening strategies `πζ_strat`, the probability over uniform
`(ch, r)` that `plonkKZGVerify` accepts without `plonkKZGExtract` returning a valid
shifted-trapdoor witness is at most `(3 * n + 4 * tSrs + 3) / q` (by `plonkPIOP_sound_le` at
`D = tSrs` plus `1 / q` from batch-evaluation collision). -/
theorem plonkKZG_escape_prob_le {n : ℕ} [NeZero n] (htSrs : n ≤ tSrs)
    (τ : ZMod (P.G₀.order desc)) (C : PlonkCircuit (ZMod (P.G₀.order desc)) n)
    (k : Fin 3 → ZMod (P.G₀.order desc)) {ω : ZMod (P.G₀.order desc)} (hω : IsPrimitiveRoot ω n)
    (hinj : Function.Injective (tag (n := n) k ω))
    (a b c : Polynomial (ZMod (P.G₀.order desc)))
    (ha : a.natDegree ≤ tSrs) (hb : b.natDegree ≤ tSrs) (hc : c.natDegree ≤ tSrs)
    (Z_strat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (hZ : ∀ β γ, (Z_strat β γ).natDegree ≤ tSrs)
    (t_strat : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) →
      Polynomial (ZMod (P.G₀.order desc)))
    (htp : ∀ β γ α, (t_strat β γ α).natDegree ≤ tSrs)
    (pf_base : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      PlonkKZGProof (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc))
    (πζ_strat : GrandProdChallenges (ZMod (P.G₀.order desc)) →
      (Fin 13 → ZMod (P.G₀.order desc)) → P.G₀.Carrier desc)
    (hcomA : ∀ ch, (pf_base ch).comA = kzgCommit (KZGSRS.setup P desc tSrs τ) a)
    (hcomB : ∀ ch, (pf_base ch).comB = kzgCommit (KZGSRS.setup P desc tSrs τ) b)
    (hcomC : ∀ ch, (pf_base ch).comC = kzgCommit (KZGSRS.setup P desc tSrs τ) c)
    (hcomZ : ∀ ch, (pf_base ch).comZ = kzgCommit (KZGSRS.setup P desc tSrs τ) (Z_strat ch.β ch.γ))
    (hcomT : ∀ ch,
      (pf_base ch).comT = kzgCommit (KZGSRS.setup P desc tSrs τ) (t_strat ch.β ch.γ ch.α))
    (hunsat : ¬ PlonkSat C
      ⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
        fun i => c.eval (subgroupNodes n ω i)⟩) :
    (PMF.uniformOfFintype (GrandProdChallenges (ZMod (P.G₀.order desc)) ×
        (Fin 13 → ZMod (P.G₀.order desc)))).toOuterMeasure
      {x | plonkKZGEscape (P := P) (desc := desc) (tSrs := tSrs) τ C k ω a b c Z_strat t_strat
        pf_base πζ_strat x} ≤
      ((3 * n + 4 * tSrs + 3 : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  let q := P.G₀.order desc
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
    (fun ch => plonkPIOPVerify C k ω a b c (Z_strat ch.β ch.γ) (t_strat ch.β ch.γ ch.α) ch ≠ true)
    _ (p_top := ((3 * n + 4 * tSrs + 2 : ℕ) : ℝ≥0∞) / q) (p_bot := (1 : ℝ≥0∞) / q) ?_ ?_).trans
    (by rw [← ENNReal.add_div]; gcongr; norm_cast)
  · have hpiop := plonkPIOP_sound_le htSrs C k hω hinj a b c ha hb hc Z_strat hZ t_strat
      (fun β γ α => (Nat.add_le_add_right (htp β γ α) _).trans (by omega)) hunsat
    rw [hcard] at hpiop
    simpa only [not_not] using hpiop
  · intro ch hpiop_ne
    let polys := plonkKZGPolys C k ω a b c (Z_strat ch.β ch.γ) (t_strat ch.β ch.γ ch.α)
    let evals := plonkKZGEvals (pf_base ch)
    have hevals_eq : ∀ r : Fin 13 → ZMod q,
        plonkKZGEvals { pf_base ch with πζ := πζ_strat ch r } = evals := fun r => by
      funext i; fin_cases i <;> rfl
    have hesc_coll : ∀ r : Fin 13 → ZMod q,
        plonkKZGEscape (P := P) (desc := desc) (tSrs := tSrs) τ C k ω a b c Z_strat t_strat
          pf_base πζ_strat (ch, r) →
        (∃ i : Fin 13, (polys i).eval ch.ζ ≠ evals i) ∧
          (∑ i : Fin 13, r i * (polys i).eval ch.ζ = ∑ i : Fin 13, r i * evals i) := by
      intro r ⟨hver, hno_ext⟩
      rcases plonkKZGVerify_piop_or_extractTrapdoor_or_batchColl (by omega) τ C k ω a b c
        (Z_strat ch.β ch.γ) (t_strat ch.β ch.γ ch.α) ha hb hc (hZ ch.β ch.γ)
        (htp ch.β ch.γ ch.α) { pf_base ch with πζ := πζ_strat ch r }
        (hcomA ch) (hcomB ch) (hcomC ch) (hcomZ ch) (hcomT ch) ch r hver with
        hpiop | ⟨z, w, hext, htrap⟩ | ⟨hdi, hcoll⟩
      · exact absurd hpiop hpiop_ne
      · exact absurd htrap (hno_ext z w hext)
      · rw [hevals_eq r] at hdi hcoll
        exact ⟨hdi, hcoll⟩
    by_cases hdiff : ∃ i : Fin 13, (polys i).eval ch.ζ ≠ evals i
    · obtain ⟨i₀, hi₀⟩ := hdiff
      have hsub : {r : Fin 13 → ZMod q | plonkKZGEscape (P := P) (desc := desc) (tSrs := tSrs) τ C
          k ω a b c Z_strat t_strat pf_base πζ_strat (ch, r)} ⊆
          {r : Fin 13 → ZMod q | ∑ i : Fin 13, r i * (polys i).eval ch.ζ =
            ∑ i : Fin 13, r i * evals i} := fun r hr => (hesc_coll r hr).2
      have hbatch :=
        (toOuterMeasure_batchEval_eq (fun p z => Polynomial.eval z p) polys ch.ζ evals hi₀).le
      rw [hcard] at hbatch
      exact (MeasureTheory.measure_mono hsub).trans hbatch
    · have hemp : {r : Fin 13 → ZMod q | plonkKZGEscape (P := P) (desc := desc) (tSrs := tSrs) τ C
          k ω a b c Z_strat t_strat pf_base πζ_strat (ch, r)} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hr => hdiff (hesc_coll r hr).1
      change (PMF.uniformOfFintype (Fin 13 → ZMod q)).toOuterMeasure
        {r : Fin 13 → ZMod q | plonkKZGEscape (P := P) (desc := desc) (tSrs := tSrs) τ C
          k ω a b c Z_strat t_strat pf_base πζ_strat (ch, r)} ≤ (1 : ℝ≥0∞) / q
      rw [hemp]
      simp

end Compilation

end Cslib.Crypto.Protocols.Plonk
