/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Protocols.Plookup.KZG
import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.KZG.Scheme
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Interactive Algebraic-Prover Soundness of KZG-Compiled Plookup

Original formalization (a step toward #13158) proving interactive word-level algebraic-prover
soundness for the KZG-compiled Plookup protocol (`CslibFrontier.Crypto.Protocols.Plookup.KZG`) via
a uniform strict-PPT reduction to `BonehBoyenSig.QSDHHard` (novel to this library; background
motivation appears in `## References`).

In the algebraic-prover (AGM coefficient-representation) model, an interactive four-round
word-level prover outputs, alongside each commitment bit string, a candidate coefficient vector
over the KZG SRS power basis `[G₀, τ • G₀, …, τ ^ tSrs • G₀]`. The soundness game rejects any
representation whose coefficient vector exceeds length `tSrs + 1` or fails to match
`P.G₀.groupMsmWord desc coeffs powers`, requires valid KZG openings
(`IsValidEncodedPlookupOpenings`), and checks the Plookup subgroup identity (`plookupCheckEq`).
It rewards cheating when the committed witness polynomial `fPoly` evaluates outside the public
lookup table on the `d + 1` witness nodes.

## Scope

Key model boundaries of this interactive algebraic-prover soundness theorem:

* **Interactive four-round public-coin model**: the soundness game executes four explicit
  interactive public-coin rounds without Fiat–Shamir compilation, random-oracle queries, or
  zero-knowledge blinding.
* **Exact uniform challenges vs `sampleExp`**: `plookupKZGAGMSoundGame` samples the trapdoor `τ`
  (including `0`) and verifier challenges `(β, γ, v, ζ)` from exact `uniformOfFintype (ZMod q)`,
  whereas the reduction `plookupAGMToQSDH` samples its internal challenges via `P.G₀.sampleExp`,
  incurring an additional `4 / 2 ^ n` statistical loss.
* **Asymmetric single-point SRS**: `PlookupKZGPublicInput` supplies the `G₀` power table `[τ ^ i]₀`
  and only the single `G₁` trapdoor pair `(G₁, τ • G₁)`, omitting higher `G₁` powers `g1Pow i`
  for `i ≥ 2`.
* **Existential openings and absent completeness**: `IsValidEncodedPlookupOpenings` checks existence
  of verifying decoded KZG opening proofs against the committed words; honest completeness is
  treated separately in `CslibFrontier.Crypto.Protocols.Plookup.KZG` (`plookupKZG_complete`, which
  requires `2 * d + 2 ≤ tSrs` for quotient degree `≤ 2 * d + 2`, stronger than `d + 1 ≤ tSrs`).
* **Fixed non-adaptive table and straight-line coefficient output**: `spec.ω` and `spec.table` are
  fixed in advance per `(n, desc)` by `PlookupKZGSpec`, and algebraic extraction operates strictly
  on the straight-line SRS coefficient lists output alongside the prover's commitments.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupKZGPublicInput`,
  `Cslib.Crypto.Protocols.Plookup.PlookupAlgCommit₁`,
  `Cslib.Crypto.Protocols.Plookup.PlookupAlgCommit₂`,
  `Cslib.Crypto.Protocols.Plookup.PlookupAlgCommit₃`,
  `Cslib.Crypto.Protocols.Plookup.PlookupKZGAlgebraicProver`: public input, round outputs, and
  uniform strict-PPT multi-round algebraic prover interface.
* `Cslib.Crypto.Protocols.Plookup.PlookupKZGSpec`: protocol specification fixing SRS degree,
  setup distribution, table/witness size, root of unity, and lookup table.
* `Cslib.Crypto.Protocols.Plookup.IsValidKZGAlgebraicRep`,
  `Cslib.Crypto.Protocols.Plookup.IsValidPlookupAlgCommits`,
  `Cslib.Crypto.Protocols.Plookup.plookupTableVec`,
  `Cslib.Crypto.Protocols.Plookup.plookupOpenWordsToEvals`,
  `Cslib.Crypto.Protocols.Plookup.IsPlookupAGMCheat`,
  `Cslib.Crypto.Protocols.Plookup.plookupKZGAGMSoundGame`,
  `Cslib.Crypto.Protocols.Plookup.PlookupKZGAGMSound`: algebraic-prover soundness game, decoded
  table/evaluation helpers, and asymptotic soundness predicate.
* `Cslib.Crypto.Protocols.Plookup.plookupAGMToQSDH`: strict-PPT reduction to
  `BonehBoyenSig.QSDHAdversary`, factored through `plookupTranscriptToQSDH`.

## Main results

* `Cslib.Crypto.Protocols.Plookup.succProbability_plookupKZGAGMSoundGame_le`: concrete reduction
  bound combining the `(4 * d n + 3 * tSrs n + 8) * E[1 / order desc]` Schwartz–Zippel escape
  loss (via `plookupIOP_sound_le`), the `4 / 2 ^ n` challenge-sampling hop via `sampleExp`, and the
  `q`-SDH advantage of `plookupAGMToQSDH` (via
  `succProbability_plookupKZGTranscriptBindGame_le_qsdhGame`).
* `Cslib.Crypto.Protocols.Plookup.isPPT_plookupAGMToQSDH`: strict-PPT preservation for
  `plookupAGMToQSDH`.
* `Cslib.Crypto.Protocols.Plookup.plookupKZGAGMSound_of_qsdhHard`: original asymptotic AGM
  soundness of KZG-compiled Plookup under `BonehBoyenSig.QSDHHard` (the inverse-order escape term is
  negligible because `BonehBoyenSig.qsdhGuessGen` witnesses superpolynomial group order).

## References

Background references motivating KZG-compiled Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Kate, G. M. Zaverucha, and I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], ASIACRYPT 2010.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.BonehBoyenSig Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

section Interface

/-- Public word-level input passed to an algebraic KZG-Plookup prover. -/
structure PlookupKZGPublicInput (P : PairingGroupFamily) where
  /-- Pairing group description. -/
  desc : P.G₀.Desc
  /-- Encoded `G₀` SRS powers `[G₀, τ • G₀, …, τ ^ tSrs • G₀]`. -/
  g0Powers : List (List Bool)
  /-- Encoded `G₁` generator `G₁`. -/
  g1Gen : List Bool
  /-- Encoded `G₁` trapdoor element `τ • G₁`. -/
  g1Tau : List Bool
  /-- Witness degree index (subgroup size `d + 2`). -/
  d : ℕ
  /-- Subgroup generator modulo `P.G₀.order desc`. -/
  ω : ℕ
  /-- Public lookup table values of length `d + 2`. -/
  table : List ℕ

/-- Prefix-free bit-string encoding of `PlookupKZGPublicInput` in field order
`(desc, g0Powers, g1Gen, g1Tau, d, ω, table)` using `P.G₀.encDesc`, `encList encBits`, `encBits`,
binary `encNat` for `(d, ω)`, and `encList encNat` for `table`. -/
enc_structure encPlookupKZGPublicInput (P : PairingGroupFamily) : PlookupKZGPublicInput P where
  desc : P.G₀.encDesc, g0Powers : (encList encBits), g1Gen : encBits, g1Tau : encBits,
  d : encNat, ω : encNat, table : (encList encNat)

/-- Round-1 output of an algebraic Plookup prover: commitments and SRS-basis coefficient vectors
for `(f, h₁, h₂)`, plus prover state carried to round 2. -/
structure PlookupAlgCommit₁ where
  /-- Commitment to witness polynomial `f`. -/
  commF : List Bool
  /-- Candidate SRS coefficients for `f`. -/
  coeffsF : List ℕ
  /-- Commitment to sorted half `h₁`. -/
  commH₁ : List Bool
  /-- Candidate SRS coefficients for `h₁`. -/
  coeffsH₁ : List ℕ
  /-- Commitment to sorted half `h₂`. -/
  commH₂ : List Bool
  /-- Candidate SRS coefficients for `h₂`. -/
  coeffsH₂ : List ℕ
  /-- Internal prover state passed to subsequent rounds. -/
  state : List Bool

/-- Bit-string encoding of `PlookupAlgCommit₁`. -/
enc_structure encPlookupAlgCommit₁ : PlookupAlgCommit₁ where
  commF : encBits, coeffsF : (encList encNat), commH₁ : encBits, coeffsH₁ : (encList encNat),
  commH₂ : encBits, coeffsH₂ : (encList encNat), state : encBits

/-- Round-2 output of an algebraic Plookup prover: commitment and SRS-basis coefficients for the
grand-product polynomial `Z`, plus state carried to round 3. -/
structure PlookupAlgCommit₂ where
  /-- Commitment to grand-product polynomial `Z`. -/
  commZ : List Bool
  /-- Candidate SRS coefficients for `Z`. -/
  coeffsZ : List ℕ
  /-- Internal prover state passed to subsequent rounds. -/
  state : List Bool

/-- Bit-string encoding of `PlookupAlgCommit₂`. -/
enc_structure encPlookupAlgCommit₂ : PlookupAlgCommit₂ where
  commZ : encBits, coeffsZ : (encList encNat), state : encBits

/-- Round-3 output of an algebraic Plookup prover: commitment and SRS-basis coefficients for the
quotient polynomial `Q`, plus state carried to round 4. -/
structure PlookupAlgCommit₃ where
  /-- Commitment to quotient polynomial `Q`. -/
  commQ : List Bool
  /-- Candidate SRS coefficients for `Q`. -/
  coeffsQ : List ℕ
  /-- Internal prover state passed to the opening round. -/
  state : List Bool

/-- Bit-string encoding of `PlookupAlgCommit₃`. -/
enc_structure encPlookupAlgCommit₃ : PlookupAlgCommit₃ where
  commQ : encBits, coeffsQ : (encList encNat), state : encBits

/-- Prefix-free pair encoding for round 1 of an algebraic Plookup prover: unary security
parameter `n` (`encUnary`) paired with binary/encoded `PlookupKZGPublicInput`. -/
abbrev encPlookupAGMIn₁ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P ↪ List Bool :=
  encProd encUnary (encPlookupKZGPublicInput P)

/-- Prefix-free pair encoding for round 2 of an algebraic Plookup prover in order
`(n, (pub, (state, (β, γ))))`, with unary `n` (`encUnary`), encoded `pub`/`state`, and binary
challenges `β, γ` (`encNat`). -/
abbrev encPlookupAGMIn₂ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ ↪ List Bool :=
  encProd encUnary (encProd (encPlookupKZGPublicInput P) (encProd encBits (encProd encNat encNat)))

/-- Prefix-free pair encoding for round 3 of an algebraic Plookup prover in order
`(n, (pub, (state, (β, (γ, v)))))`, with unary `n` (`encUnary`) and binary challenges
`(β, γ, v)` (`encNat`). -/
abbrev encPlookupAGMIn₃ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encUnary
    (encProd (encPlookupKZGPublicInput P)
      (encProd encBits (encProd encNat (encProd encNat encNat))))

/-- Prefix-free pair encoding for round 4 (opening proofs) of an algebraic Plookup prover in order
`(n, (pub, (state, (β, (γ, (v, ζ))))))`, with unary `n` (`encUnary`) and binary challenges
`(β, γ, v, ζ)` (`encNat`). -/
abbrev encPlookupAGMIn₄ (P : PairingGroupFamily) :
    ℕ × PlookupKZGPublicInput P × List Bool × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd encUnary
    (encProd (encPlookupKZGPublicInput P)
      (encProd encBits (encProd encNat (encProd encNat (encProd encNat encNat)))))

/-- Four-round word-level algebraic prover for KZG-compiled Plookup. -/
structure PlookupKZGAlgebraicProver (P : PairingGroupFamily) where
  /-- Round 1: commit to `(f, h₁, h₂)` along with SRS-basis coefficient vectors. -/
  commit₁ : ℕ → PlookupKZGPublicInput P → ProbComp PlookupAlgCommit₁
  /-- Round 2: given challenges `(β, γ)`, commit to `Z` along with SRS-basis coefficients. -/
  commit₂ : ℕ → PlookupKZGPublicInput P → List Bool → ℕ → ℕ → ProbComp PlookupAlgCommit₂
  /-- Round 3: given challenge `v`, commit to `Q` along with SRS-basis coefficients. -/
  commit₃ : ℕ → PlookupKZGPublicInput P → List Bool → ℕ → ℕ → ℕ → ProbComp PlookupAlgCommit₃
  /-- Round 4: given evaluation challenge `ζ`, produce all 10 KZG openings and evaluations. -/
  openProof :
    ℕ → PlookupKZGPublicInput P → List Bool → ℕ → ℕ → ℕ → ℕ → ProbComp PlookupOpenWords

/-- Uniform strict-PPT complexity predicate for all four rounds of `PlookupKZGAlgebraicProver`. -/
structure PlookupKZGAlgebraicProver.IsPPT {P : PairingGroupFamily}
    (prover : PlookupKZGAlgebraicProver P) : Prop where
  /-- Round 1 runs in uniform strict PPT. -/
  commit₁_ppt : IsPPTOn (encPlookupAGMIn₁ P) encPlookupAlgCommit₁
    (fun x => prover.commit₁ x.1 x.2)
  /-- Round 2 runs in uniform strict PPT. -/
  commit₂_ppt : IsPPTOn (encPlookupAGMIn₂ P) encPlookupAlgCommit₂
    (fun x => prover.commit₂ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  /-- Round 3 runs in uniform strict PPT. -/
  commit₃_ppt : IsPPTOn (encPlookupAGMIn₃ P) encPlookupAlgCommit₃
    (fun x => prover.commit₃ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
  /-- Round 4 runs in uniform strict PPT. -/
  openProof_ppt : IsPPTOn (encPlookupAGMIn₄ P) encPlookupOpenWords
    (fun x => prover.openProof x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)

/-- Specification of a KZG-compiled Plookup instance family over pairing group family `P`. -/
structure PlookupKZGSpec (P : PairingGroupFamily) where
  /-- SRS degree bound at security parameter `n`. -/
  tSrs : ℕ → ℕ
  /-- Group-parameter generator at security parameter `n`. -/
  setup : ℕ → PMF P.G₀.Desc
  /-- Witness vector size index `d n` (subgroup size `d n + 2`). -/
  d : ℕ → ℕ
  /-- Primitive `(d n + 2)`-th root of unity modulo `P.G₀.order desc`. -/
  ω : ℕ → P.G₀.Desc → ℕ
  /-- Public lookup table list of length `d n + 2`. -/
  table : ℕ → P.G₀.Desc → List ℕ
  /-- Polynomial bound on the SRS degree `tSrs`. -/
  tSrs_poly : Cslib.PolynomiallyBounded tSrs
  /-- Witness degree index `d` is computable in unary polynomial time. -/
  d_ppt : ComputableInPolyTime d encUnary encUnary
  /-- Subgroup generator `ω` is computable in polynomial time. -/
  ω_ppt : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => ω p.1 p.2)
    (encProd encUnary P.G₀.encDesc) encNat
  /-- Public table `table` is computable in polynomial time. -/
  table_ppt : ComputableInPolyTime (fun p : ℕ × P.G₀.Desc => table p.1 p.2)
    (encProd encUnary P.G₀.encDesc) (encList encNat)
  /-- SRS accommodates degree `d + 1` interpolants (`d n + 1 ≤ tSrs n`). -/
  d_le_tSrs : ∀ n, d n + 1 ≤ tSrs n
  /-- On every supported group description, `(ω n desc : ZMod q)` is a primitive
  `(d n + 2)`-th root of unity. -/
  isPrimitiveRoot_ω : ∀ n desc, desc ∈ (setup n).support →
    IsPrimitiveRoot (ω n desc : ZMod (P.G₀.order desc)) (d n + 2)
  /-- On every supported group description, `table n desc` has length `d n + 2`. -/
  table_length : ∀ n desc, desc ∈ (setup n).support → (table n desc).length = d n + 2

end Interface

section GameAndVerifier

/-- Validity of a candidate SRS-basis representation `coeffs` for a commitment word `comm`:
rejects coefficient vectors exceeding length `tSrs + 1` as well as mismatches with the MSM over
`powers`. -/
@[expose] def IsValidKZGAlgebraicRep (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (comm : List Bool) (coeffs : List ℕ) : Prop :=
  coeffs.length ≤ tSrs + 1 ∧ comm = P.G₀.groupMsmWord desc coeffs powers

/-- All five prover commitments carry valid degree-bounded SRS-basis representations. -/
@[expose] def IsValidPlookupAlgCommits (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (powers : List (List Bool)) (c₁ : PlookupAlgCommit₁) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) : Prop :=
  IsValidKZGAlgebraicRep P desc tSrs powers c₁.commF c₁.coeffsF ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₁.commH₁ c₁.coeffsH₁ ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₁.commH₂ c₁.coeffsH₂ ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₂.commZ c₂.coeffsZ ∧
    IsValidKZGAlgebraicRep P desc tSrs powers c₃.commQ c₃.coeffsQ

/-- Public lookup table vector `Fin (spec.d n + 2) → ZMod (P.G₀.order desc)`. -/
@[expose] def plookupTableVec {P : PairingGroupFamily} (spec : PlookupKZGSpec P) (n : ℕ)
    (desc : P.G₀.Desc) : Fin (spec.d n + 2) → ZMod (P.G₀.order desc) :=
  fun k => ((spec.table n desc).getD k.val 0 : ZMod (P.G₀.order desc))

/-- Extract the 10 field evaluations from word-level openings `PlookupOpenWords`. -/
@[expose] def plookupOpenWordsToEvals (q : ℕ) (op : PlookupOpenWords) :
    PlookupEvaluations (ZMod q) :=
  ⟨op.slotF.val, op.slotT.val, op.slotTShift.val, op.slotH₁.val, op.slotH₁Shift.val,
    op.slotH₂.val, op.slotH₂Shift.val, op.slotZ.val, op.slotZShift.val, op.slotQ.val⟩

/-- Word-level Lagrange interpolation coefficients for the public lookup table over the
`(d + 2)`-th roots of unity generated by `spec.ω n desc`. -/
def plookupTableInterpCoeffs (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) : List ℕ :=
  let q := P.G₀.order desc
  let nodes := powVecWord q (spec.d n + 2) (spec.ω n desc)
  (FieldOps.zmodBinOps q).interp nodes (spec.table n desc)

/-- Soundness winning predicate for `plookupKZGAGMSoundGame`: all algebraic representations are
valid, all 10 KZG openings and the Plookup subgroup identity check verify, and the committed
witness polynomial `fPoly` evaluates outside the lookup table at some witness node. -/
@[expose] noncomputable def IsPlookupAGMCheat (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (β γ : ZMod (P.G₀.order desc)) (c₂ : PlookupAlgCommit₂) (v : ZMod (P.G₀.order desc))
    (c₃ : PlookupAlgCommit₃) (ζ : ZMod (P.G₀.order desc)) (op : PlookupOpenWords) : Prop :=
  let q := P.G₀.order desc
  let tSrs := spec.tSrs n
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  let srs := KZGSRS.setup P desc tSrs τ
  let tPoly := plookupInterp d ω (plookupTableVec spec n desc)
  let comms : PlookupCommitments (List Bool) :=
    ⟨c₁.commF, P.G₀.encode desc (kzgCommit srs tPoly), c₁.commH₁, c₁.commH₂, c₂.commZ, c₃.commQ⟩
  let evals := plookupOpenWordsToEvals q op
  let fPoly := Polynomial.ofNatCoeffList q c₁.coeffsF
  IsValidPlookupAlgCommits P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁ c₂ c₃ ∧
    IsValidEncodedPlookupOpenings P desc tSrs τ comms (spec.ω n desc) ζ.val op ∧
    plookupCheckEq d ω β γ v ζ evals ∧
    ∃ i : Fin (d + 1), Polynomial.eval (ω ^ i.val) fPoly ∉ Set.range (plookupTableVec spec n desc)

/-- Soundness game for KZG-compiled Plookup against a four-round algebraic prover. -/
@[expose] noncomputable def plookupKZGAGMSoundGame (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupKZGAlgebraicProver P) (n : ℕ) : Game := do
  let desc ← spec.setup n
  let τ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let pub : PlookupKZGPublicInput P :=
    ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (P.G₁.generator desc),
      P.G₁.encode desc (τ • P.G₁.generator desc), spec.d n, spec.ω n desc, spec.table n desc⟩
  let c₁ ← (prover.commit₁ n pub).eval
  let β ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let γ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let c₂ ← (prover.commit₂ n pub c₁.state β.val γ.val).eval
  let v ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let c₃ ← (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval
  let ζ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let op ← (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval
  pure (@decide (IsPlookupAGMCheat P spec n desc τ c₁ β γ c₂ v c₃ ζ op) (Classical.propDecidable _))

/-- Asymptotic soundness of KZG-compiled Plookup in the algebraic-prover model: every strict-PPT
four-round algebraic prover has negligible cheating probability. -/
@[expose] def PlookupKZGAGMSound (P : PairingGroupFamily) (spec : PlookupKZGSpec P) : Prop :=
  ∀ prover : PlookupKZGAlgebraicProver P, prover.IsPPT →
    Negligible fun n => (plookupKZGAGMSoundGame P spec prover n).succProbability

end GameAndVerifier

section Reduction

/-- Word-level honest KZG opening slot from a candidate SRS-basis coefficient list `coeffs` and
power-table words `powers`. -/
noncomputable def boundedKZGOpenSlot (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (powers : List (List Bool)) (coeffs : List ℕ) (z : ℕ) : PlookupSlotWord :=
  let q := P.G₀.order desc
  let res := polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
  ⟨res.2, P.G₀.evalPowers (P.G₀.elemLenBound desc) desc res.1 powers⟩

/-- Word-level KZG commitment to the interpolated lookup table polynomial over `powers`. -/
noncomputable def plookupTableCommitWord (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (powers : List (List Bool)) : List Bool :=
  P.G₀.evalPowers (P.G₀.elemLenBound desc) desc (plookupTableInterpCoeffs P spec n desc) powers

/-- All ten deterministic honest word-level KZG opening slots constructed from the prover's
coefficient vectors and `coeffsT` at `ζ % q` and `(ω * ζ) % q`. -/
private noncomputable def honestPlookupOpenings (P : PairingGroupFamily) (inp : QSDHInput P)
    (coeffsT : List ℕ) (c₁ : PlookupAlgCommit₁) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) (ω ζ : ℕ) : PlookupOpenWords :=
  let q := P.G₀.order inp.desc
  let z := ζ % q
  let zs := (ω * ζ) % q
  ⟨boundedKZGOpenSlot P inp.desc inp.powers c₁.coeffsF z,
    boundedKZGOpenSlot P inp.desc inp.powers coeffsT z,
    boundedKZGOpenSlot P inp.desc inp.powers coeffsT zs,
    boundedKZGOpenSlot P inp.desc inp.powers c₁.coeffsH₁ z,
    boundedKZGOpenSlot P inp.desc inp.powers c₁.coeffsH₁ zs,
    boundedKZGOpenSlot P inp.desc inp.powers c₁.coeffsH₂ z,
    boundedKZGOpenSlot P inp.desc inp.powers c₁.coeffsH₂ zs,
    boundedKZGOpenSlot P inp.desc inp.powers c₂.coeffsZ z,
    boundedKZGOpenSlot P inp.desc inp.powers c₂.coeffsZ zs,
    boundedKZGOpenSlot P inp.desc inp.powers c₃.coeffsQ z⟩

/-- Assemble a `PlookupTranscriptBreak` candidate pairing the prover's openings `op` with the
deterministic honest openings computed from `c₁`, `c₂`, `c₃`, and `plookupTableInterpCoeffs`. -/
noncomputable def buildAGMTranscriptBreak (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (inp : QSDHInput P) (c₁ : PlookupAlgCommit₁) (c₂ : PlookupAlgCommit₂)
    (c₃ : PlookupAlgCommit₃) (ζ : ℕ) (op : PlookupOpenWords) : PlookupTranscriptBreak :=
  let coeffsT := plookupTableInterpCoeffs P spec n inp.desc
  let commT := plookupTableCommitWord P spec n inp.desc inp.powers
  ⟨⟨c₁.commF, commT, c₁.commH₁, c₁.commH₂, c₂.commZ, c₃.commQ⟩, spec.ω n inp.desc, ζ,
    op, honestPlookupOpenings P inp coeffsT c₁ c₂ c₃ (spec.ω n inp.desc) ζ⟩

/-- Adapter reducing a four-round algebraic Plookup prover to a
`PlookupKZGTranscriptBindAdversary` by sampling challenges via `P.G₀.sampleExp` and pairing the
prover's openings with deterministic honest openings from its algebraic coefficient lists. -/
private noncomputable def plookupAGMToTranscriptBreak (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupKZGAlgebraicProver P) :
    PlookupKZGTranscriptBindAdversary P :=
  fun n inp => do
    let q := P.G₀.order inp.desc
    let pub : PlookupKZGPublicInput P :=
      ⟨inp.desc, inp.powers, P.G₁.encode inp.desc (P.G₁.generator inp.desc), inp.uWord,
        spec.d n, spec.ω n inp.desc, spec.table n inp.desc⟩
    let c₁ ← prover.commit₁ n pub
    let β ← P.G₀.sampleExp n inp.desc
    let γ ← P.G₀.sampleExp n inp.desc
    let c₂ ← prover.commit₂ n pub c₁.state (β % q) (γ % q)
    let v ← P.G₀.sampleExp n inp.desc
    let c₃ ← prover.commit₃ n pub c₂.state (β % q) (γ % q) (v % q)
    let ζ ← P.G₀.sampleExp n inp.desc
    let op ← prover.openProof n pub c₃.state (β % q) (γ % q) (v % q) (ζ % q)
    pure (buildAGMTranscriptBreak P spec n inp c₁ c₂ c₃ (ζ % q) op)

/-- Strict-PPT reduction from an algebraic KZG-Plookup prover to `BonehBoyenSig.QSDHAdversary`,
composed with `plookupTranscriptToQSDH` via `plookupAGMToTranscriptBreak` (sampling the four
verifier challenges via `P.G₀.sampleExp`). -/
noncomputable def plookupAGMToQSDH (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) : QSDHAdversary P :=
  plookupTranscriptToQSDH P (plookupAGMToTranscriptBreak P spec prover)

/-- `plookupTableInterpCoeffs` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_plookupTableInterpCoeffs (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) {γ : Type} {encIn : γ ↪ List Bool}
    {pn : γ → ℕ} {pdesc : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime pn encIn encUnary)
    (hdesc : ComputableInPolyTime pdesc encIn P.G₀.encDesc) :
    ComputableInPolyTime (fun x => plookupTableInterpCoeffs P spec (pn x) (pdesc x))
      encIn (encList encNat) := by
  have hlen : ComputableInPolyTime (fun x => spec.d (pn x) + 2) encIn encUnary :=
    (spec.d_ppt.comp hn).unary_add' (.const 2)
  have hq : ComputableInPolyTime (fun x => P.G₀.order (pdesc x)) encIn encNat :=
    P.G₀.computableInPolyTime_order.comp hdesc
  have hω : ComputableInPolyTime (fun x => spec.ω (pn x) (pdesc x)) encIn encNat :=
    spec.ω_ppt.comp (hn.prod hdesc)
  have htab : ComputableInPolyTime (fun x => spec.table (pn x) (pdesc x)) encIn (encList encNat) :=
    spec.table_ppt.comp (hn.prod hdesc)
  have hnodes := PrimeOrderGroupFamily.computableInPolyTime_powVecWord hq hlen hω
  exact FieldOps.zmodBinOps_isPolyTime.interp hq hnodes htab

/-- `boundedKZGOpenSlot` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_boundedKZGOpenSlot (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {pdesc : γ → P.G₀.Desc} {ppowers : γ → List (List Bool)}
    {pcoeffs : γ → List ℕ} {pz : γ → ℕ}
    (hdesc : ComputableInPolyTime pdesc encIn P.G₀.encDesc)
    (hpows : ComputableInPolyTime ppowers encIn (encList encBits))
    (hcoeffs : ComputableInPolyTime pcoeffs encIn (encList encNat))
    (hz : ComputableInPolyTime pz encIn encNat) :
    ComputableInPolyTime
      (fun x => boundedKZGOpenSlot P (pdesc x) (ppowers x) (pcoeffs x) (pz x))
      encIn encPlookupSlotWord := by
  have hq := P.G₀.computableInPolyTime_order.comp hdesc
  have hdiv : ComputableInPolyTime
      (fun x => polyDivLinear (P.G₀.order (pdesc x))
        (PrimeOrderGroupFamily.negModNat (P.G₀.order (pdesc x)) (pz x)) (pcoeffs x))
      encIn (encProd (encList encNat) encNat) :=
    computableInPolyTime_polyDivLinear hq
      (PrimeOrderGroupFamily.computableInPolyTime_negModNat hq hz) hcoeffs
  have hcap := computableInPolyTime_elemLenBound P.G₀ hdesc
  have heval := P.G₀.computableInPolyTime_evalPowers hcap hdesc hdiv.fst' hpows
  have hmk : ComputableInPolyTime (fun p : ℕ × List Bool => (⟨p.1, p.2⟩ : PlookupSlotWord))
      (encProd encNat encBits) encPlookupSlotWord := by realize_ppt
  exact (hmk.comp (hdiv.snd'.prod heval)).of_enc_eq fun _ => rfl

/-- `plookupTableCommitWord` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_plookupTableCommitWord (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) {γ : Type} {encIn : γ ↪ List Bool}
    {pn : γ → ℕ} {pdesc : γ → P.G₀.Desc} {ppowers : γ → List (List Bool)}
    (hn : ComputableInPolyTime pn encIn encUnary)
    (hdesc : ComputableInPolyTime pdesc encIn P.G₀.encDesc)
    (hpows : ComputableInPolyTime ppowers encIn (encList encBits)) :
    ComputableInPolyTime
      (fun x => plookupTableCommitWord P spec (pn x) (pdesc x) (ppowers x))
      encIn encBits :=
  P.G₀.computableInPolyTime_evalPowers (computableInPolyTime_elemLenBound P.G₀ hdesc) hdesc
    (computableInPolyTime_plookupTableInterpCoeffs P spec hn hdesc) hpows

/-- `buildAGMTranscriptBreak` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_buildAGMTranscriptBreak (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) {γ : Type} {encIn : γ ↪ List Bool}
    {pn : γ → ℕ} {pinp : γ → QSDHInput P} {pc₁ : γ → PlookupAlgCommit₁}
    {pc₂ : γ → PlookupAlgCommit₂} {pc₃ : γ → PlookupAlgCommit₃}
    {pζ : γ → ℕ} {pop : γ → PlookupOpenWords}
    (hn : ComputableInPolyTime pn encIn encUnary)
    (hinp : ComputableInPolyTime pinp encIn (encQSDHInput P))
    (hc₁ : ComputableInPolyTime pc₁ encIn encPlookupAlgCommit₁)
    (hc₂ : ComputableInPolyTime pc₂ encIn encPlookupAlgCommit₂)
    (hc₃ : ComputableInPolyTime pc₃ encIn encPlookupAlgCommit₃)
    (hζ : ComputableInPolyTime pζ encIn encNat)
    (hop : ComputableInPolyTime pop encIn encPlookupOpenWords) :
    ComputableInPolyTime
      (fun x => buildAGMTranscriptBreak P spec (pn x) (pinp x) (pc₁ x) (pc₂ x) (pc₃ x)
        (pζ x) (pop x))
      encIn encPlookupTranscriptBreak := by
  have hdesc := encQSDHInput_desc_polyTime P hinp
  have hpows := encQSDHInput_powers_polyTime P hinp
  have hq := P.G₀.computableInPolyTime_order.comp hdesc
  have hω := spec.ω_ppt.comp (hn.prod hdesc)
  have hinterp := computableInPolyTime_plookupTableInterpCoeffs P spec hn hdesc
  have hcommT := computableInPolyTime_plookupTableCommitWord P spec hn hdesc hpows
  realize_ppt [buildAGMTranscriptBreak, honestPlookupOpenings]

private theorem isPPT_plookupAGMToTranscriptBreak (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupKZGAlgebraicProver P) (hprover : prover.IsPPT) :
    (plookupAGMToTranscriptBreak P spec prover).IsPPT := by
  have hd := spec.d_ppt
  have hω := spec.ω_ppt
  have htab := spec.table_ppt
  have hc₁ := hprover.commit₁_ppt
  have hc₂ := hprover.commit₂_ppt
  have hc₃ := hprover.commit₃_ppt
  have hop := hprover.openProof_ppt
  rw [PlookupKZGTranscriptBindAdversary.IsPPT]
  realize_ppt [plookupAGMToTranscriptBreak]

/-- The reduction `plookupAGMToQSDH` runs in uniform strict PPT whenever the underlying algebraic
prover does. -/
theorem isPPT_plookupAGMToQSDH (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (hprover : prover.IsPPT) :
    (plookupAGMToQSDH P spec prover).IsPPT :=
  isPPT_plookupTranscriptToQSDH P (isPPT_plookupAGMToTranscriptBreak P spec prover hprover)

end Reduction

section SoundnessProof

private theorem natDegree_ofNatCoeffList_le {q : ℕ} {l : List ℕ} {d : ℕ} (hlen : l.length ≤ d + 1) :
    (Polynomial.ofNatCoeffList q l).natDegree ≤ d := by
  refine (Polynomial.natDegree_ofCoeffList_le _).trans ?_
  simp only [List.length_map]
  omega

private theorem powerTable_eq_ofFn (P : PairingGroupFamily) (desc : P.G₀.Desc) (tSrs : ℕ)
    (τ : ZMod (P.G₀.order desc)) :
    P.G₀.powerTable desc tSrs τ =
      List.ofFn fun i : Fin (tSrs + 1) => P.G₀.encode desc (τ ^ i.val • P.G₀.generator desc) := by
  refine List.ext_getElem ?_ ?_
  · simp [P.G₀.length_powerTable]
  · intro i hi1 _
    rw [P.G₀.getElem_powerTable desc tSrs τ (by simpa [P.G₀.length_powerTable] using hi1),
      List.getElem_ofFn]

/-- Multi-scalar multiplication against the `G₀` power table matches `kzgCommit` of
`ofNatCoeffList`. -/
theorem groupMsmWord_powerTable_eq_kzgCommit (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) (coeffs : List ℕ) :
    P.G₀.groupMsmWord desc coeffs (P.G₀.powerTable desc tSrs τ) =
      P.G₀.encode desc
        (kzgCommit (KZGSRS.setup P desc tSrs τ)
          (Polynomial.ofNatCoeffList (P.G₀.order desc) coeffs)) := by
  rw [powerTable_eq_ofFn, P.G₀.groupMsmWord_ofFn_nat]
  congr 1
  simp only [kzgCommit, KZGSRS.setup, Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList,
    ← Nat.cast_zero (R := ZMod (P.G₀.order desc)), List.getD_map]

/-- Length and polynomial-interpolation specification for `plookupTableInterpCoeffs`. -/
theorem plookupTableInterpCoeffs_spec {P : PairingGroupFamily} {spec : PlookupKZGSpec P}
    {n : ℕ} {desc : P.G₀.Desc} (hdesc : desc ∈ (spec.setup n).support) :
    (plookupTableInterpCoeffs P spec n desc).length ≤ spec.tSrs n + 1 ∧
      Polynomial.ofNatCoeffList (P.G₀.order desc) (plookupTableInterpCoeffs P spec n desc) =
        plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
          (plookupTableVec spec n desc) := by
  let q := P.G₀.order desc
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  let ops := FieldOps.zmodBinOps q
  let nodes := powVecWord q (d + 2) (spec.ω n desc)
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  have hω := spec.isPrimitiveRoot_ω n desc hdesc
  have htlen := spec.table_length n desc hdesc
  have hnodes : nodes = List.ofFn fun i : Fin (d + 2) => (ω ^ i.val).val :=
    powVecWord_ofFn (q := q) (d + 2) (spec.ω n desc)
  have hnodesLen : nodes.length = d + 2 := by rw [hnodes, List.length_ofFn]
  have hlen : (plookupTableInterpCoeffs P spec n desc).length = d + 2 := by
    simpa only [plookupTableInterpCoeffs, FieldOps.length_interp] using hnodesLen
  refine ⟨hlen.le.trans (Nat.add_le_add_right (spec.d_le_tSrs n) 1), ?_⟩
  let fInterp := Polynomial.ofNatCoeffList q (plookupTableInterpCoeffs P spec n desc)
  have hlaw : ops.Lawful (Nat.cast : ℕ → ZMod q) q := FieldOps.zmodBinOps_lawful
  have hnodeCast : ∀ i (hi : i < nodes.length),
      ((nodes.getD i ops.zero : ℕ) : ZMod q) = ω ^ i := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    simp only [hnodes, List.getElem_ofFn, ZMod.natCast_zmod_val]
  have hinj : Pairwise fun i j : Fin nodes.length =>
      ((nodes.getD i.val ops.zero : ℕ) : ZMod q) ≠
        ((nodes.getD j.val ops.zero : ℕ) : ZMod q) := fun i j hij heq => hij <| by
    rw [hnodeCast i.val i.isLt, hnodeCast j.val j.isLt] at heq
    exact Fin.ext (hω.pow_inj (hnodesLen ▸ i.isLt) (hnodesLen ▸ j.isLt) heq)
  have hdegF : fInterp.degree < (Finset.univ : Finset (Fin (d + 2))).card := by
    simpa [fInterp, plookupTableInterpCoeffs, Polynomial.ofNatCoeffList, hnodesLen] using
      FieldOps.degree_ofCoeffList_interp_lt ops (Nat.cast : ℕ → ZMod q) nodes (spec.table n desc)
  have hdegT : (plookupInterp d ω (plookupTableVec spec n desc)).degree <
      (Finset.univ : Finset (Fin (d + 2))).card := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (natDegree_plookupInterp_le (d := d) (ω := ω)
      (plookupTableVec spec n desc)).trans_lt (Nat.lt_succ_self _)
  have hvInj : Set.InjOn (PolynomialIOP.subgroupNodes (d + 2) ω)
      (Finset.univ : Finset (Fin (d + 2))) := (PolynomialIOP.subgroupNodes_injective hω).injOn
  change fInterp = plookupInterp d ω (plookupTableVec spec n desc)
  rw [_root_.Lagrange.eq_interpolate hvInj hdegF, _root_.Lagrange.eq_interpolate hvInj hdegT]
  refine congrArg (_root_.Lagrange.interpolate Finset.univ (PolynomialIOP.subgroupNodes (d + 2) ω))
    (funext fun k => ?_)
  have hkn : k.val < nodes.length := hnodesLen.symm ▸ k.isLt
  have hk : k.val < (spec.table n desc).length := htlen.symm ▸ k.isLt
  have he := hlaw.eval_ofCoeffList_interp (y := spec.table n desc) hinj hkn
  rw [hnodeCast k.val hkn] at he
  change fInterp.eval (ω ^ k.val) =
    (plookupInterp d ω (plookupTableVec spec n desc)).eval (ω ^ k.val)
  rw [eval_plookupInterp hω]
  simpa [fInterp, plookupTableInterpCoeffs, Polynomial.ofNatCoeffList, plookupTableVec,
    List.getD_eq_getElem?_getD, hk, ops, nodes, d] using he

private theorem evalPowers_powerTable_eq_kzgCommit (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) (cs : List ℕ) (hlen : cs.length ≤ tSrs + 1) :
    P.G₀.evalPowers (P.G₀.elemLenBound desc) desc cs (P.G₀.powerTable desc tSrs τ) =
      P.G₀.encode desc
        (kzgCommit (KZGSRS.setup P desc tSrs τ)
          (Polynomial.ofNatCoeffList (P.G₀.order desc) cs)) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hpowLen : cs.length ≤ (P.G₀.powerTable desc tSrs τ).length := by
    simpa [P.G₀.length_powerTable] using hlen
  rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound desc) desc
    (P.G₀.length_encode_le_elemLenBound desc) cs (P.G₀.powerTable desc tSrs τ)
    τ (P.G₀.generator desc) hpowLen fun i hi =>
      P.G₀.getElem_powerTable desc tSrs τ (lt_of_lt_of_le hi hpowLen),
    kzgCommit_setup (natDegree_ofNatCoeffList_le hlen)]
  simp only [Polynomial.ofNatCoeffList, Polynomial.eval_ofCoeffList]

private theorem evalPowers_kzgOpenSingle_eq (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) {coeffs : List ℕ} (hlen : coeffs.length ≤ tSrs + 1)
    (z : ℕ) :
    let q := P.G₀.order desc
    let divRes := polyDivLinear q (PrimeOrderGroupFamily.negModNat q z) coeffs
    P.G₀.evalPowers (P.G₀.elemLenBound desc) desc divRes.1 (P.G₀.powerTable desc tSrs τ) =
      P.G₀.encode desc (kzgOpenSingle (KZGSRS.setup P desc tSrs τ)
        (Polynomial.ofNatCoeffList q coeffs) (z : ZMod q)).proof := by
  intro q divRes
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  have hdivLen : divRes.1.length ≤ tSrs + 1 := (polyDivLinear_quot_length_le coeffs).trans hlen
  rw [evalPowers_powerTable_eq_kzgCommit P desc tSrs τ divRes.1 hdivLen,
    (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) z coeffs).1]
  rfl

private noncomputable def pubOfSpec (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) : PlookupKZGPublicInput P :=
  ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (P.G₁.generator desc),
    P.G₁.encode desc (τ • P.G₁.generator desc), spec.d n, spec.ω n desc, spec.table n desc⟩

private noncomputable def inpOfSpec (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) : QSDHInput P :=
  ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩

/-- Validity, evaluation, and canonical remainder bound for `boundedKZGOpenSlot` against a valid
degree-`≤ deg` algebraic representation on `P.G₀.powerTable desc deg τ`. -/
theorem boundedKZGOpenSlot_valid (P : PairingGroupFamily) (desc : P.G₀.Desc) (deg : ℕ)
    (τ : ZMod (P.G₀.order desc)) (comm : List Bool) {coeffs : List ℕ}
    (hrep : IsValidKZGAlgebraicRep P desc deg (P.G₀.powerTable desc deg τ) comm coeffs) (z : ℕ) :
    let q := P.G₀.order desc
    let slot := boundedKZGOpenSlot P desc (P.G₀.powerTable desc deg τ) coeffs z
    IsValidEncodedKZGSlot P desc deg τ comm (z : ZMod q) slot ∧
      (slot.val : ZMod q) = (Polynomial.ofNatCoeffList q coeffs).eval (z : ZMod q) ∧
      slot.val < q := by
  let q := P.G₀.order desc
  have : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  let f := Polynomial.ofNatCoeffList q coeffs
  let srs := KZGSRS.setup P desc deg τ
  have hdiv := PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) z coeffs
  have hdeg : f.natDegree ≤ deg := natDegree_ofNatCoeffList_le hrep.1
  refine ⟨⟨kzgCommit srs f, (kzgOpenSingle srs f (z : ZMod q)).proof,
    hrep.2.trans (groupMsmWord_powerTable_eq_kzgCommit P desc deg τ coeffs), ?_, ?_⟩,
    hdiv.2, polyDivLinear_rem_lt (Fact.out : Nat.Prime q).pos coeffs⟩
  · simpa only [boundedKZGOpenSlot] using evalPowers_kzgOpenSingle_eq P desc deg τ hrep.1 z
  · simp only [boundedKZGOpenSlot]
    rw [hdiv.2]
    exact kzgVerifySingle_openSingle τ hdeg (z : ZMod q)

/-- `plookupTableCommitWord` over `P.G₀.powerTable desc (spec.tSrs n) τ` equals the encoded KZG
commitment to the interpolated lookup table polynomial. -/
theorem plookupTableCommitWord_eq_kzgCommit {P : PairingGroupFamily} {spec : PlookupKZGSpec P}
    {n : ℕ} {desc : P.G₀.Desc} (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc)) :
    let tPoly := plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
      (plookupTableVec spec n desc)
    plookupTableCommitWord P spec n desc (P.G₀.powerTable desc (spec.tSrs n) τ) =
      P.G₀.encode desc (kzgCommit (KZGSRS.setup P desc (spec.tSrs n) τ) tPoly) := by
  intro tPoly
  have htSpec := plookupTableInterpCoeffs_spec hdesc (P := P) (spec := spec) (n := n)
  rw [plookupTableCommitWord,
    evalPowers_powerTable_eq_kzgCommit P desc (spec.tSrs n) τ _ htSpec.1, htSpec.2]

private theorem honestPlookupOpenings_valid_and_evals {P : PairingGroupFamily}
    {spec : PlookupKZGSpec P} {n : ℕ} {desc : P.G₀.Desc}
    (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc))
    {c₁ : PlookupAlgCommit₁} {c₂ : PlookupAlgCommit₂} {c₃ : PlookupAlgCommit₃}
    (hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ) c₁ c₂ c₃)
    (ζ : ZMod (P.G₀.order desc)) (op : PlookupOpenWords) :
    let tb := buildAGMTranscriptBreak P spec n (inpOfSpec P spec n desc τ) c₁ c₂ c₃ ζ.val op
    IsValidEncodedPlookupOpenings P desc (spec.tSrs n) τ tb.comms tb.omega tb.zeta tb.open₂ ∧
      plookupOpenWordsToEvals (P.G₀.order desc) tb.open₂ =
        plookupKZGEvals (spec.ω n desc : ZMod (P.G₀.order desc)) ζ
          (Polynomial.ofNatCoeffList (P.G₀.order desc) c₁.coeffsF)
          (plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
            (plookupTableVec spec n desc))
          (Polynomial.ofNatCoeffList (P.G₀.order desc) c₁.coeffsH₁)
          (Polynomial.ofNatCoeffList (P.G₀.order desc) c₁.coeffsH₂)
          (Polynomial.ofNatCoeffList (P.G₀.order desc) c₂.coeffsZ)
          (Polynomial.ofNatCoeffList (P.G₀.order desc) c₃.coeffsQ) := by
  rcases hrep with ⟨hF, hH₁, hH₂, hZ, hQ⟩
  have htSpec := plookupTableInterpCoeffs_spec hdesc (P := P) (spec := spec) (n := n)
  have hcommT : plookupTableCommitWord P spec n desc (P.G₀.powerTable desc (spec.tSrs n) τ) =
      P.G₀.groupMsmWord desc (plookupTableInterpCoeffs P spec n desc)
        (P.G₀.powerTable desc (spec.tSrs n) τ) := by
    rw [plookupTableCommitWord_eq_kzgCommit hdesc τ, ← htSpec.2,
      groupMsmWord_powerTable_eq_kzgCommit]
  have htRep : IsValidKZGAlgebraicRep P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ)
      (plookupTableCommitWord P spec n desc (P.G₀.powerTable desc (spec.tSrs n) τ))
      (plookupTableInterpCoeffs P spec n desc) := ⟨htSpec.1, hcommT⟩
  let q := P.G₀.order desc
  let sv := boundedKZGOpenSlot_valid P desc (spec.tSrs n) τ
  have sF := sv _ hF (ζ.val % q)
  have sT := sv _ htRep (ζ.val % q)
  have sTS := sv _ htRep ((spec.ω n desc * ζ.val) % q)
  have sH₁ := sv _ hH₁ (ζ.val % q)
  have sH₁S := sv _ hH₁ ((spec.ω n desc * ζ.val) % q)
  have sH₂ := sv _ hH₂ (ζ.val % q)
  have sH₂S := sv _ hH₂ ((spec.ω n desc * ζ.val) % q)
  have sZ := sv _ hZ (ζ.val % q)
  have sZS := sv _ hZ ((spec.ω n desc * ζ.val) % q)
  have sQ := sv _ hQ (ζ.val % q)
  simp only [ZMod.natCast_mod] at sF sT sTS sH₁ sH₁S sH₂ sH₂S sZ sZS sQ
  refine ⟨⟨sF.1, sT.1, sTS.1, sH₁.1, sH₁S.1, sH₂.1, sH₂S.1, sZ.1, sZS.1, sQ.1⟩, ?_⟩
  dsimp only [buildAGMTranscriptBreak, honestPlookupOpenings, plookupOpenWordsToEvals,
    plookupKZGEvals, inpOfSpec]
  rw [sF.2.1, sT.2.1, sTS.2.1, sH₁.2.1, sH₁S.2.1, sH₂.2.1, sH₂S.2.1, sZ.2.1, sZS.2.1, sQ.2.1,
    htSpec.2]
  simp only [ZMod.natCast_zmod_val, Nat.cast_mul]

private theorem exists_mem_support_bind_apply_true_le {α : Type*} (μ : PMF α)
    (k : α → PMF Bool) :
    ∃ a₀ ∈ μ.support, (μ.bind k) true ≤ (k a₀) true := by
  obtain ⟨a₀, ha₀, hle⟩ :=
    Cslib.Probability.PMF.exists_mem_support_le_tsum_mul μ fun a => (k a) false
  rw [← PMF.bind_apply] at hle
  have h1 : (μ.bind k) true + (μ.bind k) false = (k a₀) true + (k a₀) false := by
    rw [add_comm _ ((μ.bind k) false), ← tsum_bool, PMF.tsum_coe,
      add_comm _ ((k a₀) false), ← tsum_bool, PMF.tsum_coe]
  exact ⟨a₀, ha₀, ENNReal.le_of_add_le_add_right (PMF.apply_ne_top (k a₀) false)
    ((add_le_add_right hle _).trans_eq h1)⟩

private noncomputable def isCheatNotBreak (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (β γ : ZMod (P.G₀.order desc)) (c₂ : PlookupAlgCommit₂) (v : ZMod (P.G₀.order desc))
    (c₃ : PlookupAlgCommit₃) (ζ : ZMod (P.G₀.order desc)) (op : PlookupOpenWords) : Bool :=
  @decide (IsPlookupAGMCheat P spec n desc τ c₁ β γ c₂ v c₃ ζ op ∧
    ¬ IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ
      (buildAGMTranscriptBreak P spec n (inpOfSpec P spec n desc τ) c₁ c₂ c₃ ζ.val op))
    (Classical.propDecidable _)

private noncomputable def breakWinLeaf (P : PairingGroupFamily) (spec : PlookupKZGSpec P) (n : ℕ)
    (desc : P.G₀.Desc) (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (_ _ : ZMod (P.G₀.order desc)) (c₂ : PlookupAlgCommit₂) (_ : ZMod (P.G₀.order desc))
    (c₃ : PlookupAlgCommit₃) (ζ : ZMod (P.G₀.order desc)) (op : PlookupOpenWords) : Bool :=
  @decide (IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ
    (buildAGMTranscriptBreak P spec n (inpOfSpec P spec n desc τ) c₁ c₂ c₃ ζ.val op))
    (Classical.propDecidable _)

private noncomputable def tailZeta (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (β γ : ZMod (P.G₀.order desc)) (v : ZMod (P.G₀.order desc))
    (c₃ : PlookupAlgCommit₃)
    (leaf : ZMod (P.G₀.order desc) → PlookupOpenWords → Bool)
    (ζ : ZMod (P.G₀.order desc)) : Game :=
  (prover.openProof n (pubOfSpec P spec n desc τ) c₃.state β.val γ.val v.val ζ.val).eval.bind
    fun op => PMF.pure (leaf ζ op)

private noncomputable def tailV (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (β γ : ZMod (P.G₀.order desc)) (c₂ : PlookupAlgCommit₂)
    (sζ : PMF (ZMod (P.G₀.order desc)))
    (leaf : ZMod (P.G₀.order desc) → PlookupAlgCommit₃ → ZMod (P.G₀.order desc) →
      PlookupOpenWords → Bool)
    (v : ZMod (P.G₀.order desc)) : Game :=
  (prover.commit₃ n (pubOfSpec P spec n desc τ) c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
    sζ.bind (tailZeta P spec prover n desc τ β γ v c₃ (leaf v c₃))

private noncomputable def tailGamma (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁) (β : ZMod (P.G₀.order desc))
    (sv sζ : PMF (ZMod (P.G₀.order desc)))
    (leaf : ZMod (P.G₀.order desc) → PlookupAlgCommit₂ → ZMod (P.G₀.order desc) →
      PlookupAlgCommit₃ → ZMod (P.G₀.order desc) → PlookupOpenWords → Bool)
    (γ : ZMod (P.G₀.order desc)) : Game :=
  (prover.commit₂ n (pubOfSpec P spec n desc τ) c₁.state β.val γ.val).eval.bind fun c₂ =>
    sv.bind (tailV P spec prover n desc τ β γ c₂ sζ (leaf γ c₂))

private noncomputable def tailBeta (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ) (desc : P.G₀.Desc)
    (τ : ZMod (P.G₀.order desc)) (c₁ : PlookupAlgCommit₁)
    (sγ sv sζ : PMF (ZMod (P.G₀.order desc)))
    (leaf : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → PlookupAlgCommit₂ →
      ZMod (P.G₀.order desc) → PlookupAlgCommit₃ → ZMod (P.G₀.order desc) →
      PlookupOpenWords → Bool)
    (β : ZMod (P.G₀.order desc)) : Game :=
  sγ.bind (tailGamma P spec prover n desc τ c₁ β sv sζ (leaf β))

private noncomputable def agmGameWith (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) (n : ℕ)
    (sβ sγ sv sζ : ∀ desc : P.G₀.Desc, PMF (ZMod (P.G₀.order desc)))
    (leaf : ∀ desc : P.G₀.Desc, ZMod (P.G₀.order desc) → PlookupAlgCommit₁ →
      ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc) → PlookupAlgCommit₂ →
      ZMod (P.G₀.order desc) → PlookupAlgCommit₃ → ZMod (P.G₀.order desc) →
      PlookupOpenWords → Bool) : Game := do
  let desc ← spec.setup n
  let τ ← Cslib.Probability.PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let c₁ ← (prover.commit₁ n (pubOfSpec P spec n desc τ)).eval
  (sβ desc).bind (tailBeta P spec prover n desc τ c₁ (sγ desc) (sv desc) (sζ desc) (leaf desc τ c₁))

/-- If valid algebraic commitments and verifying KZG openings pass `plookupCheckEq` without
making `buildAGMTranscriptBreak` a valid transcript break, then the aggregated Plookup polynomial
of the committed representations agrees with `q(ζ) * (ζ ^ (d + 2) - 1)` at `ζ`. -/
theorem plookupAggPoly_eval_eq_of_not_break {P : PairingGroupFamily} {spec : PlookupKZGSpec P}
    {n : ℕ} {desc : P.G₀.Desc} (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc)) {c₁ : PlookupAlgCommit₁} {β γ : ZMod (P.G₀.order desc)}
    {c₂ : PlookupAlgCommit₂} {v : ZMod (P.G₀.order desc)} {c₃ : PlookupAlgCommit₃}
    {ζ : ZMod (P.G₀.order desc)} {op : PlookupOpenWords}
    (hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ) c₁ c₂ c₃)
    (hopen : IsValidEncodedPlookupOpenings P desc (spec.tSrs n) τ
      ⟨c₁.commF, P.G₀.encode desc (kzgCommit (KZGSRS.setup P desc (spec.tSrs n) τ)
          (plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
            (plookupTableVec spec n desc))),
        c₁.commH₁, c₁.commH₂, c₂.commZ, c₃.commQ⟩
      (spec.ω n desc) ζ.val op)
    (hchk : plookupCheckEq (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc)) β γ v ζ
      (plookupOpenWordsToEvals (P.G₀.order desc) op))
    (hnoBrk : ¬ IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ
      (buildAGMTranscriptBreak P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        c₁ c₂ c₃ ζ.val op)) :
    let q := P.G₀.order desc
    let ω : ZMod q := spec.ω n desc
    (plookupAggPoly (spec.d n) ω β γ v
      (Polynomial.ofNatCoeffList q c₁.coeffsF)
      (plookupInterp (spec.d n) ω (plookupTableVec spec n desc))
      (Polynomial.ofNatCoeffList q c₁.coeffsH₁)
      (Polynomial.ofNatCoeffList q c₁.coeffsH₂)
      (Polynomial.ofNatCoeffList q c₂.coeffsZ)).eval ζ =
        (Polynomial.ofNatCoeffList q c₃.coeffsQ).eval ζ * (ζ ^ (spec.d n + 2) - 1) := by
  intro q ω
  obtain ⟨hopen₂, hevals₂⟩ := honestPlookupOpenings_valid_and_evals hdesc τ hrep ζ op
  have hagree : ¬ PlookupOpeningsDisagree q op (honestPlookupOpenings P
      (inpOfSpec P spec n desc τ) (plookupTableInterpCoeffs P spec n desc) c₁ c₂ c₃
      (spec.ω n desc) ζ.val) := fun hdis =>
    hnoBrk ⟨by simpa only [buildAGMTranscriptBreak,
      plookupTableCommitWord_eq_kzgCommit hdesc τ] using hopen, hopen₂, hdis⟩
  simp only [PlookupOpeningsDisagree, not_or, not_ne_iff] at hagree
  rcases hagree with ⟨hF, hT, hTS, hH₁, hH₁S, hH₂, hH₂S, hZ, hZS, hQ⟩
  simp only [buildAGMTranscriptBreak, q, ω, show (inpOfSpec P spec n desc τ).desc = desc from rfl,
    plookupOpenWordsToEvals] at hevals₂ hchk ⊢
  simpa only [hF, hT, hTS, hH₁, hH₁S, hH₂, hH₂S, hZ, hZS, hQ, hevals₂, plookupCheckEq_honest] using
    hchk

private theorem plookupAGM_escape_stage_le (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (prover : PlookupKZGAlgebraicProver P) {n : ℕ} {desc : P.G₀.Desc}
    (hdesc : desc ∈ (spec.setup n).support) (τ : ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let tSrs := spec.tSrs n
    let pub := pubOfSpec P spec n desc τ
    ((prover.commit₁ n pub).eval.bind fun c₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
      (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
      (prover.commit₂ n pub c₁.state β.val γ.val).eval.bind fun c₂ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun v =>
      (prover.commit₃ n pub c₂.state β.val γ.val v.val).eval.bind fun c₃ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun ζ =>
      (prover.openProof n pub c₃.state β.val γ.val v.val ζ.val).eval.bind fun op =>
        PMF.pure (isCheatNotBreak P spec n desc τ c₁ β γ c₂ v c₃ ζ op)) true ≤
      ↑(4 * spec.d n + 3 * tSrs + 8) / (q : ℝ≥0∞) := by
  classical
  intro q tSrs pub
  let d := spec.d n
  let ω : ZMod q := spec.ω n desc
  let tPoly := plookupInterp d ω (plookupTableVec spec n desc)
  let u := PMF.uniformOfFintype (ZMod q)
  let leaf := isCheatNotBreak P spec n desc τ
  let stage₁ c₁ := u.bind (tailBeta P spec prover n desc τ c₁ u u u (leaf c₁))
  obtain ⟨c₁, _, hc₁_le⟩ :=
    exists_mem_support_bind_apply_true_le (prover.commit₁ n pub).eval stage₁
  refine hc₁_le.trans ?_
  by_cases hvalid₁ : IsValidKZGAlgebraicRep P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁.commF
      c₁.coeffsF ∧ IsValidKZGAlgebraicRep P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁.commH₁
      c₁.coeffsH₁ ∧ IsValidKZGAlgebraicRep P desc tSrs (P.G₀.powerTable desc tSrs τ) c₁.commH₂
      c₁.coeffsH₂ ∧ ∃ i : Fin (d + 1), Polynomial.eval (ω ^ i.val)
      (Polynomial.ofNatCoeffList q c₁.coeffsF) ∉ Set.range (plookupTableVec spec n desc)
  · have hc₂ β γ := exists_mem_support_bind_apply_true_le
      (prover.commit₂ n pub c₁.state β.val γ.val).eval
      fun c₂ => u.bind (tailV P spec prover n desc τ β γ c₂ u (leaf c₁ β γ c₂))
    let c₂Star β γ := (hc₂ β γ).choose
    have hc₃ β γ v := exists_mem_support_bind_apply_true_le
      (prover.commit₃ n pub (c₂Star β γ).state β.val γ.val v.val).eval
      fun c₃ => u.bind (tailZeta P spec prover n desc τ β γ v c₃ (leaf c₁ β γ (c₂Star β γ) v c₃))
    let c₃Star β γ v := (hc₃ β γ v).choose
    have hop β γ v ζ := exists_mem_support_bind_apply_true_le
      (prover.openProof n pub (c₃Star β γ v).state β.val γ.val v.val ζ.val).eval
      fun op => PMF.pure (leaf c₁ β γ (c₂Star β γ) v (c₃Star β γ v) ζ op)
    let opStar (ch : PolynomialIOP.GrandProdChallenges (ZMod q)) :=
      (hop ch.β ch.γ ch.α ch.ζ).choose
    let chTail (ch : PolynomialIOP.GrandProdChallenges (ZMod q)) := PMF.pure
      (leaf c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α (c₃Star ch.β ch.γ ch.α) ch.ζ (opStar ch))
    have hchLaw : (u.bind fun β => u.bind fun γ => u.bind fun v => u.bind fun ζ =>
        chTail ⟨β, γ, v, ζ⟩) = (PMF.uniformOfFintype _).bind chTail := by
      dsimp only [u]
      relabel_uniform (⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun c => (c.β, c.γ, c.α, c.ζ),
        fun _ => rfl, fun _ => rfl⟩ :
        (ZMod q × ZMod q × ZMod q × ZMod q) ≃ PolynomialIOP.GrandProdChallenges (ZMod q))
    have hstep2 : stage₁ c₁ true ≤ (PMF.uniformOfFintype _).toOuterMeasure
        {ch | leaf c₁ ch.β ch.γ (c₂Star ch.β ch.γ) ch.α (c₃Star ch.β ch.γ ch.α) ch.ζ
          (opStar ch) = true} := by
      refine (hchLaw ▸ PMF.bind_apply_mono_on_support _ true fun β _ =>
        PMF.bind_apply_mono_on_support _ true fun γ _ =>
        (hc₂ β γ).choose_spec.2.trans (PMF.bind_apply_mono_on_support _ true fun v _ =>
          (hc₃ β γ v).choose_spec.2.trans (PMF.bind_apply_mono_on_support _ true fun ζ _ =>
            (hop β γ v ζ).choose_spec.2))).trans_eq ?_
      rw [show chTail = fun x => PMF.pure (decide
          (leaf c₁ x.β x.γ (c₂Star x.β x.γ) x.α (c₃Star x.β x.γ x.α) x.ζ (opStar x) = true)) from
          funext fun _ => congrArg PMF.pure Bool.decide_eq_true.symm,
        PMF.bind_pure_decide_apply_true]
    let mkPoly cs := if cs.length ≤ tSrs + 1 then Polynomial.ofNatCoeffList q cs else 0
    have hmkDeg cs : (mkPoly cs).natDegree ≤ tSrs := by
      by_cases hcs : cs.length ≤ tSrs + 1 <;> simp [mkPoly, hcs, natDegree_ofNatCoeffList_le]
    have hnotRange : ∃ i : Fin (d + 1), Polynomial.eval (ω ^ i.val)
        (Polynomial.ofNatCoeffList q c₁.coeffsF) ∉ Set.range fun k : Fin (d + 2) =>
          Polynomial.eval (ω ^ k.val) tPoly :=
      let ⟨i, hi⟩ := hvalid₁.2.2.2
      ⟨i, fun ⟨k, hk⟩ => hi ⟨k, by
        simpa [tPoly, d, ω, eval_plookupInterp (spec.isPrimitiveRoot_ω n desc hdesc)] using hk⟩⟩
    have hdt := spec.d_le_tSrs n
    have hiop := plookupIOP_sound_le (spec.isPrimitiveRoot_ω n desc hdesc) hdt
      (natDegree_ofNatCoeffList_le hvalid₁.1.1) ((natDegree_plookupInterp_le _).trans hdt)
      (natDegree_ofNatCoeffList_le hvalid₁.2.1.1) (natDegree_ofNatCoeffList_le hvalid₁.2.2.1.1)
      (fun β γ => mkPoly (c₂Star β γ).coeffsZ) (fun _ _ => hmkDeg _)
      (fun β γ v => mkPoly (c₃Star β γ v).coeffsQ)
      (fun _ _ _ => (Nat.add_le_add_right (hmkDeg _) _).trans (by omega)) hnotRange
    rw [ZMod.card] at hiop
    refine hstep2.trans ((MeasureTheory.measure_mono fun ch hmem => ?_).trans hiop)
    simp only [Set.mem_ofPred_eq, leaf, isCheatNotBreak, decide_eq_true_eq] at hmem
    have heq := plookupAggPoly_eval_eq_of_not_break hdesc τ hmem.1.1 hmem.1.2.1 hmem.1.2.2.1 hmem.2
    rcases hmem.1.1 with ⟨_, _, _, hz, hq⟩
    rw [Set.mem_ofPred_eq]
    simpa [mkPoly, tSrs, hz.1, hq.1, d, tPoly, ω] using heq
  · have hfalse : ∀ β γ c₂ v c₃ ζ op, leaf c₁ β γ c₂ v c₃ ζ op = false := fun _ _ _ _ _ _ _ => by
      simp only [leaf, isCheatNotBreak, decide_eq_false_iff_not]
      exact fun ⟨⟨⟨hf, hh₁, hh₂, _, _⟩, _, _, hi⟩, _⟩ => hvalid₁ ⟨hf, hh₁, hh₂, hi⟩
    simp [stage₁, tailBeta, tailGamma, tailV, tailZeta, hfalse, PMF.bind_apply, PMF.pure_apply]

private theorem breakWinGameWith_eq_transcriptBindGame (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupKZGAlgebraicProver P) (n : ℕ) :
    let s : ∀ desc : P.G₀.Desc, PMF (ZMod (P.G₀.order desc)) := fun desc =>
      (ProbComp.eval (P.G₀.sampleExp n desc)).map Nat.cast
    (agmGameWith P spec prover n s s s s (breakWinLeaf P spec n)).succProbability =
      (plookupKZGTranscriptBindGame P spec.tSrs spec.setup
        (plookupAGMToTranscriptBreak P spec prover) n).succProbability := by
  intro s
  congr 1
  unfold agmGameWith plookupKZGTranscriptBindGame plookupAGMToTranscriptBreak breakWinLeaf
  simp only [tailBeta, tailGamma, tailV, tailZeta, pubOfSpec, inpOfSpec, s, pmf_norm]
  refine congrArg (PMF.bind (spec.setup n)) (funext fun desc =>
    congrArg (PMF.bind _) (funext fun τ => ?_))
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  simp only [ZMod.val_natCast]
  repeat refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [ZMod.val_natCast]
  rfl

/-- Concrete interactive algebraic-prover soundness bound (a step toward #13158) combining the
`(4 * d n + 3 * tSrs n + 8) * E[1 / order desc]` Schwartz–Zippel escape loss (from
`plookupIOP_sound_le`), the `4 / 2 ^ n` challenge-sampling hop from replacing exact uniform field
challenges by `P.G₀.sampleExp`, and the QSDH advantage of `plookupAGMToQSDH` (via
`succProbability_plookupKZGTranscriptBindGame_le_qsdhGame`). -/
theorem succProbability_plookupKZGAGMSoundGame_le (P : PairingGroupFamily)
    (spec : PlookupKZGSpec P) (prover : PlookupKZGAlgebraicProver P) (n : ℕ) :
    (plookupKZGAGMSoundGame P spec prover n).succProbability ≤
      (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
        (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal +
      4 / (2 : ℝ≥0) ^ n +
      (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability := by
  classical
  let u (desc : P.G₀.Desc) := PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  let s (desc : P.G₀.Desc) : PMF (ZMod (P.G₀.order desc)) :=
    (ProbComp.eval (P.G₀.sampleExp n desc)).map Nat.cast
  let gBreakUnif := agmGameWith P spec prover n u u u u (breakWinLeaf P spec n)
  let gEsc :=
    agmGameWith P spec prover n u u u u fun desc τ c₁ => isCheatNotBreak P spec n desc τ c₁
  have hsplit : (plookupKZGAGMSoundGame P spec prover n) true ≤ gEsc true + gBreakUnif true := by
    unfold plookupKZGAGMSoundGame
    dsimp only [gEsc, gBreakUnif, agmGameWith, breakWinLeaf, tailBeta, tailGamma, tailV, tailZeta]
    repeat refine PMF.bind_apply_le_add_on_support _ true fun _ _ => ?_
    simp only [isCheatNotBreak, breakWinLeaf, PMF.pure_apply, eq_comm (a := true),
      decide_eq_true_eq]
    repeat split_ifs <;> simp_all
  have hsumNeTop : (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.tsum_mul_le_of_forall_le (spec.setup n)
      fun desc => ENNReal.inv_le_one.mpr (by exact_mod_cast (P.G₀.prime_order desc).one_lt.le))
  have hterm1NN : gEsc.succProbability ≤
      (4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) *
        (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal := by
    have hescLe : gEsc true ≤
        (((4 * spec.d n + 3 * spec.tSrs n + 8 : ℝ≥0) : ℝ≥0∞)) *
          ∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹ := by
      simp only [gEsc, agmGameWith, pmf_norm]
      rw [PMF.bind_apply]
      refine (PMF.tsum_mul_mono_support (spec.setup n) fun desc hdesc =>
        PMF.bind_apply_le_on_support _ fun τ _ =>
          plookupAGM_escape_stage_le P spec prover hdesc τ).trans_eq ?_
      simp_rw [div_eq_mul_inv, mul_left_comm, ENNReal.tsum_mul_left]
      push_cast
      rfl
    ennreal_to_nnreal [Game.succProbability] using hescLe
  have hsplitNN : (plookupKZGAGMSoundGame P spec prover n).succProbability ≤
      gEsc.succProbability + gBreakUnif.succProbability := by
    ennreal_to_nnreal [Game.succProbability] using hsplit
  let g₁ := agmGameWith P spec prover n s u u u (breakWinLeaf P spec n)
  let g₂ := agmGameWith P spec prover n s s u u (breakWinLeaf P spec n)
  let g₃ := agmGameWith P spec prover n s s s u (breakWinLeaf P spec n)
  let g₄ := agmGameWith P spec prover n s s s s (breakWinLeaf P spec n)
  have hadvTotal : Game.advantage gBreakUnif g₄ ≤ 4 / (2 : ℝ≥0) ^ n := by
    have htr : Game.advantage gBreakUnif g₄ ≤ 1 / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n := by
      game_trans [g₁, g₂, g₃] using [
        by simp only [g₁, gBreakUnif, agmGameWith, s, pmf_norm]
           peel_binds desc τ c₁
           exact P.G₀.advantage_bind_sampleExp_le n desc _,
        by simp only [g₂, g₁, agmGameWith, tailBeta, s, pmf_norm]
           peel_binds desc τ c₁ β
           exact P.G₀.advantage_bind_sampleExp_le n desc _,
        by simp only [g₃, g₂, agmGameWith, tailBeta, tailGamma, s, pmf_norm]
           peel_binds desc τ c₁ β γ c₂
           exact P.G₀.advantage_bind_sampleExp_le n desc _,
        by simp only [g₄, g₃, agmGameWith, tailBeta, tailGamma, tailV, s, pmf_norm]
           peel_binds desc τ c₁ β γ c₂ v c₃
           exact P.G₀.advantage_bind_sampleExp_le n desc _]
    exact htr.trans_eq (by ring)
  have hqsdhLe : g₄.succProbability ≤
      (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability :=
    (breakWinGameWith_eq_transcriptBindGame P spec prover n).trans_le
      (succProbability_plookupKZGTranscriptBindGame_le_qsdhGame P spec.tSrs spec.setup
        (plookupAGMToTranscriptBreak P spec prover) n)
  exact hsplitNN.trans ((add_le_add hterm1NN (((Game.succProbability_le_add_of_advantage_le
    hadvTotal).trans_eq (add_comm _ _)).trans (add_le_add le_rfl hqsdhLe))).trans_eq
      (add_assoc _ _ _).symm)

/-- Original asymptotic interactive algebraic-prover soundness step (tracked in #13158) resting on
the novel `BonehBoyenSig.QSDHHard` assumption: both the `q`-SDH advantage of `plookupAGMToQSDH`
and the `(4 * d + 3 * tSrs + 8) / q` escape loss (bounded via `BonehBoyenSig.qsdhGuessGen` against
`QSDHHard`) are negligible. -/
theorem plookupKZGAGMSound_of_qsdhHard (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (hQSDH : QSDHHard P spec.setup) :
    PlookupKZGAGMSound P spec := by
  intro prover hprover
  have hguess : Negligible fun n =>
      (qsdhGame P spec.tSrs spec.setup (qsdhGuessGen P) n).succProbability :=
    hQSDH spec.tSrs spec.tSrs_poly (qsdhGuessGen P) (isPPT_qsdhGuessGen P)
  have hinv : Negligible fun n =>
      (∑' desc, spec.setup n desc * (P.G₀.order desc : ℝ≥0∞)⁻¹).toNNReal :=
    hguess.congr fun n => by simp [Game.succProbability, qsdhGame_qsdhGuessGen_apply_true]
  have hdPoly : Cslib.PolynomiallyBounded spec.d :=
    spec.tSrs_poly.mono_of_le fun n => Nat.le_trans (Nat.le_succ _) (spec.d_le_tSrs n)
  have htPoly : Cslib.PolynomiallyBounded spec.tSrs := spec.tSrs_poly
  have hqsdh : Negligible fun n =>
      (qsdhGame P spec.tSrs spec.setup (plookupAGMToQSDH P spec prover) n).succProbability :=
    hQSDH spec.tSrs spec.tSrs_poly (plookupAGMToQSDH P spec prover)
      (isPPT_plookupAGMToQSDH P spec prover hprover)
  negligible using fun n => succProbability_plookupKZGAGMSoundGame_le P spec prover n

end SoundnessProof

end Cslib.Crypto.Protocols.Plookup
