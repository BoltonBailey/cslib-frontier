/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ProductRelation
public import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.Privacy
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Two-Party Authenticated Sharing, Authenticated Beaver Triples, and 7-Relation Reduction

This module formalizes two-party pairwise-key authenticated secret sharing over `ZMod q` (for prime
`q`), its bridges to `Cslib.Crypto.Protocols.MPC.SPDZ.AuthShare` and
`Cslib.Crypto.Protocols.VOLE.VOLECorrelation`, single-element opening verification soundness
(`1 / q`), authenticated Beaver online multiplication closure, and the reduction of authenticated
Beaver-triple checking to `m = 7` product relations via
`CslibFrontier.Crypto.Protocols.MPC.ProductRelation` and
`CslibFrontier.Crypto.Protocols.MPC.ProductRelation.Privacy`.

## Protocol model and source correspondence

* **Two-party pairwise-key authenticated sharing** ([BonehShoup2023], §23.2.4.1, printed
  pp. 1011–1012, eqs. `(23.1)`–`(23.2)` on p. 1012; §23.2.4.2, Protocol 23.3, printed p. 1012):
  the two MAC keys `K^(1) = k1₁ + k1₂` and `K^(2) = k2₁ + k2₂` are additively shared between `P₁`
  (holding `(k1₁, k2₁)`) and `P₂` (holding `(k1₂, k2₂)`); the unshared-key case `(α, 0)` and
  `(0, β)` is an immediate specialization. A shared secret `x = x₁ + x₂` is represented by
  per-party shares `s₁, s₂ : PartyAuthShare R` where `P₁` holds `(x₁, t₁, u₁)` and `P₂` holds
  `(x₂, t₂, u₂)` satisfying `t₁ + t₂ = K^(1) * (x₁ + x₂)` and `u₁ + u₂ = K^(2) * (x₁ + x₂)`. Each
  key's tag pair matches a `δ = 0` two-party `SPDZ.AuthShare q 2`
  ([DamgardPastroSmartZakarias2012]) via `PartyAuthShare.valid_iff_spdz` and, once a party holds
  its key `K^(i)`, rearranges into a length-1 `VOLECorrelation` for opening verification.
* **Single-element opening soundness** ([BonehShoup2023], §23.2.4.1, eqs. `(23.1)`–`(23.2)`,
  printed p. 1012): any tampered opening `(claimedVal, claimedMac) ≠ (trueVal, trueMac)` passes
  `verifyOpening` over a uniform verifier key `key : ZMod q` with probability at most `1 / q`
  (`0` for MAC-only tampering `claimedVal = trueVal`, `claimedMac ≠ trueMac`, and at most `1 / q`
  via `VOLE.toOuterMeasure_voleVerifyOpening_le` when `claimedVal ≠ trueVal`).
* **7-relation authenticated Beaver-triple check** ([BonehShoup2023], §23.2.4.8, printed
  pp. 1017–1018, reducing to Protocol 23.5 and Lemma 23.1 of §§23.2.4.5–23.2.4.6, printed
  pp. 1014–1016, and Fact 23.2 of §23.2.4.7, printed pp. 1016–1017): each party packs its own
  additive key shares `(k1, k2)` and authenticated triple share `tr` via the single party-symmetric
  map `toTripleShares k1 k2 tr : Fin 7 → TripleShare R` encoding `a * b = c` on index `0`, the
  three `K^(1)` MAC equations on indices `1, 2, 3`, and the three `K^(2)` MAC equations on indices
  `4, 5, 6`. Because `2 * 7 = 14`, the standing distinct-node bound `2 * m < q` becomes
  `hq : 14 < q`, yielding corrupt-dealer soundness `14 / (q - 8)`.
* **Authenticated online multiplication closure** ([BonehShoup2023], §23.2.4.1, printed p. 1012):
  combining a valid authenticated triple with public masked openings `(d, e)` via party-indexed
  `PartyAuthShare.mulOnline` yields a valid authenticated product share agreeing coordinatewise
  with `Beaver.beaverMulShare` and `SPDZ.AuthShare.mulOnline`.

Scope note: this module is an intermediate building block toward Theorem 23.9 of [BonehShoup2023].
Protocol 23.3 full dealer sampling, Protocol 23.4 reliable key opening, interactive authenticated
openings of `d` and `e` inside multiplication gates, batching across an entire circuit,
polynomial-time certificates for interpolation and simulation, and UC / `F_sfe` security
(Theorem 23.9) remain open under
[#5829](https://github.com/cslib-community/cslib-frontier/issues/5829).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.Valid`: two-party pairwise-key
  authenticated secret sharing and MAC invariant.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.toSPDZ₁`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.toSPDZ₂`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.toVOLEForP1`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.toVOLEForP2`: explicit bridges to
  `SPDZ.AuthShare` and `VOLE.VOLECorrelation`.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.verifyOpening`: single-element share opening check.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.addConst`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.mulOnline`: party-indexed local
  constant addition and authenticated Beaver online multiplication using additive key shares.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthTriple.Valid`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.toTripleShares`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.extractTriple`: authenticated triple shares and
  party-symmetric `m = 7` product-relation packing.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.honestAuthPartiesRun`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.checkAuthTriple`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.AuthTripleInstance`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.AuthCorruptP1Adversary`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.AuthCorruptP2Adversary`: authenticated triple
  checking protocol and corrupt-party privacy experiments.

## Main results

* `Cslib.Crypto.Protocols.MPC.ProductRelation.toOuterMeasure_verifyOpening_le`: `1 / q`
  single-share MAC forgery bound over uniform `key : ZMod q` for any
  `(claimedVal, claimedMac) ≠ (trueVal, trueMac)`, proved via
  `VOLE.toOuterMeasure_voleVerifyOpening_le`.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.Valid.mulOnline`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthTriple.Valid.mulOnline`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.val_mulOnline_eq_beaverMulShare`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.PartyAuthShare.val_add_mulOnline_eq_mul`: MAC
  preservation, agreement with `Beaver.beaverMulShare`, and product correctness of authenticated
  online Beaver multiplication.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.productRelations_toTripleShares_iff`: exact `iff`
  between `ProductRelations (toTripleShares k1₁ k2₁ tr₁) (toTripleShares k1₂ k2₂ tr₂)` and
  `PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) tr₁ tr₂`.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.eval_checkAuthTriple_eq_pure`: completeness `= 1`.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.eval_honestAuthPartiesRun_accept_le`: corrupt-dealer
  soundness bound `14 / (q - 8)` for prime `q > 14`.
* `Cslib.Crypto.Protocols.MPC.ProductRelation.eval_authExperiment0P1_eq_experiment1P1`,
  `Cslib.Crypto.Protocols.MPC.ProductRelation.eval_authExperiment0P2_eq_experiment1P2`: exact
  corrupt-party simulation privacy from `ProductRelation.Privacy`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 23.2.4.1–23.2.4.2 (Protocol 23.3, eqs. `(23.1)`–`(23.2)`,
  printed pp. 1011–1012), 23.2.4.5–23.2.4.7 (Protocol 23.5, Lemma 23.1, Fact 23.2, printed
  pp. 1014–1017), and 23.2.4.8 (printed pp. 1017–1018).
* [I. Damgård, V. Pastro, N. P. Smart, S. Zakarias, *Multiparty Computation from Somewhat
  Homomorphic Encryption*][DamgardPastroSmartZakarias2012].
* [D. Beaver, *Efficient Multiparty Protocols Using Circuit Randomization*][Beaver1991].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ProductRelation

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Crypto.Protocols.VOLE
open scoped ENNReal

/-! ### Two-party pairwise-key authenticated secret sharing and bridges -/

/-- One party's additive share of a two-party pairwise-key authenticated value `x = x₁ + x₂`
over `R` ([BonehShoup2023], §23.2.4.1, printed pp. 1011–1012): holds additive share `val` of `x`,
additive share `mac1` of `P₁`'s MAC `K^(1) * x`, and additive share `mac2` of `P₂`'s MAC
`K^(2) * x`. -/
@[ext] structure PartyAuthShare (R : Type) where
  /-- Party's additive share `x_i` of `x = x₁ + x₂`. -/
  val : R
  /-- Party's additive share `t_i` of `P₁`'s MAC `K^(1) * x = t₁ + t₂`. -/
  mac1 : R
  /-- Party's additive share `u_i` of `P₂`'s MAC `K^(2) * x = u₁ + u₂`. -/
  mac2 : R
  deriving DecidableEq, Fintype, Inhabited, Repr

namespace PartyAuthShare

/-- Pairwise-key MAC invariant for two-party authenticated shares `(s₁, s₂)` under MAC keys
`(α, β)` (representing `K^(1)` and `K^(2)`): `s₁.mac1 + s₂.mac1 = α * (s₁.val + s₂.val)` and
`s₁.mac2 + s₂.mac2 = β * (s₁.val + s₂.val)`. -/
@[expose] def Valid {R : Type} [Mul R] [Add R] (α β : R) (s₁ s₂ : PartyAuthShare R) : Prop :=
  s₁.mac1 + s₂.mac1 = α * (s₁.val + s₂.val) ∧ s₁.mac2 + s₂.mac2 = β * (s₁.val + s₂.val)

instance {R : Type} [Mul R] [Add R] [DecidableEq R] (α β : R) (s₁ s₂ : PartyAuthShare R) :
    Decidable (Valid α β s₁ s₂) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- View `(s₁, s₂)` under `P₁`'s MAC key `α` as a 2-party `SPDZ.AuthShare q 2` with `delta = 0`. -/
@[expose] def toSPDZ₁ {q : ℕ} (s₁ s₂ : PartyAuthShare (ZMod q)) : SPDZ.AuthShare q 2 where
  delta := 0
  valShares := ![s₁.val, s₂.val]
  macShares := ![s₁.mac1, s₂.mac1]

/-- View `(s₁, s₂)` under `P₂`'s MAC key `β` as a 2-party `SPDZ.AuthShare q 2` with `delta = 0`. -/
@[expose] def toSPDZ₂ {q : ℕ} (s₁ s₂ : PartyAuthShare (ZMod q)) : SPDZ.AuthShare q 2 where
  delta := 0
  valShares := ![s₁.val, s₂.val]
  macShares := ![s₁.mac2, s₂.mac2]

/-- Bridge theorem: two-party pairwise-key validity under `(α, β)` holds if and only if both
projected `SPDZ.AuthShare` views satisfy `SPDZ.AuthShare.Valid`. -/
theorem valid_iff_spdz {q : ℕ} (α β : ZMod q) (s₁ s₂ : PartyAuthShare (ZMod q)) :
    Valid α β s₁ s₂ ↔ (toSPDZ₁ s₁ s₂).Valid α ∧ (toSPDZ₂ s₁ s₂).Valid β := by
  simp only [Valid, SPDZ.AuthShare.Valid, SPDZ.AuthShare.macSum, SPDZ.AuthShare.secret,
    toSPDZ₁, toSPDZ₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]

/-- View `(s₁, s₂)` with `P₂` as the IT-MAC prover and `P₁` (holding `α`) as the verifier as a
length-1 `VOLECorrelation` with receiver key `-α`. -/
@[expose] def toVOLEForP1 {R : Type} [CommRing R] (α : R) (s₁ s₂ : PartyAuthShare R) :
    VOLECorrelation R 1 where
  u := fun _ => s₂.val
  v := fun _ => s₂.mac1
  delta := -α
  w := fun _ => α * s₁.val - s₁.mac1

/-- View `(s₁, s₂)` with `P₁` as the IT-MAC prover and `P₂` (holding `β`) as the verifier as a
length-1 `VOLECorrelation` with receiver key `-β`. -/
@[expose] def toVOLEForP2 {R : Type} [CommRing R] (β : R) (s₁ s₂ : PartyAuthShare R) :
    VOLECorrelation R 1 where
  u := fun _ => s₁.val
  v := fun _ => s₁.mac2
  delta := -β
  w := fun _ => β * s₂.val - s₂.mac2

/-- Bridge theorem: `toVOLEForP1 α s₁ s₂` is valid iff `P₁`'s MAC equation
`s₁.mac1 + s₂.mac1 = α * (s₁.val + s₂.val)` holds. -/
theorem voleValid_toVOLEForP1_iff {R : Type} [CommRing R] (α : R) (s₁ s₂ : PartyAuthShare R) :
    (toVOLEForP1 α s₁ s₂).Valid ↔ s₁.mac1 + s₂.mac1 = α * (s₁.val + s₂.val) := by
  simp only [VOLECorrelation.Valid, toVOLEForP1]
  constructor
  · intro h
    have h0 := h 0
    linear_combination -h0
  · intro h _
    linear_combination -h

/-- Bridge theorem: `toVOLEForP2 β s₁ s₂` is valid iff `P₂`'s MAC equation
`s₁.mac2 + s₂.mac2 = β * (s₁.val + s₂.val)` holds. -/
theorem voleValid_toVOLEForP2_iff {R : Type} [CommRing R] (β : R) (s₁ s₂ : PartyAuthShare R) :
    (toVOLEForP2 β s₁ s₂).Valid ↔ s₁.mac2 + s₂.mac2 = β * (s₁.val + s₂.val) := by
  simp only [VOLECorrelation.Valid, toVOLEForP2]
  constructor
  · intro h
    have h0 := h 0
    linear_combination -h0
  · intro h _
    linear_combination -h

/-- Coordinatewise addition of `PartyAuthShare` values. -/
@[expose] def add {R : Type} [Add R] (s₁ s₂ : PartyAuthShare R) : PartyAuthShare R where
  val := s₁.val + s₂.val
  mac1 := s₁.mac1 + s₂.mac1
  mac2 := s₁.mac2 + s₂.mac2

instance {R : Type} [Add R] : Add (PartyAuthShare R) := ⟨add⟩

/-- Coordinatewise negation of a `PartyAuthShare`. -/
@[expose] def neg {R : Type} [Neg R] (s : PartyAuthShare R) : PartyAuthShare R where
  val := -s.val
  mac1 := -s.mac1
  mac2 := -s.mac2

instance {R : Type} [Neg R] : Neg (PartyAuthShare R) := ⟨neg⟩

/-- Coordinatewise subtraction of `PartyAuthShare` values. -/
@[expose] def sub {R : Type} [Sub R] (s₁ s₂ : PartyAuthShare R) : PartyAuthShare R where
  val := s₁.val - s₂.val
  mac1 := s₁.mac1 - s₂.mac1
  mac2 := s₁.mac2 - s₂.mac2

instance {R : Type} [Sub R] : Sub (PartyAuthShare R) := ⟨sub⟩

/-- Public scalar multiplication of a `PartyAuthShare` by `c : R`. -/
@[expose] def smul {R : Type} [Mul R] (c : R) (s : PartyAuthShare R) : PartyAuthShare R where
  val := c * s.val
  mac1 := c * s.mac1
  mac2 := c * s.mac2

instance {R : Type} [Mul R] : SMul R (PartyAuthShare R) := ⟨smul⟩

/-- Local update of party `i`'s share when adding a public constant `c : R`, using party `i`'s
additive MAC key shares `(k1, k2)` ([BonehShoup2023], §23.2.4.1, printed p. 1012): party `0` adds
`c` to `val`, and each party shifts `mac1` by `c * k1` and `mac2` by `c * k2`. -/
@[expose] def addConst {R : Type} [Add R] [Mul R]
    (i : Fin 2) (c k1 k2 : R) (s : PartyAuthShare R) : PartyAuthShare R where
  val := if i.val = 0 then s.val + c else s.val
  mac1 := s.mac1 + c * k1
  mac2 := s.mac2 + c * k2

/-- Local online Beaver multiplication step for party `i : Fin 2` given party `i`'s additive MAC
key shares `(k1, k2)`, public masked openings `d, e`, and party `i`'s authenticated triple shares
`(a, b, c)`: computes `addConst i (d * e) k1 k2 ((e • a + d • b) + c)`. -/
@[expose] def mulOnline {R : Type} [Add R] [Mul R]
    (i : Fin 2) (k1 k2 d e : R) (a b c : PartyAuthShare R) : PartyAuthShare R :=
  addConst i (d * e) k1 k2 ((e • a + d • b) + c)

/-- `Valid α β` is preserved under share addition. -/
theorem Valid.add {R : Type} [CommRing R] {α β : R} {s₁ s₁' s₂ s₂' : PartyAuthShare R}
    (h : Valid α β s₁ s₂) (h' : Valid α β s₁' s₂') :
    Valid α β (s₁ + s₁') (s₂ + s₂') := by
  refine ⟨?_, ?_⟩
  · change (s₁.mac1 + s₁'.mac1) + (s₂.mac1 + s₂'.mac1) =
      α * ((s₁.val + s₁'.val) + (s₂.val + s₂'.val))
    linear_combination h.left + h'.left
  · change (s₁.mac2 + s₁'.mac2) + (s₂.mac2 + s₂'.mac2) =
      β * ((s₁.val + s₁'.val) + (s₂.val + s₂'.val))
    linear_combination h.right + h'.right

/-- `Valid α β` is preserved under share negation. -/
theorem Valid.neg {R : Type} [CommRing R] {α β : R} {s₁ s₂ : PartyAuthShare R}
    (h : Valid α β s₁ s₂) :
    Valid α β (-s₁) (-s₂) := by
  refine ⟨?_, ?_⟩
  · change (-s₁.mac1) + (-s₂.mac1) = α * ((-s₁.val) + (-s₂.val))
    linear_combination -h.left
  · change (-s₁.mac2) + (-s₂.mac2) = β * ((-s₁.val) + (-s₂.val))
    linear_combination -h.right

/-- `Valid α β` is preserved under share subtraction. -/
theorem Valid.sub {R : Type} [CommRing R] {α β : R} {s₁ s₁' s₂ s₂' : PartyAuthShare R}
    (h : Valid α β s₁ s₂) (h' : Valid α β s₁' s₂') :
    Valid α β (s₁ - s₁') (s₂ - s₂') := by
  refine ⟨?_, ?_⟩
  · change (s₁.mac1 - s₁'.mac1) + (s₂.mac1 - s₂'.mac1) =
      α * ((s₁.val - s₁'.val) + (s₂.val - s₂'.val))
    linear_combination h.left - h'.left
  · change (s₁.mac2 - s₁'.mac2) + (s₂.mac2 - s₂'.mac2) =
      β * ((s₁.val - s₁'.val) + (s₂.val - s₂'.val))
    linear_combination h.right - h'.right

/-- `Valid α β` is preserved under public scalar multiplication. -/
theorem Valid.smul {R : Type} [CommRing R] {α β : R} (c : R) {s₁ s₂ : PartyAuthShare R}
    (h : Valid α β s₁ s₂) :
    Valid α β (c • s₁) (c • s₂) := by
  refine ⟨?_, ?_⟩
  · change c * s₁.mac1 + c * s₂.mac1 = α * (c * s₁.val + c * s₂.val)
    linear_combination c * h.left
  · change c * s₁.mac2 + c * s₂.mac2 = β * (c * s₁.val + c * s₂.val)
    linear_combination c * h.right

/-- `Valid (k1₁ + k1₂) (k2₁ + k2₂)` is preserved under local public constant addition
`(addConst 0 c k1₁ k2₁, addConst 1 c k1₂ k2₂)` ([BonehShoup2023], §23.2.4.1, printed p. 1012). -/
theorem Valid.addConst {R : Type} [CommRing R] {k1₁ k2₁ k1₂ k2₂ : R} (c : R)
    {s₁ s₂ : PartyAuthShare R} (h : Valid (k1₁ + k1₂) (k2₁ + k2₂) s₁ s₂) :
    Valid (k1₁ + k1₂) (k2₁ + k2₂) (addConst 0 c k1₁ k2₁ s₁) (addConst 1 c k1₂ k2₂ s₂) := by
  refine ⟨?_, ?_⟩
  · change (s₁.mac1 + c * k1₁) + (s₂.mac1 + c * k1₂) = (k1₁ + k1₂) * ((s₁.val + c) + s₂.val)
    linear_combination h.left
  · change (s₁.mac2 + c * k2₁) + (s₂.mac2 + c * k2₂) = (k2₁ + k2₂) * ((s₁.val + c) + s₂.val)
    linear_combination h.right

/-- `Valid (k1₁ + k1₂) (k2₁ + k2₂)` is preserved by authenticated online Beaver multiplication
`(mulOnline 0 k1₁ k2₁ d e, mulOnline 1 k1₂ k2₂ d e)` for arbitrary candidate public openings
`d, e`. -/
theorem Valid.mulOnline {R : Type} [CommRing R] {k1₁ k2₁ k1₂ k2₂ : R}
    {a₁ a₂ b₁ b₂ c₁ c₂ : PartyAuthShare R} (d e : R)
    (ha : Valid (k1₁ + k1₂) (k2₁ + k2₂) a₁ a₂)
    (hb : Valid (k1₁ + k1₂) (k2₁ + k2₂) b₁ b₂)
    (hc : Valid (k1₁ + k1₂) (k2₁ + k2₂) c₁ c₂) :
    Valid (k1₁ + k1₂) (k2₁ + k2₂)
      (mulOnline 0 k1₁ k2₁ d e a₁ b₁ c₁) (mulOnline 1 k1₂ k2₂ d e a₂ b₂ c₂) :=
  Valid.addConst (d * e) (((Valid.smul e ha).add (Valid.smul d hb)).add hc)

/-- Party `i`'s value share from `mulOnline i` agrees with `Beaver.beaverMulShare i`. -/
theorem val_mulOnline_eq_beaverMulShare {R : Type} [CommRing R]
    (i : Fin 2) (k1 k2 d e : R) (a b c : PartyAuthShare R) :
    (mulOnline i k1 k2 d e a b c).val =
      beaverMulShare (m := 2) i (d, e) ⟨a.val, b.val, c.val⟩ := by
  change (if i.val = 0 then ((e * a.val + d * b.val) + c.val) + d * e
      else (e * a.val + d * b.val) + c.val) =
    (if i.val = 0 then d * e else 0) + d * b.val + e * a.val + c.val
  split_ifs <;> ring

/-- Reconstructed product of `mulOnline 0` and `mulOnline 1` equals `x * y` when
`d = x - (a₁.val + a₂.val)`, `e = y - (b₁.val + b₂.val)`, and
`c₁.val + c₂.val = (a₁.val + a₂.val) * (b₁.val + b₂.val)`. -/
theorem val_add_mulOnline_eq_mul {R : Type} [CommRing R]
    {k1₁ k2₁ k1₂ k2₂ d e : R} (x y : R) (a₁ a₂ b₁ b₂ c₁ c₂ : PartyAuthShare R)
    (hd : d = x - (a₁.val + a₂.val))
    (he : e = y - (b₁.val + b₂.val))
    (hc : c₁.val + c₂.val = (a₁.val + a₂.val) * (b₁.val + b₂.val)) :
    (mulOnline 0 k1₁ k2₁ d e a₁ b₁ c₁).val + (mulOnline 1 k1₂ k2₂ d e a₂ b₂ c₂).val = x * y := by
  rw [val_mulOnline_eq_beaverMulShare, val_mulOnline_eq_beaverMulShare]
  have hsum := sum_beaverMulShare (m := 2) (d, e)
    ![⟨a₁.val, b₁.val, c₁.val⟩, ⟨a₂.val, b₂.val, c₂.val⟩]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  rw [hsum, hd, he, hc]
  ring

end PartyAuthShare

/-! ### Single-element opening verification and `1 / q` MAC forgery bound -/

/-- Verification check for opening a two-party authenticated share: given verifier's MAC key `key`,
verifier's share `(honestVal, honestMac)`, and prover's claimed opening `(claimedVal, claimedMac)`,
accepts iff `claimedMac + honestMac = key * (claimedVal + honestVal)`
([BonehShoup2023], §23.2.4.1, printed pp. 1011–1012). -/
@[expose] def verifyOpening {R : Type} [Mul R] [Add R]
    (key honestVal honestMac claimedVal claimedMac : R) : Prop :=
  claimedMac + honestMac = key * (claimedVal + honestVal)

instance {R : Type} [Mul R] [Add R] [DecidableEq R]
    (key honestVal honestMac claimedVal claimedMac : R) :
    Decidable (verifyOpening key honestVal honestMac claimedVal claimedMac) :=
  inferInstanceAs (Decidable (_ = _))

/-- Bridge theorem: `verifyOpening` is equivalent to `VOLE.voleVerifyOpening` at receiver key
`-key` and adjusted verifier tag `key * honestVal - honestMac`. -/
theorem verifyOpening_iff_voleVerifyOpening {R : Type} [CommRing R]
    (key honestVal honestMac claimedVal claimedMac : R) :
    verifyOpening key honestVal honestMac claimedVal claimedMac ↔
      voleVerifyOpening (fun _ : Fin 1 => key * honestVal - honestMac) (-key)
        (fun _ => claimedVal) (fun _ => claimedMac) := by
  simp only [verifyOpening, voleVerifyOpening, Fin.forall_fin_one]
  constructor <;> intro h <;> linear_combination -h

/-- **Single-element MAC forgery bound (`1 / q`)** ([BonehShoup2023], §23.2.4.1,
eqs. `(23.1)`–`(23.2)`, printed p. 1012): fixing the true share `(trueVal, trueMac)`, the verifier's
value share `honestVal`, and any tampered opening `(claimedVal, claimedMac) ≠ (trueVal, trueMac)`
(covering both value tampering `claimedVal ≠ trueVal` and MAC-only tampering `claimedVal = trueVal`
with `claimedMac ≠ trueMac`), over a uniformly random verifier key `key : ZMod q` (for prime `q`)
with consistent verifier tag `honestMac = key * (trueVal + honestVal) - trueMac`, `verifyOpening`
accepts with probability at most `1 / q` (exactly `0` when `claimedVal = trueVal` and
`claimedMac ≠ trueMac`, and at most `1 / q` via `VOLE.toOuterMeasure_voleVerifyOpening_le` when
`claimedVal ≠ trueVal`). -/
theorem toOuterMeasure_verifyOpening_le {q : ℕ} [Fact (Nat.Prime q)]
    {trueVal trueMac honestVal claimedVal claimedMac : ZMod q}
    (hne : (claimedVal, claimedMac) ≠ (trueVal, trueMac)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
      { key : ZMod q |
        verifyOpening key honestVal (key * (trueVal + honestVal) - trueMac)
          claimedVal claimedMac } ≤
      (q : ℝ≥0∞)⁻¹ := by
  have hset :
      { key : ZMod q |
        verifyOpening key honestVal (key * (trueVal + honestVal) - trueMac)
          claimedVal claimedMac } =
      (Equiv.neg (ZMod q)) ⁻¹'
        { d : ZMod q | ∀ _ : Fin 1, trueVal * d + trueMac = claimedVal * d + claimedMac } := by
    ext key
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Equiv.neg_apply,
      verifyOpening_iff_voleVerifyOpening, voleVerifyOpening]
    have htag : key * honestVal - (key * (trueVal + honestVal) - trueMac) =
        trueVal * (-key) + trueMac := by ring
    simp only [htag]
  rw [hset, ← PMF.toOuterMeasure_map_apply,
    PMF.uniformOfFintype_map_equiv (Equiv.neg (ZMod q))]
  rcases eq_or_ne claimedVal trueVal with rfl | hval
  · have hmac : trueMac ≠ claimedMac := fun h => hne (Prod.ext rfl h.symm)
    have hempty :
        { d : ZMod q | ∀ _ : Fin 1, claimedVal * d + trueMac = claimedVal * d + claimedMac } =
          ∅ := by
      ext d
      simp [hmac]
    rw [hempty]
    simp
  · have hneFun : (fun _ : Fin 1 => claimedVal) ≠ (fun _ : Fin 1 => trueVal) :=
      fun h => hval (congrFun h 0)
    simpa [ZMod.card] using
      (toOuterMeasure_voleVerifyOpening_le (F := ZMod q)
        (x := fun _ : Fin 1 => trueVal) (v := fun _ : Fin 1 => trueMac)
        (x' := fun _ : Fin 1 => claimedVal) (v' := fun _ : Fin 1 => claimedMac) hneFun)

/-! ### Authenticated Beaver triples and 7-relation reduction (`m = 7`) -/

/-- One party's shares `(a, b, c)` of a two-party authenticated Beaver triple over `R`. -/
@[ext] structure PartyAuthTriple (R : Type) where
  /-- Authenticated share of `a`. -/
  a : PartyAuthShare R
  /-- Authenticated share of `b`. -/
  b : PartyAuthShare R
  /-- Authenticated share of `c` (intended to satisfy `a * b = c`). -/
  c : PartyAuthShare R
  deriving DecidableEq, Fintype, Inhabited, Repr

namespace PartyAuthTriple

/-- Validity of a two-party authenticated Beaver triple `(tr₁, tr₂)` under MAC keys `(α, β)`
(representing `K^(1)` and `K^(2)`): `(a₁ + a₂) * (b₁ + b₂) = c₁ + c₂` and all three shares
`a, b, c` satisfy `PartyAuthShare.Valid α β`. -/
@[expose] def Valid {R : Type} [CommRing R] (α β : R) (tr₁ tr₂ : PartyAuthTriple R) : Prop :=
  (tr₁.a.val + tr₂.a.val) * (tr₁.b.val + tr₂.b.val) = tr₁.c.val + tr₂.c.val ∧
    PartyAuthShare.Valid α β tr₁.a tr₂.a ∧
    PartyAuthShare.Valid α β tr₁.b tr₂.b ∧
    PartyAuthShare.Valid α β tr₁.c tr₂.c

instance {R : Type} [CommRing R] [DecidableEq R] (α β : R) (tr₁ tr₂ : PartyAuthTriple R) :
    Decidable (Valid α β tr₁ tr₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Authenticated Beaver online multiplication preserves `PartyAuthShare.Valid` when applied to a
valid `PartyAuthTriple` under additive key shares `(k1₁, k2₁)` and `(k1₂, k2₂)` for arbitrary
candidate public openings `d, e`. -/
theorem Valid.mulOnline {R : Type} [CommRing R] {k1₁ k2₁ k1₂ k2₂ : R}
    {tr₁ tr₂ : PartyAuthTriple R} (htr : Valid (k1₁ + k1₂) (k2₁ + k2₂) tr₁ tr₂) (d e : R) :
    PartyAuthShare.Valid (k1₁ + k1₂) (k2₁ + k2₂)
      (PartyAuthShare.mulOnline 0 k1₁ k2₁ d e tr₁.a tr₁.b tr₁.c)
      (PartyAuthShare.mulOnline 1 k1₂ k2₂ d e tr₂.a tr₂.b tr₂.c) := by
  rcases htr with ⟨_, ha, hb, hc⟩
  exact PartyAuthShare.Valid.mulOnline d e ha hb hc

end PartyAuthTriple

/-- Pack a party's additive MAC key shares `(k1, k2)` (for `K^(1) = k1₁ + k1₂` and
`K^(2) = k2₁ + k2₂`) and authenticated triple share `tr` into `Fin 7 → TripleShare R`
([BonehShoup2023], §23.2.4.8, printed pp. 1017–1018):
* index `0`: `(a_i, b_i, c_i)` for `a * b = c`
* indices `1, 2, 3`: `(k1, a_i, t_{ai})`, `(k1, b_i, t_{bi})`, `(k1, c_i, t_{ci})`
* indices `4, 5, 6`: `(k2, a_i, u_{ai})`, `(k2, b_i, u_{bi})`, `(k2, c_i, u_{ci})` -/
@[expose] def toTripleShares {R : Type} (k1 k2 : R) (tr : PartyAuthTriple R) :
    Fin 7 → TripleShare R
  | ⟨0, _⟩ => ⟨tr.a.val, tr.b.val, tr.c.val⟩
  | ⟨1, _⟩ => ⟨k1, tr.a.val, tr.a.mac1⟩
  | ⟨2, _⟩ => ⟨k1, tr.b.val, tr.b.mac1⟩
  | ⟨3, _⟩ => ⟨k1, tr.c.val, tr.c.mac1⟩
  | ⟨4, _⟩ => ⟨k2, tr.a.val, tr.a.mac2⟩
  | ⟨5, _⟩ => ⟨k2, tr.b.val, tr.b.mac2⟩
  | ⟨6, _⟩ => ⟨k2, tr.c.val, tr.c.mac2⟩

/-- Extract a party's `PartyAuthTriple` from a `Fin 7 → TripleShare R` tuple by reading `(a, b, c)`
from index `0`, `mac1` tags from `(1..3).c`, and `mac2` tags from `(4..6).c`. -/
@[expose] def extractTriple {R : Type} (t : Fin 7 → TripleShare R) : PartyAuthTriple R where
  a := ⟨(t 0).a, (t 1).c, (t 4).c⟩
  b := ⟨(t 0).b, (t 2).c, (t 5).c⟩
  c := ⟨(t 0).c, (t 3).c, (t 6).c⟩

@[simp] theorem extractTriple_toTripleShares {R : Type}
    (k1 k2 : R) (tr : PartyAuthTriple R) :
    extractTriple (toTripleShares k1 k2 tr) = tr := by
  ext <;> rfl

/-- **Exact 7-relation reduction equivalence** ([BonehShoup2023], §23.2.4.8, printed pp. 1017–1018):
`ProductRelations (toTripleShares k1₁ k2₁ tr₁) (toTripleShares k1₂ k2₂ tr₂)` holds over `ZMod q` if
and only if `(tr₁, tr₂)` is a valid authenticated Beaver triple under reconstructed keys
`(k1₁ + k1₂, k2₁ + k2₂)`. -/
theorem productRelations_toTripleShares_iff {q : ℕ} (k1₁ k2₁ k1₂ k2₂ : ZMod q)
    (tr₁ tr₂ : PartyAuthTriple (ZMod q)) :
    ProductRelations (toTripleShares k1₁ k2₁ tr₁) (toTripleShares k1₂ k2₂ tr₂) ↔
      PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) tr₁ tr₂ := by
  constructor
  · intro h
    exact ⟨h 0, ⟨(h 1).symm, (h 4).symm⟩, ⟨(h 2).symm, (h 5).symm⟩, ⟨(h 3).symm, (h 6).symm⟩⟩
  · rintro ⟨h0, ⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩⟩ k
    fin_cases k
    · exact h0
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
    · exact h5.symm
    · exact h6.symm

/-! ### Completeness, corrupt-dealer soundness (`14 / (q - 8)`), and corrupt-party privacy -/

/-- Honest party verification for authenticated Beaver-triple checking in Protocol 23.5 (`m = 7`)
with additive MAC key shares `(k1₁, k2₁)` for `P₁` and `(k1₂, k2₂)` for `P₂`
([BonehShoup2023], §23.2.4.8, printed pp. 1017–1018): each party extracts its candidate triple from
`d_i.triples`, checks that `d_i.triples` matches `toTripleShares k1_i k2_i`, and otherwise aborts
immediately; when both local consistency checks pass, the parties run
`honestPartiesRun q 7 hq d₁ d₂`. -/
@[expose] noncomputable def honestAuthPartiesRun (q : ℕ) [Fact (Nat.Prime q)] (hq : 14 < q)
    (k1₁ k2₁ k1₂ k2₂ : ZMod q) (d₁ d₂ : PartyDeal q 7) : ProbComp (Bool × Bool) :=
  if d₁.triples = toTripleShares k1₁ k2₁ (extractTriple d₁.triples) ∧
     d₂.triples = toTripleShares k1₂ k2₂ (extractTriple d₂.triples) then
    honestPartiesRun q 7 hq d₁ d₂
  else
    return (false, false)

/-- Full honest execution of the authenticated Beaver-triple check on additive key shares
`(k1₁, k2₁)`, `(k1₂, k2₂)` and triple shares `(tr₁, tr₂)`: honest dealer `deal` on
`(toTripleShares k1₁ k2₁ tr₁, toTripleShares k1₂ k2₂ tr₂)` followed by `honestAuthPartiesRun`. -/
@[expose] noncomputable def checkAuthTriple (q : ℕ) [Fact (Nat.Prime q)] (hq : 14 < q)
    (k1₁ k2₁ k1₂ k2₂ : ZMod q) (tr₁ tr₂ : PartyAuthTriple (ZMod q)) : ProbComp (Bool × Bool) := do
  let (d₁, d₂) ← deal (toTripleShares k1₁ k2₁ tr₁) (toTripleShares k1₂ k2₂ tr₂)
  honestAuthPartiesRun q hq k1₁ k2₁ k1₂ k2₂ d₁ d₂

/-- **Completeness (`= 1`)**: when `q > 14` is prime and `(tr₁, tr₂)` is a valid authenticated
Beaver triple under `(k1₁ + k1₂, k2₁ + k2₂)`, `checkAuthTriple` accepts for both parties with
probability `1`. -/
theorem eval_checkAuthTriple_eq_pure {q : ℕ} [Fact (Nat.Prime q)] (hq : 14 < q)
    {k1₁ k2₁ k1₂ k2₂ : ZMod q} {tr₁ tr₂ : PartyAuthTriple (ZMod q)}
    (hvalid : PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂) tr₁ tr₂) :
    ProbComp.eval (checkAuthTriple q hq k1₁ k2₁ k1₂ k2₂ tr₁ tr₂) = PMF.pure (true, true) := by
  let t₁ := toTripleShares k1₁ k2₁ tr₁
  let t₂ := toTripleShares k1₂ k2₂ tr₂
  have hrel : ProductRelations t₁ t₂ :=
    (productRelations_toTripleShares_iff k1₁ k2₁ k1₂ k2₂ tr₁ tr₂).mpr hvalid
  have hred :
      ProbComp.eval (checkAuthTriple q hq k1₁ k2₁ k1₂ k2₂ tr₁ tr₂) =
        ProbComp.eval (do
          let dd ← deal t₁ t₂
          honestPartiesRun q 7 hq dd.fst dd.snd) := by
    simp only [checkAuthTriple, ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun dd hdd => ?_
    simp only [deal, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hdd
    rcases hdd with ⟨e₁, _, a02, _, b02, _, hdd'⟩
    rcases hdd'.symm with rfl
    have hcons :
        (e₁.toDeal t₁).triples = toTripleShares k1₁ k2₁ (extractTriple (e₁.toDeal t₁).triples) ∧
        ((honestC2 t₁ t₂ e₁ a02 b02).toDeal t₂).triples =
          toTripleShares k1₂ k2₂
            (extractTriple ((honestC2 t₁ t₂ e₁ a02 b02).toDeal t₂).triples) := by
      simp [t₁, t₂]
    dsimp only [t₁, t₂] at hcons
    dsimp only [honestAuthPartiesRun]
    split_ifs
    rfl
  rw [hred]
  exact eval_honestProtocol_eq_pure hq hrel

/-- **Corrupt-dealer soundness (`14 / (q - 8)`)**: for prime `q > 14` and arbitrary corrupt dealer
messages `(d₁, d₂) : PartyDeal q 7 × PartyDeal q 7`, if the extracted triple fails
`PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂)`, then either `P₁` or `P₂` finishes without aborting
with probability at most `14 / (q - 8)` (from `ProductRelation.eval_honestPartiesRun_accept_le` at
`m = 7`). -/
theorem eval_honestAuthPartiesRun_accept_le {q : ℕ} [Fact (Nat.Prime q)] (hq : 14 < q)
    {k1₁ k2₁ k1₂ k2₂ : ZMod q} {d₁ d₂ : PartyDeal q 7}
    (hnot : ¬ PartyAuthTriple.Valid (k1₁ + k1₂) (k2₁ + k2₂)
        (extractTriple d₁.triples) (extractTriple d₂.triples)) :
    (ProbComp.eval (honestAuthPartiesRun q hq k1₁ k2₁ k1₂ k2₂ d₁ d₂)).toOuterMeasure
        { res : Bool × Bool | res.fst = true ∨ res.snd = true } ≤
      (14 : ℝ≥0∞) / ((q - 8 : ℕ) : ℝ≥0∞) := by
  dsimp only [honestAuthPartiesRun]
  split_ifs with hcons
  · have hnotRel : ¬ ProductRelations d₁.triples d₂.triples := by
      rw [hcons.left, hcons.right, productRelations_toTripleShares_iff]
      exact hnot
    have hbound := eval_honestPartiesRun_accept_le (m := 7) hq hnotRel
    rw [show (2 * ((7 : ℕ) : ℝ≥0∞)) = 14 by norm_num, show q - 7 - 1 = q - 8 by omega] at hbound
    exact hbound
  · rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    split_ifs with hmem
    · exfalso; simp at hmem
    · exact zero_le

/-- A two-party authenticated Beaver-triple instance carrying `P₁`'s additive key shares
`(k1₁, k2₁)`, `P₂`'s additive key shares `(k1₂, k2₂)`, and triple shares `(triple1, triple2)`
([BonehShoup2023], §23.2.4.2, Protocol 23.3, printed p. 1012; §23.2.4.8, printed pp. 1017–1018). -/
@[ext] structure AuthTripleInstance (R : Type) where
  /-- `P₁`'s additive share `k^(1)_1` of `P₁`'s MAC key `K^(1) = k^(1)_1 + k^(1)_2`. -/
  k1₁ : R
  /-- `P₁`'s additive share `k^(2)_1` of `P₂`'s MAC key `K^(2) = k^(2)_1 + k^(2)_2`. -/
  k2₁ : R
  /-- `P₂`'s additive share `k^(1)_2` of `P₁`'s MAC key `K^(1) = k^(1)_1 + k^(1)_2`. -/
  k1₂ : R
  /-- `P₂`'s additive share `k^(2)_2` of `P₂`'s MAC key `K^(2) = k^(2)_1 + k^(2)_2`. -/
  k2₂ : R
  /-- `P₁`'s shares of the authenticated Beaver triple `(a, b, c)`. -/
  triple1 : PartyAuthTriple R
  /-- `P₂`'s shares of the authenticated Beaver triple `(a, b, c)`. -/
  triple2 : PartyAuthTriple R
  deriving DecidableEq, Inhabited, Repr

/-- Validity of `inst : AuthTripleInstance R` under reconstructed keys
`(inst.k1₁ + inst.k1₂, inst.k2₁ + inst.k2₂)`. -/
@[expose] def AuthTripleInstance.Valid {R : Type} [CommRing R] (inst : AuthTripleInstance R) :
    Prop :=
  PartyAuthTriple.Valid (inst.k1₁ + inst.k1₂) (inst.k2₁ + inst.k2₂) inst.triple1 inst.triple2

instance {R : Type} [CommRing R] [DecidableEq R] (inst : AuthTripleInstance R) :
    Decidable inst.Valid :=
  inferInstanceAs
    (Decidable (PartyAuthTriple.Valid (inst.k1₁ + inst.k1₂) (inst.k2₁ + inst.k2₂)
      inst.triple1 inst.triple2))

/-- Pack an authenticated-triple sampler `chooseInputs` into `Fin 7 → TripleShare (ZMod q)` pairs
via `toTripleShares`. -/
@[expose] def AuthTripleInstance.packChooseInputs {q : ℕ} {σ : Type}
    (chooseInputs : ProbComp (AuthTripleInstance (ZMod q) × σ)) :
    ProbComp ((Fin 7 → TripleShare (ZMod q)) × (Fin 7 → TripleShare (ZMod q)) × σ) := do
  let (inst, st) ← chooseInputs
  return (toTripleShares inst.k1₁ inst.k2₁ inst.triple1,
    toTripleShares inst.k1₂ inst.k2₂ inst.triple2, st)

private theorem productRelations_of_mem_support_packChooseInputs {q : ℕ} {σ : Type}
    {chooseInputs : ProbComp (AuthTripleInstance (ZMod q) × σ)}
    (hvalid : ∀ inst st, (inst, st) ∈ (ProbComp.eval chooseInputs).support → inst.Valid)
    {t₁ t₂ : Fin 7 → TripleShare (ZMod q)} {st : σ}
    (hx : (t₁, t₂, st) ∈
      (ProbComp.eval (AuthTripleInstance.packChooseInputs chooseInputs)).support) :
    ProductRelations t₁ t₂ := by
  simp only [AuthTripleInstance.packChooseInputs, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨⟨inst, st'⟩, hinst, rfl, rfl, rfl⟩
  exact (productRelations_toTripleShares_iff
    inst.k1₁ inst.k2₁ inst.k1₂ inst.k2₂ inst.triple1 inst.triple2).mpr (hvalid inst st hinst)

/-- Interactive adversary corrupting `P₁` in the 7-relation authenticated-triple check. -/
structure AuthCorruptP1Adversary (q : ℕ) (σ : Type) where
  /-- Samples `(inst, st)`. Privacy requires `inst.Valid` on the support. -/
  chooseInputs : ProbComp (AuthTripleInstance (ZMod q) × σ)
  /-- Chooses challenge `r` after observing `P₁`'s Step 1 deal `d₁`. -/
  chooseChallenge : σ → PartyDeal q 7 → ProbComp (ZMod q × σ)
  /-- Chooses `P₁`'s evaluation opening after receiving honest `P₂`'s evaluation `(α₂, β₂, γ₂)`. -/
  sendOpening : σ → ZMod q × ZMod q × ZMod q → ProbComp ((ZMod q × ZMod q × ZMod q) × σ)
  /-- Outputs final Boolean bit after observing `P₂`'s abort/accept status. -/
  finish : σ → Option Bool → ProbComp Bool

/-- Embed `AuthCorruptP1Adversary q σ` into `CorruptP1Adversary q 7 σ` via `toTripleShares`. In
the resulting simulated experiment `experiment1P1`, `S_D^(1)` sees only
`toTripleShares inst.k1₁ inst.k2₁ inst.triple1` and ignores `inst.k1₂`, `inst.k2₂`, and
`inst.triple2`. -/
@[expose] def AuthCorruptP1Adversary.toProductAdversary {q : ℕ} {σ : Type}
    (A : AuthCorruptP1Adversary q σ) : CorruptP1Adversary q 7 σ where
  chooseInputs := AuthTripleInstance.packChooseInputs A.chooseInputs
  chooseChallenge := A.chooseChallenge
  sendOpening := A.sendOpening
  finish := A.finish

/-- **Corrupt-`P₁` exact simulation privacy** (from Fact 23.2 in
`ProductRelation.eval_experiment0P1_eq_experiment1P1`, [BonehShoup2023], §23.2.4.7, printed
pp. 1016–1017; §23.2.4.8, printed pp. 1017–1018): when `q > 14` is prime and every instance in the
support of `A.chooseInputs` satisfies `AuthTripleInstance.Valid`, the real and simulated
experiments induce identical output distributions on `Bool`. -/
theorem eval_authExperiment0P1_eq_experiment1P1 {q : ℕ} [Fact (Nat.Prime q)] (hq : 14 < q)
    {σ : Type} (A : AuthCorruptP1Adversary q σ)
    (hvalid : ∀ inst st, (inst, st) ∈ (ProbComp.eval A.chooseInputs).support → inst.Valid) :
    ProbComp.eval (experiment0P1 q 7 A.toProductAdversary) =
      ProbComp.eval (experiment1P1 q 7 A.toProductAdversary) :=
  eval_experiment0P1_eq_experiment1P1 (m := 7) hq A.toProductAdversary fun _ _ _ hx =>
    productRelations_of_mem_support_packChooseInputs hvalid hx

/-- Interactive adversary corrupting `P₂` in the 7-relation authenticated-triple check. -/
structure AuthCorruptP2Adversary (q : ℕ) (σ : Type) where
  /-- Samples `(inst, st)`. Privacy requires `inst.Valid` on the support. -/
  chooseInputs : ProbComp (AuthTripleInstance (ZMod q) × σ)
  /-- Chooses `P₂`'s evaluation opening after receiving `d₂`, `r`, and `P₁`'s evaluation
  `(α₁, β₁, γ₁)`. -/
  sendOpening :
    σ → PartyDeal q 7 → ZMod q → ZMod q × ZMod q × ZMod q →
      ProbComp ((ZMod q × ZMod q × ZMod q) × σ)
  /-- Outputs final Boolean bit after observing `P₁`'s acceptance decision. -/
  finish : σ → Bool → ProbComp Bool

/-- Embed `AuthCorruptP2Adversary q σ` into `CorruptP2Adversary q 7 σ` via `toTripleShares`. In
the resulting simulated experiment `experiment1P2`, `S_D^(2)` sees only
`toTripleShares inst.k1₂ inst.k2₂ inst.triple2` and ignores `inst.k1₁`, `inst.k2₁`, and
`inst.triple1`. -/
@[expose] def AuthCorruptP2Adversary.toProductAdversary {q : ℕ} {σ : Type}
    (A : AuthCorruptP2Adversary q σ) : CorruptP2Adversary q 7 σ where
  chooseInputs := AuthTripleInstance.packChooseInputs A.chooseInputs
  sendOpening := A.sendOpening
  finish := A.finish

/-- **Corrupt-`P₂` exact simulation privacy** (from Fact 23.2 in
`ProductRelation.eval_experiment0P2_eq_experiment1P2`, [BonehShoup2023], §23.2.4.7, printed
pp. 1016–1017; §23.2.4.8, printed pp. 1017–1018): when `q > 14` is prime and every instance in the
support of `A.chooseInputs` satisfies `AuthTripleInstance.Valid`, the real and simulated
experiments induce identical output distributions on `Bool`. -/
theorem eval_authExperiment0P2_eq_experiment1P2 {q : ℕ} [Fact (Nat.Prime q)] (hq : 14 < q)
    {σ : Type} (A : AuthCorruptP2Adversary q σ)
    (hvalid : ∀ inst st, (inst, st) ∈ (ProbComp.eval A.chooseInputs).support → inst.Valid) :
    ProbComp.eval (experiment0P2 q 7 hq A.toProductAdversary) =
      ProbComp.eval (experiment1P2 q 7 hq A.toProductAdversary) :=
  eval_experiment0P2_eq_experiment1P2 (m := 7) hq A.toProductAdversary fun _ _ _ hx =>
    productRelations_of_mem_support_packChooseInputs hvalid hx

end Cslib.Crypto.Protocols.MPC.ProductRelation
