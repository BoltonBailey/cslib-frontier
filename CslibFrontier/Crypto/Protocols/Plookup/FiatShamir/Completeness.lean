/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KZG.Scheme
public import CslibFrontier.Crypto.Protocols.Plookup.AGM
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Non-Interactive Plookup over KZG: Proof Format, Verifier, and ROM Completeness

Original formalization (Part 1 of the word-level / bit-string Fiat–Shamir compilation step toward
`#13158` Item 3) defining the public Fiat–Shamir query and proof encodings (`PlookupFSQuery`,
`PlookupFSProof`), word-level and oracle-level verifiers (`plookupFSVerifyWord`, `plookupFSVerify`),
and honest non-interactive provers (`plookupFSHonestProveOfMerged`, `plookupFSHonestProveWithRO`),
proving zero-error completeness outside grand-product poles and ROM completeness error at most
`(2 * d + 3) / q`.

## Scope

Key model boundaries of this module:

* **Relation to `CslibFrontier.Crypto.Protocols.Plookup.FiatShamir`**: `Plookup.FiatShamir` treats
  the algebraic / known-polynomial `Q`-query lazy-ROM model over group elements and `DegBoundPoly`;
  this module and `Plookup.FiatShamir.PolyBounds` stage the bit-string word-level proof format,
  verifier, completeness, and polynomial-slicing lemmas for the computational PPT AGM-to-`QSDHHard`
  Fiat–Shamir reduction under `#13158` (with table interpolation reused from
  `Plookup.AGM.plookupTableInterpCoeffs`).
* **Abstract public-input bytes**: `pubBytes : List Bool` is kept abstract here; downstream
  soundness modules instantiate it with an injective encoding of the full public input (including
  SRS and table).
* **Word verifier vs. decoded-opening predicate**: `plookupFSVerifyWord` runs
  `P.kzgVerifySingleWord` on raw bit strings without checking group-encoding membership, so
  `plookupFSVerifyWord_of_plookupFSVerify` establishes only the forward implication; soundness
  reductions use `plookupFSVerify` / `IsValidEncodedPlookupOpenings`.
* **No primary-source locator claims**: `[GabizonWilliamson2020]` and `[FiatShamir1986]` are
  background references motivating an original formalization under `#13158`; no primary-source
  section/page locators or `register_result` entry are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupFSQuery`: domain-separated Fiat–Shamir oracle queries.
* `Cslib.Crypto.Protocols.Plookup.PlookupFSProof`: public non-interactive Plookup proof words.
* `Cslib.Crypto.Protocols.Plookup.plookupFSChallengeQueries`: canonical four challenge keys.
* `Cslib.Crypto.Protocols.Plookup.plookupOpeningsToWords`: pack evaluations and openings.
* `Cslib.Crypto.Protocols.Plookup.plookupFSVerifyWord`, `plookupFSVerify`: non-interactive check.
* `Cslib.Crypto.Protocols.Plookup.plookupFSHonestProveOfMerged`,
  `plookupFSHonestProveWithRO`: honest Fiat–Shamir provers in the ROM.
* `Cslib.Crypto.Protocols.Plookup.plookupFSCompleteGame`: lazy-ROM completeness game.

## Main results

* `Cslib.Crypto.Protocols.Plookup.plookupFSVerifyWord_of_plookupFSVerify`: word-verifier bridge.
* `Cslib.Crypto.Protocols.Plookup.plookupFS_complete_of_nonPole`: zero-error deterministic
  completeness outside grand-product poles.
* `Cslib.Crypto.Protocols.Plookup.plookupFS_complete_rom`: ROM completeness error
  `≤ (2 * d + 3) / q`.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Probability RandomOracle Turing.MultiTapeTM
open Cslib.Crypto Protocols.KZG
open scoped BigOperators ENNReal

/-- Domain-separated Fiat–Shamir random-oracle queries for non-interactive Plookup over KZG.
Each query hashes only the encoded public input and prover commitment words, never AGM
coefficient vectors. -/
public inductive PlookupFSQuery where
  /-- Round-1 challenge `β` bound to public parameters and `(commF, commH₁, commH₂)`. -/
  | beta (pubBytes commF commH₁ commH₂ : List Bool)
  /-- Round-1 challenge `γ` bound to public parameters and `(commF, commH₁, commH₂)`. -/
  | gamma (pubBytes commF commH₁ commH₂ : List Bool)
  /-- Round-2 challenge `v` bound additionally to grand-product commitment `commZ`. -/
  | v (pubBytes commF commH₁ commH₂ commZ : List Bool)
  /-- Round-3 evaluation point `ζ` bound additionally to quotient commitment `commQ`. -/
  | zeta (pubBytes commF commH₁ commH₂ commZ commQ : List Bool)
  deriving DecidableEq

/-- Bit-string encoding, total decoder, and sum equivalence for `PlookupFSQuery`. -/
dec_inductive encPlookupFSQuery plookupFSQueryDecoder plookupFSQueryEquiv : PlookupFSQuery where
  | beta : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits
  | gamma : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits
  | v : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits
  | zeta : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits

public section

section ProofsAndQueries

/-- Public non-interactive Plookup proof words: five commitments `(commF, commH₁, commH₂, commZ,
commQ)` together with the ten single-point KZG opening pairs `(value, proof)`. -/
@[ext] structure PlookupFSProof where
  /-- Commitment word `[f(τ)]₀`. -/
  commF : List Bool
  /-- Commitment word `[h₁(τ)]₀`. -/
  commH₁ : List Bool
  /-- Commitment word `[h₂(τ)]₀`. -/
  commH₂ : List Bool
  /-- Commitment word `[Z(τ)]₀`. -/
  commZ : List Bool
  /-- Commitment word `[Q(τ)]₀`. -/
  commQ : List Bool
  /-- Ten encoded KZG openings at `ζ` and `ω * ζ`. -/
  opens : PlookupOpenWords

/-- Framed encoding and total decoder for `PlookupFSProof`. -/
enc_structure encPlookupFSProof : PlookupFSProof where
  commF : encBits,
  commH₁ : encBits,
  commH₂ : encBits,
  commZ : encBits,
  commQ : encBits,
  opens : encPlookupOpenWords

/-- Project a public proof onto `PlookupCommitments (List Bool)` using precomputed `commT`. -/
@[expose] def PlookupFSProof.toCommitments (commT : List Bool) (prf : PlookupFSProof) :
    PlookupCommitments (List Bool) where
  commF := prf.commF
  commT := commT
  commH₁ := prf.commH₁
  commH₂ := prf.commH₂
  commZ := prf.commZ
  commQ := prf.commQ

/-- Four canonical random-oracle query keys for public input bytes `pubBytes` and proof `prf`. -/
@[expose] def plookupFSChallengeQueries (pubBytes : List Bool) (prf : PlookupFSProof) :
    PlookupFSQuery × PlookupFSQuery × PlookupFSQuery × PlookupFSQuery :=
  (.beta pubBytes prf.commF prf.commH₁ prf.commH₂,
   .gamma pubBytes prf.commF prf.commH₁ prf.commH₂,
   .v pubBytes prf.commF prf.commH₁ prf.commH₂ prf.commZ,
   .zeta pubBytes prf.commF prf.commH₁ prf.commH₂ prf.commZ prf.commQ)

end ProofsAndQueries

section VerifierAndCompleteness

/-- Pack `PlookupEvaluations` and `PlookupOpenings` into encoded `PlookupOpenWords`. -/
@[expose] def plookupOpeningsToWords (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) : PlookupOpenWords where
  slotF := ⟨evals.evalF.val, P.G₀.encode desc opens.proofF⟩
  slotT := ⟨evals.evalT.val, P.G₀.encode desc opens.proofT⟩
  slotTShift := ⟨evals.evalTShift.val, P.G₀.encode desc opens.proofTShift⟩
  slotH₁ := ⟨evals.evalH₁.val, P.G₀.encode desc opens.proofH₁⟩
  slotH₁Shift := ⟨evals.evalH₁Shift.val, P.G₀.encode desc opens.proofH₁Shift⟩
  slotH₂ := ⟨evals.evalH₂.val, P.G₀.encode desc opens.proofH₂⟩
  slotH₂Shift := ⟨evals.evalH₂Shift.val, P.G₀.encode desc opens.proofH₂Shift⟩
  slotZ := ⟨evals.evalZ.val, P.G₀.encode desc opens.proofZ⟩
  slotZShift := ⟨evals.evalZShift.val, P.G₀.encode desc opens.proofZShift⟩
  slotQ := ⟨evals.evalQ.val, P.G₀.encode desc opens.proofQ⟩

private theorem plookupOpenWordsToEvals_openingsToWords (P : PairingGroupFamily)
    (desc : P.G₀.Desc) (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) :
    plookupOpenWordsToEvals (P.G₀.order desc) (plookupOpeningsToWords P desc evals opens) =
      evals := by
  cases evals
  simp [plookupOpenWordsToEvals, plookupOpeningsToWords]

private theorem isValidEncodedKZGSlot_encode {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {deg : ℕ} (τ : ZMod (P.G₀.order desc)) (C : P.G₀.Carrier desc) (z y : ZMod (P.G₀.order desc))
    (π : P.G₀.Carrier desc) :
    IsValidEncodedKZGSlot P desc deg τ (P.G₀.encode desc C) z ⟨y.val, P.G₀.encode desc π⟩ ↔
      kzgVerifySingle (KZGSRS.setup P desc deg τ) C z y π = true := by
  constructor
  · rintro ⟨C', π', hC, hπ, hv⟩
    rw [← P.G₀.encode_injective desc hC, ← P.G₀.encode_injective desc hπ] at hv
    simpa [ZMod.natCast_zmod_val] using hv
  · intro hv
    exact ⟨C, π, rfl, rfl, by simpa [ZMod.natCast_zmod_val] using hv⟩

private theorem isValidEncodedPlookupOpenings_openingsToWords {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {tSrs : ℕ} (τ : ZMod (P.G₀.order desc))
    (comms : PlookupCommitments (P.G₀.Carrier desc)) (ω ζ : ZMod (P.G₀.order desc))
    (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) :
    let commW : PlookupCommitments (List Bool) :=
      { commF := P.G₀.encode desc comms.commF
        commT := P.G₀.encode desc comms.commT
        commH₁ := P.G₀.encode desc comms.commH₁
        commH₂ := P.G₀.encode desc comms.commH₂
        commZ := P.G₀.encode desc comms.commZ
        commQ := P.G₀.encode desc comms.commQ }
    IsValidEncodedPlookupOpenings P desc tSrs τ commW ω.val ζ.val
        (plookupOpeningsToWords P desc evals opens) ↔
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commF ζ evals.evalF opens.proofF = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commT ζ evals.evalT opens.proofT = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commT (ω * ζ) evals.evalTShift
        opens.proofTShift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₁ ζ evals.evalH₁
        opens.proofH₁ = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₁ (ω * ζ) evals.evalH₁Shift
        opens.proofH₁Shift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₂ ζ evals.evalH₂
        opens.proofH₂ = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₂ (ω * ζ) evals.evalH₂Shift
        opens.proofH₂Shift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commZ ζ evals.evalZ opens.proofZ = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commZ (ω * ζ) evals.evalZShift
        opens.proofZShift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commQ ζ evals.evalQ
        opens.proofQ = true := by
  simp only [IsValidEncodedPlookupOpenings, plookupOpeningsToWords, Nat.cast_mul,
    ZMod.natCast_zmod_val, isValidEncodedKZGSlot_encode]

/-- Word-level non-interactive Plookup verification against precomputed `commT`, `g1Tau`, and
derived challenges `(β, γ, v, ζ)`: checks all ten `kzgVerifySingleWord` pairing equations and
`plookupCheckEq`. -/
@[expose] noncomputable def plookupFSVerifyWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (g1Tau commT : List Bool) (d ω : ℕ) (prf : PlookupFSProof) (β γ v ζ : ℕ) : Bool :=
  let q := P.G₀.order desc
  let srsW : PairingGroupFamily.KZGSRSWord := ⟨[], g1Tau, []⟩
  let z := ζ
  let zs := (ω * ζ) % q
  let op := prf.opens
  let evals := plookupOpenWordsToEvals q op
  P.kzgVerifySingleWord desc srsW prf.commF z op.slotF.val op.slotF.proof &&
  P.kzgVerifySingleWord desc srsW commT z op.slotT.val op.slotT.proof &&
  P.kzgVerifySingleWord desc srsW commT zs op.slotTShift.val op.slotTShift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₁ z op.slotH₁.val op.slotH₁.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₁ zs op.slotH₁Shift.val op.slotH₁Shift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₂ z op.slotH₂.val op.slotH₂.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₂ zs op.slotH₂Shift.val op.slotH₂Shift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commZ z op.slotZ.val op.slotZ.proof &&
  P.kzgVerifySingleWord desc srsW prf.commZ zs op.slotZShift.val op.slotZShift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commQ z op.slotQ.val op.slotQ.proof &&
  decide (plookupCheckEq d (ω : ZMod q) (β : ZMod q) (γ : ZMod q) (v : ZMod q) (ζ : ZMod q)
    evals)

/-- Non-interactive Plookup Fiat–Shamir verification predicate in the random-oracle model for
trapdoor setup `KZGSRS.setup P desc tSrs τ`, table `t`, public input encoding `pubBytes`, proof
`prf`, and random-oracle function `ro : PlookupFSQuery → ZMod q`. -/
@[expose] noncomputable def plookupFSVerify (P : PairingGroupFamily) {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (prf : PlookupFSProof) (ro : PlookupFSQuery → ZMod (P.G₀.order desc)) : Prop :=
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
  let tPoly := plookupInterp d (ω : ZMod q) t
  let comms := prf.toCommitments (P.G₀.encode desc (kzgCommit srs tPoly))
  IsValidEncodedPlookupOpenings P desc tSrs τ comms ω (ro kζ).val prf.opens ∧
    plookupCheckEq d (ω : ZMod q) (ro kβ) (ro kγ) (ro kv) (ro kζ)
      (plookupOpenWordsToEvals q prf.opens)

private theorem kzgVerifySingleWord_eq_of_srsW {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (C : P.G₀.Carrier desc) (z y : ℕ)
    (π : P.G₀.Carrier desc) :
    P.kzgVerifySingleWord desc ⟨[], P.G₁.encode desc (τ • P.G₁.generator desc), []⟩
        (P.G₀.encode desc C) z y (P.G₀.encode desc π) =
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) C (z : ZMod (P.G₀.order desc))
        (y : ZMod (P.G₀.order desc)) π := by
  have heq : PairingGroupFamily.kzgVerifySingleWord P desc
      ⟨[], P.G₁.encode desc (τ • P.G₁.generator desc), []⟩
      (P.G₀.encode desc C) z y (P.G₀.encode desc π) =
      PairingGroupFamily.kzgVerifySingleWord P desc
        (PairingGroupFamily.kzgSRSToWord (KZGSRS.setup P desc tSrs τ))
        (P.G₀.encode desc C) z y (P.G₀.encode desc π) := rfl
  rw [heq]
  exact PairingGroupFamily.kzgVerifySingleWord_eq P desc tSrs (KZGSRS.setup P desc tSrs τ) C z y π

/-- Any valid encoded proof satisfying `plookupFSVerify` also satisfies `plookupFSVerifyWord`. -/
theorem plookupFSVerifyWord_of_plookupFSVerify {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} {τ : ZMod (P.G₀.order desc)} {d ω : ℕ}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)} {pubBytes : List Bool}
    {prf : PlookupFSProof} {ro : PlookupFSQuery → ZMod (P.G₀.order desc)}
    (h : plookupFSVerify P (tSrs := tSrs) τ d ω t pubBytes prf ro) :
    let q := P.G₀.order desc
    let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
    let srs := KZGSRS.setup P desc tSrs τ
    let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod q) t))
    plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω prf
        (ro kβ).val (ro kγ).val (ro kv).val (ro kζ).val = true := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  rcases h with ⟨⟨hF, hT, hTs, hH₁, hH₁s, hH₂, hH₂s, hZ, hZs, hQ⟩, hchk⟩
  have slot_eq : ∀ {commWord : List Bool} {z : ZMod (P.G₀.order desc)} (zNat : ℕ)
      {slot : PlookupSlotWord}, (zNat : ZMod (P.G₀.order desc)) = z →
      IsValidEncodedKZGSlot P desc tSrs τ commWord z slot →
      P.kzgVerifySingleWord desc ⟨[], P.G₁.encode desc (τ • P.G₁.generator desc), []⟩
        commWord zNat slot.val slot.proof = true := by
    rintro commWord z zNat slot rfl ⟨C, π, rfl, hp, hv⟩
    rw [hp, kzgVerifySingleWord_eq_of_srsW (tSrs := tSrs) τ C zNat slot.val π]
    exact hv
  let ζZ := ro (.zeta pubBytes prf.commF prf.commH₁ prf.commH₂ prf.commZ prf.commQ)
  have hzshift : (((ω * ζZ.val) % P.G₀.order desc : ℕ) : ZMod (P.G₀.order desc)) = ↑(ω * ζZ.val) :=
    by simp [ZMod.natCast_mod]
  dsimp only [plookupFSVerifyWord, plookupFSChallengeQueries]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨slot_eq _ (by simp) hF, slot_eq _ (by simp) hT⟩, slot_eq _ hzshift hTs⟩,
    slot_eq _ (by simp) hH₁⟩, slot_eq _ hzshift hH₁s⟩, slot_eq _ (by simp) hH₂⟩,
    slot_eq _ hzshift hH₂s⟩, slot_eq _ (by simp) hZ⟩, slot_eq _ hzshift hZs⟩,
    slot_eq _ (by simp) hQ⟩, by simpa [plookupFSChallengeQueries, ZMod.natCast_zmod_val] using hchk⟩

/-- Honest non-interactive prover with direct oracle access `ro : PlookupFSQuery → ZMod q` for a
merged sorted lookup vector `s` matching `(f, t)`. -/
@[expose] noncomputable def plookupFSHonestProveOfMerged (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (srs : KZGSRS P desc tSrs) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (ro : PlookupFSQuery → ZMod (P.G₀.order desc)) : PlookupFSProof :=
  let q := P.G₀.order desc
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let tPoly := plookupInterp d ωZ t
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let commF := P.G₀.encode desc (kzgCommit srs fPoly)
  let commH₁ := P.G₀.encode desc (kzgCommit srs h₁Poly)
  let commH₂ := P.G₀.encode desc (kzgCommit srs h₂Poly)
  let β := ro (.beta pubBytes commF commH₁ commH₂)
  let γ := ro (.gamma pubBytes commF commH₁ commH₂)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  let commZ := P.G₀.encode desc (kzgCommit srs zPoly)
  let v := ro (.v pubBytes commF commH₁ commH₂ commZ)
  let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
  let commQ := P.G₀.encode desc (kzgCommit srs qPoly)
  let ζ := ro (.zeta pubBytes commF commH₁ commH₂ commZ commQ)
  let evals := plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  let opens := plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  ⟨commF, commH₁, commH₂, commZ, commQ, plookupOpeningsToWords P desc evals opens⟩

/-- **Exact zero-error Fiat–Shamir completeness outside grand-product poles**: for every oracle
function `ro` whose round-1 challenges `(β, γ)` satisfy `plookupDen ... β γ k ≠ 0` at every step,
`plookupFSVerify` (and `plookupFSVerifyWord`) accepts the honest proof identically with zero
error. -/
theorem plookupFS_complete_of_nonPole {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : plookupLHS f t = plookupRHS s) (pubBytes : List Bool)
    (ro : PlookupFSQuery → ZMod (P.G₀.order desc))
    (hden :
      let srs := KZGSRS.setup P desc tSrs τ
      let ωZ : ZMod (P.G₀.order desc) := ω
      let commF := P.G₀.encode desc (kzgCommit srs (plookupInterp d ωZ (Fin.snoc f 0)))
      let commH₁ := P.G₀.encode desc (kzgCommit srs (plookupInterp d ωZ (plookupSplitH₁ s)))
      let commH₂ := P.G₀.encode desc (kzgCommit srs (plookupInterp d ωZ (plookupSplitH₂ s)))
      let β := ro (.beta pubBytes commF commH₁ commH₂)
      let γ := ro (.gamma pubBytes commF commH₁ commH₂)
      ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) :
    let srs := KZGSRS.setup P desc tSrs τ
    let prf := plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro
    plookupFSVerify P (tSrs := tSrs) τ d ω t pubBytes prf ro ∧
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
      let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod (P.G₀.order desc)) t))
      plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω prf
        (ro kβ).val (ro kγ).val (ro kv).val (ro kζ).val = true := by
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let tPoly := plookupInterp d ωZ t
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let commF := P.G₀.encode desc (kzgCommit srs fPoly)
  let commH₁ := P.G₀.encode desc (kzgCommit srs h₁Poly)
  let commH₂ := P.G₀.encode desc (kzgCommit srs h₂Poly)
  let β := ro (.beta pubBytes commF commH₁ commH₂)
  let γ := ro (.gamma pubBytes commF commH₁ commH₂)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  let commZ := P.G₀.encode desc (kzgCommit srs zPoly)
  let v := ro (.v pubBytes commF commH₁ commH₂ commZ)
  let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
  let ζ := ro (.zeta pubBytes commF commH₁ commH₂ commZ (P.G₀.encode desc (kzgCommit srs qPoly)))
  have hvs := plookupKZG_complete_of_polyIdentity (P := P) (desc := desc) (tSrs := tSrs)
    τ hω htSrs hs β γ v ζ hden
  simp only [plookupKZGVerify, Bool.and_eq_true, decide_eq_true_eq] at hvs
  rcases hvs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  have hfs : plookupFSVerify P (tSrs := tSrs) τ d ω t pubBytes
      (plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro) ro := by
    let comms := plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly
    have hval := (isValidEncodedPlookupOpenings_openingsToWords (P := P) (tSrs := tSrs) τ
      comms ωZ ζ (plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      (plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)).mpr
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have : NeZero q := ⟨(P.G₀.prime_order desc).ne_zero⟩
    have hopen : IsValidEncodedPlookupOpenings P desc tSrs τ
        ((plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro).toCommitments
          (P.G₀.encode desc (kzgCommit srs tPoly)))
        ω ζ.val (plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro).opens := by
      dsimp only [IsValidEncodedPlookupOpenings] at hval ⊢
      simpa only [comms, plookupKZGCommit, ωZ, Nat.cast_mul, ZMod.natCast_zmod_val,
        plookupFSHonestProveOfMerged, PlookupFSProof.toCommitments] using hval
    exact ⟨hopen, by simpa [plookupFSHonestProveOfMerged, plookupOpenWordsToEvals_openingsToWords,
      plookupFSChallengeQueries] using h11⟩
  exact ⟨hfs, plookupFSVerifyWord_of_plookupFSVerify hfs⟩

/-- Honest non-interactive prover executing inside `ProbOracleComp` over pure commitment queries
`PlookupFSQuery → ZMod (P.G₀.order desc)`. -/
@[expose] noncomputable def plookupFSHonestProveWithRO (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (srs : KZGSRS P desc tSrs) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool) :
    ProbOracleComp (fun _ : PlookupFSQuery => ZMod (P.G₀.order desc)) PlookupFSProof := do
  let q := P.G₀.order desc
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let commF := P.G₀.encode desc (kzgCommit srs fPoly)
  let commH₁ := P.G₀.encode desc (kzgCommit srs h₁Poly)
  let commH₂ := P.G₀.encode desc (kzgCommit srs h₂Poly)
  let β ← ProbOracleComp.query (.beta pubBytes commF commH₁ commH₂)
  let γ ← ProbOracleComp.query (.gamma pubBytes commF commH₁ commH₂)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  let commZ := P.G₀.encode desc (kzgCommit srs zPoly)
  let v ← ProbOracleComp.query (.v pubBytes commF commH₁ commH₂ commZ)
  let tPoly := plookupInterp d ωZ t
  let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
  let commQ := P.G₀.encode desc (kzgCommit srs qPoly)
  let ζ ← ProbOracleComp.query (.zeta pubBytes commF commH₁ commH₂ commZ commQ)
  let evals := plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  let opens := plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  return ⟨commF, commH₁, commH₂, commZ, commQ, plookupOpeningsToWords P desc evals opens⟩

/-- Lazy-ROM completeness experiment for `plookupFSHonestProveWithRO` and `plookupFSVerifyWord`.
-/
@[expose] noncomputable def plookupFSCompleteGame (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool) : Game := do
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
  let dist : PlookupFSQuery → PMF (ZMod q) := fun _ => PMF.uniformOfFintype (ZMod q)
  let (prf, cache) ← ProbOracleComp.runWith (memoize dist)
    (plookupFSHonestProveWithRO P srs d ω f t s pubBytes) []
  let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
  let (β, c₁) ← memoize dist kβ cache
  let (γ, c₂) ← memoize dist kγ c₁
  let (v, c₃) ← memoize dist kv c₂
  let (ζ, _) ← memoize dist kζ c₃
  let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod q) t))
  return plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω prf
    β.val γ.val v.val ζ.val

private theorem card_filter_plookupDen_le {q d : ℕ} [Fact (Nat.Prime q)]
    (h₁ h₂ : Fin (d + 2) → ZMod q) :
    (Finset.univ.filter fun p : ZMod q × ZMod q =>
      ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0).card ≤ q + (q - 1) * (2 * (d + 1)) := by
  classical
  have hsplit : (Finset.univ.filter fun p : ZMod q × ZMod q =>
      ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0).card =
      ∑ β : ZMod q, (Finset.univ.filter fun γ : ZMod q =>
        ∃ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun β _ => (Finset.card_filter _ _).symm
  rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-1 : ZMod q))]
  refine Nat.add_le_add ((Finset.card_filter_le _ _).trans (by simp [ZMod.card])) ?_
  calc ∑ β ∈ Finset.univ.erase (-1 : ZMod q),
        (Finset.univ.filter fun γ : ZMod q =>
          ∃ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = 0).card
      ≤ ∑ _β ∈ Finset.univ.erase (-1 : ZMod q), (2 * (d + 1)) := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have h1b : (1 : ZMod q) + β ≠ 0 := fun h0 =>
          (Finset.mem_erase.mp hβ).1 (by linear_combination h0)
        let f₁ : Fin (d + 1) → ZMod q :=
          fun k => -(h₁ k.castSucc + β * h₁ k.succ) * (1 + β)⁻¹
        let f₂ : Fin (d + 1) → ZMod q :=
          fun k => -(h₂ k.castSucc + β * h₂ k.succ) * (1 + β)⁻¹
        have hsub : (Finset.univ.filter fun γ : ZMod q =>
            ∃ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = 0) ⊆
            Finset.univ.image f₁ ∪ Finset.univ.image f₂ := by
          intro γ hγ
          rcases (Finset.mem_filter.mp hγ).2 with ⟨k, hk⟩
          simp only [plookupDen, mul_eq_zero] at hk
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases hk with h0 | h0
          · refine Or.inl ⟨k, ?_⟩
            have : γ * (1 + β) = -(h₁ k.castSucc + β * h₁ k.succ) := by linear_combination h0
            calc
              f₁ k = (γ * (1 + β)) * (1 + β)⁻¹ := by
                dsimp [f₁]
                rw [this]
              _ = γ := by rw [mul_assoc, mul_inv_cancel₀ h1b, mul_one]
          · refine Or.inr ⟨k, ?_⟩
            have : γ * (1 + β) = -(h₂ k.castSucc + β * h₂ k.succ) := by linear_combination h0
            calc
              f₂ k = (γ * (1 + β)) * (1 + β)⁻¹ := by
                dsimp [f₂]
                rw [this]
              _ = γ := by rw [mul_assoc, mul_inv_cancel₀ h1b, mul_one]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        simpa [two_mul] using Nat.add_le_add
          (Finset.card_image_le (f := f₁) (s := Finset.univ))
          (Finset.card_image_le (f := f₂) (s := Finset.univ))
    _ = (q - 1) * (2 * (d + 1)) := by simp [ZMod.card]

private theorem toOuterMeasure_plookupDen_bad_le {q d : ℕ} [Fact (Nat.Prime q)]
    (h₁ h₂ : Fin (d + 2) → ZMod q) :
    (PMF.uniformOfFintype (ZMod q × ZMod q)).toOuterMeasure
        {p : ZMod q × ZMod q | ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0} ≤
      ((2 * d + 3 : ℕ) : ℝ≥0∞) / q := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (Fact.out : Nat.Prime q).pos ?_
  rw [Fintype.card_prod, ZMod.card]
  calc q * (Finset.univ.filter fun p : ZMod q × ZMod q =>
        ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0).card
      ≤ q * (q + (q - 1) * (2 * (d + 1))) :=
        Nat.mul_le_mul_left q (card_filter_plookupDen_le h₁ h₂)
    _ ≤ q * (q + q * (2 * (d + 1))) :=
        Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le q 1)) q)
    _ = (2 * d + 3) * (q * q) := by ring

private def plookupFSRoOf {q : ℕ} (β γ v ζ : ZMod q) : PlookupFSQuery → ZMod q
  | .beta _ _ _ _ => β
  | .gamma _ _ _ _ => γ
  | .v _ _ _ _ _ => v
  | .zeta _ _ _ _ _ _ => ζ

private noncomputable def plookupFSCompleteStep (P : PairingGroupFamily) {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (β γ : ZMod (P.G₀.order desc)) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod (P.G₀.order desc)) t))
  let u := PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  u.bind fun v => u.bind fun ζ =>
    let prf := plookupFSHonestProveOfMerged P srs d ω f t s pubBytes (plookupFSRoOf β γ v ζ)
    PMF.pure (plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω
      prf β.val γ.val v.val ζ.val)

private theorem plookupFSCompleteGame_eq {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}
    (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool) :
    plookupFSCompleteGame P (tSrs := tSrs) τ d ω f t hf pubBytes =
      let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
      let u := PMF.uniformOfFintype (ZMod (P.G₀.order desc))
      u.bind fun β => u.bind fun γ =>
        plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  dsimp only [plookupFSCompleteGame, plookupFSHonestProveWithRO, plookupFSCompleteStep]
  have hbind : ∀ {α β : Type} (p : PMF α) (f : α → PMF β), (p >>= f) = p.bind f := fun _ _ => rfl
  have hpure : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    memoize, List.lookup, BEq.beq, reduceCtorEq, decide_false, hbind, hpure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun β => congrArg (PMF.bind _) (funext fun γ =>
    congrArg (PMF.bind _) (funext fun v => congrArg (PMF.bind _) (funext fun ζ => ?_))))
  simp only [plookupFSChallengeQueries, List.lookup, BEq.beq, reduceCtorEq, decide_false,
    decide_true, PMF.pure_bind]
  rfl

private theorem plookupFSCompleteStep_pair_le {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : plookupLHS f t = plookupRHS s) (pubBytes : List Bool)
    (β γ : ZMod (P.G₀.order desc)) :
    (plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ).toOuterMeasure {false} ≤
      if ∃ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k = 0
      then (1 : ℝ≥0∞) else 0 := by
  have hne : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  split_ifs with hbad
  · rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun b => Set.indicator_le_self _ _ b).trans_eq (PMF.tsum_coe _)
  · push Not at hbad
    dsimp only [plookupFSCompleteStep]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun ζ _ => ?_))
    have hc := plookupFS_complete_of_nonPole (P := P) (desc := desc) (tSrs := tSrs) τ hω htSrs hs
      pubBytes (plookupFSRoOf β γ v ζ) (by simpa [plookupFSRoOf] using hbad)
    have hval := hc.2
    simp only [plookupFSChallengeQueries, plookupFSRoOf] at hval
    change (PMF.uniformOfFintype (ZMod (P.G₀.order desc)) ζ * (PMF.pure _).toOuterMeasure {false})
      = 0
    rw [hval, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff]
    simp

/-- **Unconditioned ROM completeness of non-interactive Plookup**: the honest prover fails with
probability at most `(2 * d + 3) / q` over a lazy uniform random oracle (exact `0` error outside
the grand-product poles by `plookupFS_complete_of_nonPole`). -/
theorem plookupFS_complete_rom {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}
    (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool) :
    (plookupFSCompleteGame P (tSrs := tSrs) τ d ω f t hf pubBytes).toOuterMeasure {false} ≤
      ((2 * d + 3 : ℕ) : ℝ≥0∞) / P.G₀.order desc := by
  have : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hne : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  let q := P.G₀.order desc
  let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
  have hs : plookupLHS f t = plookupRHS s :=
    Classical.choose_spec (exists_plookup_polyIdentity_of_subset hf)
  rw [plookupFSCompleteGame_eq]
  let u := PMF.uniformOfFintype (ZMod q)
  let bad : ZMod q × ZMod q → Prop :=
    fun p => ∃ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) p.1 p.2 k = 0
  have hsum_le :
      (u.bind fun β => u.bind fun γ =>
        plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ).toOuterMeasure {false} ≤
        ∑' p : ZMod q × ZMod q, (PMF.uniformOfFintype (ZMod q × ZMod q)) p *
          (if bad p then (1 : ℝ≥0∞) else 0) := by
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ => ?_
    have hstep :=
      plookupFSCompleteStep_pair_le (P := P) (tSrs := tSrs) τ hω htSrs hs pubBytes β γ
    have hmul : u β * u γ = (PMF.uniformOfFintype (ZMod q × ZMod q)) (β, γ) := by
      simp only [u, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
      exact (ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by simpa [ZMod.card] using hne.ne)))
        (Or.inl (ENNReal.natCast_ne_top _))).symm
    rw [← mul_assoc, hmul]
    gcongr
  refine hsum_le.trans ((le_of_eq ?_).trans
    (toOuterMeasure_plookupDen_bad_le (plookupSplitH₁ s) (plookupSplitH₂ s)))
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : bad p <;> simp [hp, bad, q]

end VerifierAndCompleteness

end

end Cslib.Crypto.Protocols.Plookup
