/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.CompositeSig.Combiner
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Composite Signature Non-Separability (Anti-Stripping) and Missing-Prefix Counterexample

Formalizes the non-separability (anti-stripping) properties of LAMPS Composite ML-DSA
([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Sections 2.2, 9.2.3, and 9.4) together with
a minimal defensive counterexample proving that omitting the RFC 10073 domain prefix completely
breaks non-separability even when both component schemes are secure:

* **Prefix-guarded anti-stripping (`WeakNonSeparableLeft`, `WeakNonSeparableRight`):** given
  adaptive access to the composite signing oracle under any tag `tag` prefixed by the 32-byte
  RFC 10073 domain prefix `"CompositeAlgorithmSignatures2025"` (`isCompositePrefixedBits tag =
  true`, in particular `domainTagBits alg ctx`), no oracle-PPT adversary can produce a valid
  standalone component signature on any non-composite-prefixed message
  (`weakNonSeparableLeft_of_eufCma`, `weakNonSeparableRight_of_eufCma`,
  `weakNonSeparableLeft_of_rfc10073`, `weakNonSeparableRight_of_rfc10073`). The reduction has tight
  loss factor `1` and requires only component `EUFCMA`.
* **Cross-algorithm / cross-context anti-stripping (`CrossAlgNonSeparableLeft`,
  `CrossAlgNonSeparableRight`):** given composite signing queries under `(alg₁, ctx₁)`, no
  oracle-PPT adversary can produce a valid component signature under a distinct
  `(alg₂, ctx₂) ≠ (alg₁, ctx₁)` (`crossAlgNonSeparableLeft_of_eufCma`,
  `crossAlgNonSeparableRight_of_eufCma`), via `domainTagBits_append_inj`.
* **Fresh-message component extraction (`FreshNonSeparableLeft`, `FreshNonSeparableRight`):**
  even on composite-framed messages `framedRep tag H hk mStar`, no oracle-PPT adversary can extract
  a valid component signature for a fresh `mStar ∉ queried` under component `EUFCMA` and
  `CollisionResistant H` (`freshNonSeparableLeft_of_eufCma_crhf`,
  `freshNonSeparableRight_of_eufCma_crhf`).
* **Defensive missing-domain-prefix stripping counterexample (`not_weakNonSeparableLeft_unprefixed`,
  `not_weakNonSeparableRight_unprefixed`):** when the composite domain prefix is omitted
  (`unprefixedCompositeScheme`), the 1-query oracle-PPT strippers `prefixOmissionLeftStripper` and
  `prefixOmissionRightStripper` extract valid standalone component signatures on unprefixed
  messages with exact probability `1`, regardless of whether `S₁` and `S₂` are `EUFCMA` or `SUFCMA`.

## Main definitions

* `Cslib.Crypto.CompositeSig.isCompositePrefixedBits`: bit-level check for the RFC 10073 32-byte
  ASCII prefix `"CompositeAlgorithmSignatures2025"`.
* `Cslib.Crypto.CompositeSig.stripLeftGame`, `stripRightGame`, `WeakNonSeparableLeft`,
  `WeakNonSeparableRight`: standalone anti-stripping games and security predicates.
* `Cslib.Crypto.CompositeSig.crossAlgStripLeftGame`, `crossAlgStripRightGame`,
  `CrossAlgNonSeparableLeft`, `CrossAlgNonSeparableRight`: cross-algorithm/cross-context
  anti-stripping games.
* `Cslib.Crypto.CompositeSig.freshStripLeftGame`, `freshStripRightGame`, `FreshNonSeparableLeft`,
  `FreshNonSeparableRight`: fresh-message component extraction games.
* `Cslib.Crypto.CompositeSig.unprefixedCompositeScheme`, `prefixOmissionLeftStripper`,
  `prefixOmissionRightStripper`: defensive missing-prefix model and 1-query strippers.

## Main results

* `Cslib.Crypto.CompositeSig.weakNonSeparableLeft_of_eufCma`,
  `Cslib.Crypto.CompositeSig.weakNonSeparableRight_of_eufCma`: anti-stripping from domain prefix
  and component `EUFCMA`.
* `Cslib.Crypto.CompositeSig.crossAlgNonSeparableLeft_of_eufCma`,
  `Cslib.Crypto.CompositeSig.crossAlgNonSeparableRight_of_eufCma`: cross-algorithm/cross-context
  non-separability from `domainTagBits_append_inj` and component `EUFCMA`.
* `Cslib.Crypto.CompositeSig.freshNonSeparableLeft_of_eufCma_crhf`,
  `Cslib.Crypto.CompositeSig.freshNonSeparableRight_of_eufCma_crhf`: fresh-message component
  unforgeability under component `EUFCMA` + `CollisionResistant H`.
* `Cslib.Crypto.CompositeSig.succProbability_stripLeftGame_unprefixed_eq_one`,
  `Cslib.Crypto.CompositeSig.not_weakNonSeparableLeft_unprefixed`,
  `Cslib.Crypto.CompositeSig.succProbability_stripRightGame_unprefixed_eq_one`,
  `Cslib.Crypto.CompositeSig.not_weakNonSeparableRight_unprefixed`: missing-domain-prefix
  stripping counterexamples.

## References

* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 2.2, 9.2.3, and 9.4.
* N. Bindel, U. Herath, M. McKague, D. Stebila, *Transitioning to a Quantum-Resistant Public Key
  Infrastructure*, PQCrypto 2017 (non-separability definitions for hybrid signatures; locator not
  verified).
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### RFC 10073 composite prefix predicate -/

/-- Check whether a bit string begins with the RFC 10073 32-byte ASCII domain prefix
`"CompositeAlgorithmSignatures2025"` encoded in big-endian bit order. -/
def isCompositePrefixedBits (msg : List Bool) : Bool :=
  (bytesToBitsBE compositePrefix).isPrefixOf msg

/-- Appending any suffix to a composite-prefixed bit string preserves `isCompositePrefixedBits`. -/
@[simp, scoped grind =] theorem isCompositePrefixedBits_append_of_eq_true {pre rest : List Bool}
    (h : isCompositePrefixedBits pre = true) :
    isCompositePrefixedBits (pre ++ rest) = true := by
  unfold isCompositePrefixedBits at h ⊢
  rw [List.isPrefixOf_iff_prefix] at h ⊢
  exact h.trans (List.prefix_append pre rest)

/-- Every RFC 10073 `domainTagBits alg ctx ++ rest` starts with the composite prefix. -/
@[scoped grind =] theorem isCompositePrefixedBits_domainTagBits_append
    (alg : Algorithm) (ctx : List Byte) (rest : List Bool) :
    isCompositePrefixedBits (domainTagBits alg ctx ++ rest) = true := by
  unfold isCompositePrefixedBits domainTagBits
  rw [List.isPrefixOf_iff_prefix]
  simp only [bytesToBitsBE_append, List.append_assoc]
  exact List.prefix_append _ _

/-- Every RFC 10073 `domainTagBits alg ctx` starts with the composite prefix. -/
@[simp, scoped grind =] theorem isCompositePrefixedBits_domainTagBits
    (alg : Algorithm) (ctx : List Byte) :
    isCompositePrefixedBits (domainTagBits alg ctx) = true := by
  simpa using isCompositePrefixedBits_domainTagBits_append alg ctx []

/-- The empty bit string is not composite-prefixed (because `compositePrefix` has 32 bytes). -/
@[simp, scoped grind =] theorem isCompositePrefixedBits_nil :
    isCompositePrefixedBits [] = false := by
  decide

/-! ### Non-separability games -/

section Games

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Left-component standalone stripping game** (RFC 10073, Section 9.2.3): the adversary receives
the composite public key and adaptive composite signing oracle access, and wins by outputting a
non-composite-prefixed message `mStar` with a valid standalone `S₁` signature `σ₁`. -/
noncomputable def stripLeftGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₁), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !isCompositePrefixedBits mStar && S₁.verify pkRec.pqPK mStar σ₁

/-- **Right-component standalone stripping game** (RFC 10073, Section 9.2.3): symmetric to
`stripLeftGame` targeting standalone `S₂` verification. -/
noncomputable def stripRightGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₂), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !isCompositePrefixedBits mStar && S₂.verify pkRec.tradPK mStar σ₂

/-- Weak non-separability (anti-stripping) for the left (`S₁`) component against all uniform strict
oracle-PPT adversaries. -/
def WeakNonSeparableLeft
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (stripLeftGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Weak non-separability (anti-stripping) for the right (`S₂`) component against all uniform
strict oracle-PPT adversaries. -/
def WeakNonSeparableRight
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (stripRightGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- **Cross-algorithm / cross-context left stripping game** (RFC 10073, Section 9.4): the signing
oracle signs under `(alg₁, ctx₁)`, and the adversary wins by outputting a digest `dStar` and
component signature `σ₁` valid for `S₁` under a target `(alg₂, ctx₂)`. -/
noncomputable def crossAlgStripLeftGame (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).keyGen n
  let ((dStar, σ₁), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return S₁.verify pkRec.pqPK (domainTagBits alg₂ ctx₂ ++ dStar) σ₁

/-- **Cross-algorithm / cross-context right stripping game** (RFC 10073, Section 9.4): symmetric
to `crossAlgStripLeftGame` for `S₂`. -/
noncomputable def crossAlgStripRightGame (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).keyGen n
  let ((dStar, σ₂), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H (domainTagBits alg₁ ctx₁) hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return S₂.verify pkRec.tradPK (domainTagBits alg₂ ctx₂ ++ dStar) σ₂

/-- Cross-algorithm / cross-context non-separability for the left (`S₁`) component. -/
def CrossAlgNonSeparableLeft (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (crossAlgStripLeftGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Cross-algorithm / cross-context non-separability for the right (`S₂`) component. -/
def CrossAlgNonSeparableRight (alg₁ alg₂ : Algorithm) (ctx₁ ctx₂ : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (crossAlgStripRightGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- **Fresh-message left component extraction game:** given adaptive composite signing oracle
access, the adversary wins by outputting a fresh message `mStar ∉ queried` together with a valid
`S₁` signature on `framedRep tag H hk mStar` (without needing a valid `S₂` signature). -/
noncomputable def freshStripLeftGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₁), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !queried.contains mStar &&
    S₁.verify pkRec.pqPK (framedRep tag H pkRec.hashKey mStar) σ₁

/-- **Fresh-message right component extraction game:** symmetric to `freshStripLeftGame` for
`S₂`. -/
noncomputable def freshStripRightGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let (pk, sk) ← (compositeScheme S₁ S₂ H tag hH).keyGen n
  let ((mStar, σ₂), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
      ((compositeScheme S₁ S₂ H tag hH).signingOracle sk))
    (adversary n pk)).run []
  let pkRec := compositePKDecoder.decode pk
  return !queried.contains mStar &&
    S₂.verify pkRec.tradPK (framedRep tag H pkRec.hashKey mStar) σ₂

/-- Fresh-message component non-separability for `S₁`. -/
def FreshNonSeparableLeft
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (freshStripLeftGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Fresh-message component non-separability for `S₂`. -/
def FreshNonSeparableRight
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (freshStripRightGame S₁ S₂ H tag hH adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

end Games

/-! ### Explicit oracle-PPT reductions for non-separability -/

section Reductions

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- **Left anti-stripping reduction to `S₁.EUFCMA`:** simulates `S₂` locally via
`runLeftSim` and forwards the stripper's raw `(mStar, σ₁)` output directly as an `S₁`
forgery. -/
noncomputable def stripToLeftForger (S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let (out, _) ←
      runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return out

/-- **Right anti-stripping reduction to `S₂.EUFCMA`:** symmetric to `stripToLeftForger`. -/
noncomputable def stripToRightForger (S₁ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let (out, _) ←
      runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return out

/-- **Cross-algorithm left anti-stripping reduction:** simulates `S₂` under `tag₁` and prepends
`tag₂` to the adversary's output digest `dStar`. -/
noncomputable def crossAlgStripToLeftForger (S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag₁ tag₂ : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (dStar, σ₁) ← stripToLeftForger S₂ H tag₁ bound adversary n pk₁
    return (tag₂ ++ dStar, σ₁)

/-- **Cross-algorithm right anti-stripping reduction:** symmetric to `crossAlgStripToLeftForger`. -/
noncomputable def crossAlgStripToRightForger (S₁ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag₁ tag₂ : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (dStar, σ₂) ← stripToRightForger S₁ H tag₁ bound adversary n pk₂
    return (tag₂ ++ dStar, σ₂)

/-- **Fresh-message left extraction reduction:** simulates `S₂` locally and wraps the adversary's
output message `mStar` with `framedRep tag H hk`. -/
noncomputable def freshStripToLeftForger (S₂ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, σ₁), _) ←
      runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return (framedRep tag H hk mStar, σ₁)

/-- **Fresh-message right extraction reduction:** symmetric to `freshStripToLeftForger`. -/
noncomputable def freshStripToRightForger (S₁ : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (tag : List Bool) (bound : ℕ → ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, σ₂), _) ←
      runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    return (framedRep tag H hk mStar, σ₂)

/-- `stripToLeftForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_stripToLeftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (stripToLeftForger S₂ H tag bound adversary) := by
  have _ := S₂.keyGen_ppt
  have _ := isOraclePPTOn_runLeftSim S₂ H tag hH hbound hadversary
  realize_ppt [stripToLeftForger]

/-- `stripToRightForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_stripToRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (stripToRightForger S₁ H tag bound adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := isOraclePPTOn_runRightSim S₁ H tag hH hbound hadversary
  realize_ppt [stripToRightForger]

/-- `crossAlgStripToLeftForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_crossAlgStripToLeftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {tag₁ tag₂ : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits)
      (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary) := by
  have _ := isOraclePPT_stripToLeftForger S₂ H tag₁ hH hbound hadversary
  realize_ppt [crossAlgStripToLeftForger]

/-- `crossAlgStripToRightForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_crossAlgStripToRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {tag₁ tag₂ : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits)
      (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary) := by
  have _ := isOraclePPT_stripToRightForger S₁ H tag₁ hH hbound hadversary
  realize_ppt [crossAlgStripToRightForger]

/-- `freshStripToLeftForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_freshStripToLeftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (freshStripToLeftForger S₂ H tag bound adversary) := by
  have _ := S₂.keyGen_ppt
  have _ := isOraclePPTOn_runLeftSim S₂ H tag hH hbound hadversary
  realize_ppt [freshStripToLeftForger, framedRep]

/-- `freshStripToRightForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_freshStripToRightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (freshStripToRightForger S₁ H tag bound adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := isOraclePPTOn_runRightSim S₁ H tag hH hbound hadversary
  realize_ppt [freshStripToRightForger, framedRep]

/-! ### Positive non-separability bounds and asymptotic theorems -/

/-- Pointwise anti-stripping helper: when `tag` is composite-prefixed and `mStar` is not, `mStar`
cannot appear in `queried.map (framedRep tag H hk)`. -/
private theorem strip_pointwise_le (htag : isCompositePrefixedBits tag = true) (ver : Bool)
    {hk mStar : List Bool} {queried : List (List Bool)} :
    Game.succProbability (PMF.pure (!isCompositePrefixedBits mStar && ver)) ≤
      Game.succProbability (PMF.pure
        (!(queried.map (framedRep tag H hk)).contains mStar && ver)) := by
  cases hpre : isCompositePrefixedBits mStar
  · have hnot : (queried.map (framedRep tag H hk)).contains mStar = false :=
      Bool.eq_false_iff.mpr fun hmem => by
        obtain ⟨m, _, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
        exact Bool.false_ne_true
          (hpre.symm.trans (heq ▸ isCompositePrefixedBits_append_of_eq_true htag))
    rw [hnot]
  · simp [Game.succProbability]

/-- Pointwise cross-algorithm / cross-context helper using `domainTagBits_append_inj`. -/
private theorem crossAlg_pointwise_le {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (hne : (alg₁, ctx₁) ≠ (alg₂, ctx₂)) (ver : Bool)
    {hk dStar : List Bool} {queried : List (List Bool)} :
    Game.succProbability (PMF.pure ver) ≤
      Game.succProbability (PMF.pure
        (!(queried.map (framedRep (domainTagBits alg₁ ctx₁) H hk)).contains
          (domainTagBits alg₂ ctx₂ ++ dStar) && ver)) := by
  have hnot : (queried.map (framedRep (domainTagBits alg₁ ctx₁) H hk)).contains
      (domainTagBits alg₂ ctx₂ ++ dStar) = false :=
    Bool.eq_false_iff.mpr fun hmem => by
      obtain ⟨m, _, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
      obtain ⟨halg, hctx, _⟩ := domainTagBits_append_inj hc₁ hc₂ heq
      exact hne (Prod.ext halg hctx)
  simp only [hnot, Bool.not_false, Bool.true_and, le_rfl]

/-- Shared lifting of a pointwise inequality over the canonical composite-oracle trace to
`Game.succProbability`. -/
private theorem succProbability_trace_mono
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) {g₁ g₂ : ProbComp Bool}
    {p₁ p₂ : (List Bool × List Bool) → (List Bool × List Bool) → List Bool →
      ((List Bool × List Bool) × List (List Bool)) → Bool}
    (hg₁ : ProbComp.eval g₁ =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun tr => PMF.pure (p₁ k₁ k₂ hk tr))
    (hg₂ : ProbComp.eval g₂ =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun tr => PMF.pure (p₂ k₁ k₂ hk tr))
    (hp : ∀ k₁ k₂ hk tr,
      Game.succProbability (PMF.pure (p₁ k₁ k₂ hk tr)) ≤
        Game.succProbability (PMF.pure (p₂ k₁ k₂ hk tr))) :
    Game.succProbability (ProbComp.eval g₁) ≤ Game.succProbability (ProbComp.eval g₂) := by
  rw [hg₁, hg₂]
  exact Game.succProbability_bind_mono_on_support _ fun k₁ _ =>
    Game.succProbability_bind_mono_on_support _ fun k₂ _ =>
      Game.succProbability_bind_mono_on_support _ fun hk _ =>
        Game.succProbability_bind_mono_on_support _ fun tr _ => hp k₁ k₂ hk tr

/-- Shared lifting of a 2-term fresh-extraction bound over the canonical composite-oracle trace. -/
private theorem succProbability_fresh_bound
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) {g₁ g₂ : ProbComp Bool}
    {ver : (List Bool × List Bool) → (List Bool × List Bool) → List Bool →
      (List Bool × List Bool) → Bool}
    (hg₁ : ProbComp.eval g₁ =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨out, queried⟩ =>
                PMF.pure (!queried.contains out.1 && ver k₁ k₂ hk out))
    (hg₂ : ProbComp.eval g₂ =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨out, queried⟩ =>
                PMF.pure (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk out.1) &&
                  ver k₁ k₂ hk out)) :
    Game.succProbability (ProbComp.eval g₁) ≤
      Game.succProbability (ProbComp.eval g₂) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
  rw [hg₁, hg₂, eval_eufCollisionFinder S₁ S₂ H tag hH adversary n]
  exact Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
    Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
      Game.succProbability_bind_le_add_on_support _ fun hk _ =>
        Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, σ⟩, queried⟩ _ => by
          simpa only [Bool.and_true] using euf_pointwise_le H tag (ver k₁ k₂ hk (mStar, σ)) true
            (n := n) (hk := hk) (mStar := mStar) (sig := σ) (queried := queried)

/-- **Concrete left anti-stripping reduction:** whenever `tag` carries the RFC 10073 composite
prefix, winning `stripLeftGame` is tightly bounded (loss `1`) by `stripToLeftForger` winning
`S₁.eufCmaGame`. -/
theorem succProbability_stripLeftGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval (stripLeftGame S₁ S₂ H tag hH adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.eufCmaGame (stripToLeftForger S₂ H tag bound adversary) n)) :=
  succProbability_trace_mono S₁ S₂ H tag hH adversary n
    (by
      simp only [stripLeftGame, compositeScheme, compositeKeyGen, compositePKDecoder.decode_enc,
        ProbOracleComp.runState, StateT.run, BitString.eval_sampleList, pmf_norm])
    (eval_eufCmaGame_leftSim S₁ S₂ H tag hH adversary (fun _ out => out) n hbound)
    fun _ _ _ _ => strip_pointwise_le H tag htag _

/-- **Concrete right anti-stripping reduction:** symmetric to `succProbability_stripLeftGame_le`. -/
theorem succProbability_stripRightGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval (stripRightGame S₁ S₂ H tag hH adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₂.eufCmaGame (stripToRightForger S₁ H tag bound adversary) n)) :=
  succProbability_trace_mono S₁ S₂ H tag hH adversary n
    (by
      simp only [stripRightGame, compositeScheme, compositeKeyGen, compositePKDecoder.decode_enc,
        ProbOracleComp.runState, StateT.run, BitString.eval_sampleList, pmf_norm])
    (eval_eufCmaGame_rightSim S₁ S₂ H tag hH adversary (fun _ out => out) n hbound)
    fun _ _ _ _ => strip_pointwise_le H tag htag _

/-- **Weak non-separability for `S₁` (RFC 10073 §9.2.3):** prefixing the framed message with the
RFC 10073 domain prefix guarantees standalone anti-stripping whenever `S₁` is `EUFCMA`. -/
theorem weakNonSeparableLeft_of_eufCma
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true) (hS₁ : S₁.EUFCMA) :
    WeakNonSeparableLeft S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₁ := hS₁.negligible (stripToLeftForger S₂ H tag bound adversary)
    (isOraclePPT_stripToLeftForger S₂ H tag hH hboundPoly hadversary)
  negligible using fun n =>
    succProbability_stripLeftGame_le S₁ S₂ H tag hH htag adversary n (hbound n)

/-- **Weak non-separability for `S₂` (RFC 10073 §9.2.3):** symmetric to
`weakNonSeparableLeft_of_eufCma`. -/
theorem weakNonSeparableRight_of_eufCma
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (htag : isCompositePrefixedBits tag = true) (hS₂ : S₂.EUFCMA) :
    WeakNonSeparableRight S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₂ := hS₂.negligible (stripToRightForger S₁ H tag bound adversary)
    (isOraclePPT_stripToRightForger S₁ H tag hH hboundPoly hadversary)
  negligible using fun n =>
    succProbability_stripRightGame_le S₁ S₂ H tag hH htag adversary n (hbound n)

/-- Specialization of `weakNonSeparableLeft_of_eufCma` to any RFC 10073 algorithm and context. -/
theorem weakNonSeparableLeft_of_rfc10073 (alg : Algorithm) (ctx : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) :
    WeakNonSeparableLeft S₁ S₂ H (domainTagBits alg ctx) hH :=
  weakNonSeparableLeft_of_eufCma S₁ S₂ H (domainTagBits alg ctx) hH
    (isCompositePrefixedBits_domainTagBits alg ctx) hS₁

/-- Specialization of `weakNonSeparableRight_of_eufCma` to any RFC 10073 algorithm and context. -/
theorem weakNonSeparableRight_of_rfc10073 (alg : Algorithm) (ctx : List Byte)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) :
    WeakNonSeparableRight S₁ S₂ H (domainTagBits alg ctx) hH :=
  weakNonSeparableRight_of_eufCma S₁ S₂ H (domainTagBits alg ctx) hH
    (isCompositePrefixedBits_domainTagBits alg ctx) hS₂

/-- **Cross-algorithm / cross-context left non-separability (RFC 10073 §9.4):** for any distinct
valid pairs `(alg₁, ctx₁) ≠ (alg₂, ctx₂)`, a signature oracle under `(alg₁, ctx₁)` cannot help
forge an `S₁` signature under `(alg₂, ctx₂)` whenever `S₁` is `EUFCMA`. -/
theorem crossAlgNonSeparableLeft_of_eufCma {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (hne : (alg₁, ctx₁) ≠ (alg₂, ctx₂))
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) :
    CrossAlgNonSeparableLeft S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  set tag₁ := domainTagBits alg₁ ctx₁
  set tag₂ := domainTagBits alg₂ ctx₂
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₁ := hS₁.negligible (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary)
    (isOraclePPT_crossAlgStripToLeftForger S₂ H hH hboundPoly hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval
          (crossAlgStripLeftGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₁.eufCmaGame (crossAlgStripToLeftForger S₂ H tag₁ tag₂ bound adversary) n)) :=
    succProbability_trace_mono S₁ S₂ H tag₁ hH adversary n
      (p₁ := fun k₁ _ _ tr => S₁.verify k₁.1 (tag₂ ++ tr.1.1) tr.1.2)
      (p₂ := fun k₁ _ hk tr =>
        !(tr.2.map (framedRep tag₁ H hk)).contains (tag₂ ++ tr.1.1) &&
          S₁.verify k₁.1 (tag₂ ++ tr.1.1) tr.1.2)
      (by
        simp only [crossAlgStripLeftGame, compositeScheme, compositeKeyGen,
          compositePKDecoder.decode_enc, ProbOracleComp.runState, StateT.run,
          BitString.eval_sampleList, pmf_norm, tag₁, tag₂])
      (by
        unfold crossAlgStripToLeftForger stripToLeftForger
        simp only [bind_assoc, pure_bind]
        exact eval_eufCmaGame_leftSim S₁ S₂ H tag₁ hH adversary
          (fun _ out => (tag₂ ++ out.1, out.2)) n (hbound n))
      fun _ _ _ _ => crossAlg_pointwise_le H hc₁ hc₂ hne _
  negligible using hle

/-- **Cross-algorithm / cross-context right non-separability (RFC 10073 §9.4):** symmetric to
`crossAlgNonSeparableLeft_of_eufCma` for `S₂`. -/
theorem crossAlgNonSeparableRight_of_eufCma {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (hne : (alg₁, ctx₁) ≠ (alg₂, ctx₂))
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) :
    CrossAlgNonSeparableRight S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  set tag₁ := domainTagBits alg₁ ctx₁
  set tag₂ := domainTagBits alg₂ ctx₂
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₂ := hS₂.negligible (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary)
    (isOraclePPT_crossAlgStripToRightForger S₁ H hH hboundPoly hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval
          (crossAlgStripRightGame S₁ S₂ H alg₁ alg₂ ctx₁ ctx₂ hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₂.eufCmaGame (crossAlgStripToRightForger S₁ H tag₁ tag₂ bound adversary) n)) :=
    succProbability_trace_mono S₁ S₂ H tag₁ hH adversary n
      (p₁ := fun _ k₂ _ tr => S₂.verify k₂.1 (tag₂ ++ tr.1.1) tr.1.2)
      (p₂ := fun _ k₂ hk tr =>
        !(tr.2.map (framedRep tag₁ H hk)).contains (tag₂ ++ tr.1.1) &&
          S₂.verify k₂.1 (tag₂ ++ tr.1.1) tr.1.2)
      (by
        simp only [crossAlgStripRightGame, compositeScheme, compositeKeyGen,
          compositePKDecoder.decode_enc, ProbOracleComp.runState, StateT.run,
          BitString.eval_sampleList, pmf_norm, tag₁, tag₂])
      (by
        unfold crossAlgStripToRightForger stripToRightForger
        simp only [bind_assoc, pure_bind]
        exact eval_eufCmaGame_rightSim S₁ S₂ H tag₁ hH adversary
          (fun _ out => (tag₂ ++ out.1, out.2)) n (hbound n))
      fun _ _ _ _ => crossAlg_pointwise_le H hc₁ hc₂ hne _
  negligible using hle

/-- **Fresh-message left component extraction security:** under `S₁.EUFCMA` and
`CollisionResistant H`, no oracle-PPT adversary can extract a valid `S₁` signature on
`framedRep tag H hk mStar` for an unqueried `mStar`. -/
theorem freshNonSeparableLeft_of_eufCma_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) (hCR : CollisionResistant H) :
    FreshNonSeparableLeft S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₁ := hS₁.negligible (freshStripToLeftForger S₂ H tag bound adversary)
    (isOraclePPT_freshStripToLeftForger S₂ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval (freshStripLeftGame S₁ S₂ H tag hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₁.eufCmaGame (freshStripToLeftForger S₂ H tag bound adversary) n)) +
        Game.succProbability (ProbComp.eval
          (collisionGame H (fun _ _ => true)
            (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) :=
    succProbability_fresh_bound S₁ S₂ H tag hH adversary n
      (ver := fun k₁ _ hk out => S₁.verify k₁.1 (framedRep tag H hk out.1) out.2)
      (by
        simp only [freshStripLeftGame, compositeScheme, compositeKeyGen,
          compositePKDecoder.decode_enc, ProbOracleComp.runState, StateT.run,
          BitString.eval_sampleList, pmf_norm])
      (by
        unfold freshStripToLeftForger
        exact eval_eufCmaGame_leftSim S₁ S₂ H tag hH adversary
          (fun hk out => (framedRep tag H hk out.1, out.2)) n (hbound n))
  negligible using hle

/-- **Fresh-message right component extraction security:** symmetric to
`freshNonSeparableLeft_of_eufCma_crhf` for `S₂`. -/
theorem freshNonSeparableRight_of_eufCma_crhf
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) (hCR : CollisionResistant H) :
    FreshNonSeparableRight S₁ S₂ H tag hH := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have h₂ := hS₂.negligible (freshStripToRightForger S₁ H tag bound adversary)
    (isOraclePPT_freshStripToRightForger S₁ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  have hle (n : ℕ) :
      Game.succProbability (ProbComp.eval (freshStripRightGame S₁ S₂ H tag hH adversary n)) ≤
        Game.succProbability (ProbComp.eval
          (S₂.eufCmaGame (freshStripToRightForger S₁ H tag bound adversary) n)) +
        Game.succProbability (ProbComp.eval
          (collisionGame H (fun _ _ => true)
            (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) :=
    succProbability_fresh_bound S₁ S₂ H tag hH adversary n
      (ver := fun _ k₂ hk out => S₂.verify k₂.1 (framedRep tag H hk out.1) out.2)
      (by
        simp only [freshStripRightGame, compositeScheme, compositeKeyGen,
          compositePKDecoder.decode_enc, ProbOracleComp.runState, StateT.run,
          BitString.eval_sampleList, pmf_norm])
      (by
        unfold freshStripToRightForger
        exact eval_eufCmaGame_rightSim S₁ S₂ H tag hH adversary
          (fun hk out => (framedRep tag H hk out.1, out.2)) n (hbound n))
  negligible using hle

end Reductions

/-! ### Defensive Counterexample: Missing-Domain-Prefix Stripping Break (RFC 10073 §9.2.3) -/

section MissingPrefixCounterexample

/-- Identity "unframed" pre-hash passing raw messages directly to the component signers. -/
def rawMsgHash (_hk msg : List Bool) : List Bool := msg

/-- `rawMsgHash` is polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_rawMsgHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => rawMsgHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [rawMsgHash]

/-- **Unprefixed composite signature scheme (omitting the RFC 10073 domain prefix):** signs the
raw message `msg` directly under both `S₁` and `S₂` without `Prefix || Label || len(ctx) || ctx`. -/
noncomputable def unprefixedCompositeScheme (S₁ S₂ : WordSignatureScheme) : WordSignatureScheme :=
  compositeScheme S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash

/-- One-query stripping attacker targeting the left component when the composite domain prefix is
omitted: queries the composite signing oracle on `[]` (truncating the reply to `replyBound n`),
drops the right component signature, and outputs `([], σ₁)`. -/
def prefixOmissionLeftStripper (replyBound : ℕ → ℕ) : Forger := fun n _ => do
  let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
  return ([], (compositeSigDecoder.decode compSig).pqSig)

/-- One-query stripping attacker targeting the right component when the composite domain prefix is
omitted: queries the composite signing oracle on `[]` (truncating the reply to `replyBound n`),
drops the left component signature, and outputs `([], σ₂)`. -/
def prefixOmissionRightStripper (replyBound : ℕ → ℕ) : Forger := fun n _ => do
  let compSig ← List.take (replyBound n) <$> ProbOracleComp.query ((), ([] : List Bool))
  return ([], (compositeSigDecoder.decode compSig).tradSig)

/-- `prefixOmissionLeftStripper` is uniformly strict oracle-PPT whenever `replyBound` is
polynomial-time computable. -/
theorem isOraclePPT_prefixOmissionLeftStripper {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (prefixOmissionLeftStripper replyBound) := by
  realize_ppt [prefixOmissionLeftStripper]

/-- `prefixOmissionRightStripper` is uniformly strict oracle-PPT whenever `replyBound` is
polynomial-time computable. -/
theorem isOraclePPT_prefixOmissionRightStripper {replyBound : ℕ → ℕ}
    (hreply : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (prefixOmissionRightStripper replyBound) := by
  realize_ppt [prefixOmissionRightStripper]

/-- Shared probability-1 evaluation for missing-prefix stripping on either component. -/
private theorem succProbability_stripGame_unprefixed_eq_one (S₁ S₂ : WordSignatureScheme)
    (isLeft : Bool) {replyBound : ℕ → ℕ} (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (if isLeft then
        stripLeftGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
          (prefixOmissionLeftStripper replyBound) n
      else
        stripRightGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
          (prefixOmissionRightStripper replyBound) n)) = 1 := by
  have heval : ProbComp.eval
      (if isLeft then
        stripLeftGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
          (prefixOmissionLeftStripper replyBound) n
      else
        stripRightGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
          (prefixOmissionRightStripper replyBound) n) = PMF.pure true := by
    have hstep : ∀ (f : (List Bool × List Bool) → (List Bool × List Bool) → List Bool → List Bool →
        List Bool → Bool),
        (∀ k₁ ∈ (ProbComp.eval (S₁.keyGen n)).support,
          ∀ k₂ ∈ (ProbComp.eval (S₂.keyGen n)).support,
          ∀ hk ∈ (BitString.uniformList n).support,
          ∀ σ₁ ∈ (ProbComp.eval (S₁.sign k₁.2 [])).support,
          ∀ σ₂ ∈ (ProbComp.eval (S₂.sign k₂.2 [])).support,
            f k₁ k₂ hk σ₁ σ₂ = true) →
        ((ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
          (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
            (BitString.uniformList n).bind fun hk =>
              (ProbComp.eval (S₁.sign k₁.2 [])).bind fun σ₁ =>
                (ProbComp.eval (S₂.sign k₂.2 [])).bind fun σ₂ =>
                  PMF.pure (f k₁ k₂ hk σ₁ σ₂)) = PMF.pure true := fun f hf =>
      PMF.bind_eq_pure_of_forall_mem_support fun k₁ hk₁ =>
        PMF.bind_eq_pure_of_forall_mem_support fun k₂ hk₂ =>
          PMF.bind_eq_pure_of_forall_mem_support fun hk hhk =>
            PMF.bind_eq_pure_of_forall_mem_support fun σ₁ hσ₁ =>
              PMF.bind_eq_pure_of_forall_mem_support fun σ₂ hσ₂ => by
                rw [hf k₁ hk₁ k₂ hk₂ hk hhk σ₁ hσ₁ σ₂ hσ₂]
    have htake : ∀ {pk₁ sk₁ pk₂ sk₂ hk σ₁ σ₂},
        (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support →
        (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support →
        hk ∈ (BitString.uniformList n).support →
        σ₁ ∈ (ProbComp.eval (S₁.sign sk₁ [])).support →
        σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ [])).support →
        List.take (replyBound n) (encCompositeSig ⟨σ₁, σ₂⟩) = encCompositeSig ⟨σ₁, σ₂⟩ := by
      intro pk₁ sk₁ pk₂ sk₂ hk σ₁ σ₂ hk₁ hk₂ hhk hσ₁ hσ₂
      refine List.take_of_length_le
        (hreply _ (mem_support_compositeKeyGen_mk S₁ S₂ hk₁ hk₂ hhk) _
          (mem_support_compositeSign_mk S₁ S₂ rawMsgHash [] hσ₁ hσ₂))
    cases isLeft <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, stripLeftGame, stripRightGame,
        prefixOmissionLeftStripper, prefixOmissionRightStripper, compositeScheme, compositeKeyGen,
        OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
        OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
      simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, compositeSign_enc, compositePKDecoder.decode_enc,
        framedRep, rawMsgHash, List.nil_append, isCompositePrefixedBits_nil, Bool.not_false,
        Bool.true_and, ↓reduceIte, BitString.eval_sampleList, pmf_norm]
      refine hstep _ fun ⟨pk₁, sk₁⟩ hk₁ ⟨pk₂, sk₂⟩ hk₂ hk hhk σ₁ hσ₁ σ₂ hσ₂ => ?_
      rw [htake hk₁ hk₂ hhk hσ₁ hσ₂, compositeSigDecoder.decode_enc]
      first | exact S₁.verify_sign n pk₁ sk₁ hk₁ [] σ₁ hσ₁
            | exact S₂.verify_sign n pk₂ sk₂ hk₂ [] σ₂ hσ₂)
  rw [heval]
  simp [Game.succProbability]

/-- **Defensive missing-domain-prefix counterexample (left component):** omitting the RFC 10073
composite prefix (`tag = []`, `H = rawMsgHash`) allows `prefixOmissionLeftStripper` to strip a
composite signature into a valid standalone `S₁` signature with exact probability `1`, for every
pair of component schemes `S₁` and `S₂`. -/
theorem succProbability_stripLeftGame_unprefixed_eq_one (S₁ S₂ : WordSignatureScheme)
    {replyBound : ℕ → ℕ} (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (stripLeftGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
        (prefixOmissionLeftStripper replyBound) n)) = 1 :=
  succProbability_stripGame_unprefixed_eq_one S₁ S₂ true n hreply

/-- Shared asymptotic refutation of missing-prefix non-separability on either component. -/
private theorem not_weakNonSeparable_unprefixed (S₁ S₂ : WordSignatureScheme) (isLeft : Bool) :
    ¬ (if isLeft then
        WeakNonSeparableLeft S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
      else
        WeakNonSeparableRight S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash) := by
  intro hNS
  obtain ⟨bound, hboundPoly, hbound⟩ :=
    (unprefixedCompositeScheme S₁ S₂).toSignatureScheme.exists_sign_length_bound
  have hreplyPoly : ComputableInPolyTime (fun n => bound n 0) encUnary encUnary := by
    realize_ppt
  cases isLeft
  · have hneg := hNS.negligible_succProbability (prefixOmissionRightStripper (fun n => bound n 0))
      (isOraclePPT_prefixOmissionRightStripper hreplyPoly)
    have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
      negligible using fun n =>
        (succProbability_stripGame_unprefixed_eq_one S₁ S₂ false (replyBound := fun n => bound n 0)
          n (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
    exact not_negligible_const one_ne_zero hconst
  · have hneg := hNS.negligible_succProbability (prefixOmissionLeftStripper (fun n => bound n 0))
      (isOraclePPT_prefixOmissionLeftStripper hreplyPoly)
    have hconst : Negligible (fun _ => (1 : ℝ≥0)) := by
      negligible using fun n =>
        (succProbability_stripGame_unprefixed_eq_one S₁ S₂ true (replyBound := fun n => bound n 0)
          n (fun keys hk sig hs => hbound n keys hk [] sig hs)).ge
    exact not_negligible_const one_ne_zero hconst

/-- **Missing-domain-prefix breaks left non-separability unconditionally:** for *every* `S₁, S₂`
(even if both are `EUFCMA`/`SUFCMA`), omitting the composite domain prefix violates
`WeakNonSeparableLeft`. -/
theorem not_weakNonSeparableLeft_unprefixed (S₁ S₂ : WordSignatureScheme) :
    ¬ WeakNonSeparableLeft S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash :=
  not_weakNonSeparable_unprefixed S₁ S₂ true

/-- **Defensive missing-domain-prefix counterexample (right component):** symmetric probability-1
stripping attack targeting `S₂`. -/
theorem succProbability_stripRightGame_unprefixed_eq_one (S₁ S₂ : WordSignatureScheme)
    {replyBound : ℕ → ℕ} (n : ℕ)
    (hreply : ∀ keys ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).keyGen n)).support,
      ∀ sig, sig ∈ (ProbComp.eval ((unprefixedCompositeScheme S₁ S₂).sign keys.2 [])).support →
        sig.length ≤ replyBound n) :
    Game.succProbability (ProbComp.eval
      (stripRightGame S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash
        (prefixOmissionRightStripper replyBound) n)) = 1 :=
  succProbability_stripGame_unprefixed_eq_one S₁ S₂ false n hreply

/-- **Missing-domain-prefix breaks right non-separability unconditionally.** -/
theorem not_weakNonSeparableRight_unprefixed (S₁ S₂ : WordSignatureScheme) :
    ¬ WeakNonSeparableRight S₁ S₂ rawMsgHash [] computableInPolyTime_rawMsgHash :=
  not_weakNonSeparable_unprefixed S₁ S₂ false

end MissingPrefixCounterexample

end Cslib.Crypto.CompositeSig
