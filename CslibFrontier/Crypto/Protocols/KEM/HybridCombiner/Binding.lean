/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Primitives.ByteString.Sample
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# CFRG Hybrid KEM Binding Security and Cross-Instantiation Domain Separation

Formalizes KEM binding (`LEAK-BIND-K-PK`, and full two-key + `sameKey` `CDM23` Figure 5
`LEAK-BIND-K-CT`), the expanded-key vs. shared-seed model split, and cross-instantiation domain
separation ([ConnollyBarnesGrubbs2026], `7f5e2c605c22`, PR `#130` `f66e61012992`, §§6.1.4, 6.2.2,
6.4.2, 6.5.1), using a uniform-PPT keyed KDF (`H hk`, `CollisionResistant H`) in place of the
draft's unkeyed `KDF`. All binding theorems operate directly on byte-level combiner helpers; for
`CG`, `cgExpandedDecKDF_eq_decapsByteKDFInput` and `cgByteKEM_decaps_eq_eval_cgExpandedDecKDF`
provide the exact wire-format equivalence bridge to `Frameworks.cgByteKEM.decaps` (the `UG` and
`CK` wrappers `ugByteKEM`/`ckByteKEM` are not yet bridged here):
* **Expanded-key (standard model)**: UG reduces to `CollisionResistant H` via wire-level framing
  injectivity (`ugExpandedDecKDF_inj`); CG/CK reduce to `CollisionResistant H` + PQ binding via
  `encodeC2PRIBytes_injective`.
* **Shared-seed model split (PR `#130`, §6.4.2)**: UG holds in the **standard model** under
  `CollisionResistant H` alone for any fixed polytime `prg`; CG/CK model `PRG` as a programmable
  random oracle (`prgRandomOracle`), reducing to `CollisionResistant H`, seed-keyed PQ binding
  (`ByteKEMFamily.IsSeedKeyed`), and RO terms `(2 * Q₁ n + 1) / 2^(8 * seedLen n)` (K-CT) and
  `2 * Q₁ n / 2^(8 * seedLen n)` (K-PK).
* **Cross-instantiation domain separation (§6.5.1)**: lifts `Cslib.Language.IsSuffixFree` and
  `concreteHybridLabels_isSuffixFree` to multi-instance binding under `CollisionResistant H`.

## Main definitions
* `ByteKEMFamily`, `ByteNominalGroupFamily`, `ByteKEMFamily.IsSeedKeyed`, `LeakBindInput`,
  `LeakBindKCTClaim`, `leakBindKPKGame`, `leakBindKCTGame`, `ByteKEMFamily.LeakBindKPK`,
  `ByteKEMFamily.LeakBindKCT`, `keyedLeakBindKPKGame`, `keyedLeakBindKCTGame`,
  `sharedSeedPRGROMLeakBindKCTGame`, `sharedSeedPRGROMLeakBindKPKGame`, `crossInstanceBindGame`

## Main theorems
* `ugExpanded_leakBindKPK_of_collisionResistant`, `ugExpanded_leakBindKCT_of_collisionResistant`,
  `cgExpanded_leakBindKPK`, `cgExpanded_leakBindKCT`, `ckExpanded_leakBindKPK`,
  `ckExpanded_leakBindKCT`, `ugSharedSeed_leakBindKPK_of_collisionResistant`,
  `ugSharedSeed_leakBindKCT_of_collisionResistant`,
  `succProbability_sharedSeedPRGROMLeakBindKCTGame_le`,
  `succProbability_sharedSeedPRGROMLeakBindKPKGame_le`, `cgSharedSeed_prgROM_leakBindKCT`,
  `cgSharedSeed_prgROM_leakBindKPK`, `ckSharedSeed_prgROM_leakBindKCT`,
  `ckSharedSeed_prgROM_leakBindKPK`, `crossInstanceBind_of_collisionResistant`,
  `concreteHybridLabels_crossInstanceBind_of_cr`, `cgExpandedDecKDF_eq_decapsByteKDFInput`,
  `cgByteKEM_decaps_eq_eval_cgExpandedDecKDF`, `not_leakBindKPK_constKey`,
  `not_leakBindKCT_constKey`

## References
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation Mechanisms*
  (`draft-irtf-cfrg-hybrid-kems`)][ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2, 6.4.2, 6.5.1.
* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*
  (`draft-irtf-cfrg-concrete-hybrid-kems`)][ConnollyBarnes2026], §§3.2.1, 4, 6.
-/

@[expose] public section
namespace Cslib.Crypto.Protocols.KEM.HybridCombiner
open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal ENNReal
/-! ### Section 1: Encodings, Families, and Binding Games -/
/-- Byte-serialized expanded `HybridSecretKey`. -/
abbrev ByteHybridSK := HybridSecretKey (List Byte) (List Byte) (List Byte) (List Byte)
/-- Byte-level binding ciphertext-pair claim. -/
abbrev ByteBindClaim := BindKCTClaim (List Byte)
/-- Lazy random-oracle memoization cache over bit strings. -/
abbrev ROCache := List (List Bool × List Bool)
/-- Framed encoding of an optional byte string. -/
abbrev encOptBytes := encSilentOption encByteList
/-- Framed encoding of an optional byte-string pair. -/
abbrev encOptBytePair := encSilentOption (encProd encByteList encByteList)
/-- Framed encoding of `(1^n, bs)`. -/
abbrev encUnaryBytes := encProd encUnary encByteList
/-- Framed encoding of `(1^n, a, b)`. -/
abbrev encCallArg {A B : Type} (eA : A ↪ List Bool) (eB : B ↪ List Bool) :=
  encProd encUnary (encProd eA eB)
private abbrev encROCache := encMemoCache encBits encBits
private abbrev PolyDec {S : Type} (e : S ↪ List Bool)
    (d : ℕ → S → List Byte → Option (List Byte)) :=
  ComputableInPolyTime (fun p : ℕ × S × List Byte => d p.1 p.2.1 p.2.2)
    (encCallArg e encByteList) encOptBytes
/-- Framed encoding of `ByteBindClaim`. -/
enc_structure encBindClaim : BindKCTClaim (List Byte) where ct₁ : encByteList, ct₂ : encByteList
/-- `CDM23` Figure 5 `LEAK-BIND-K-CT` claim: `sameKey = true` (`SAMEKEY`) reuses `dk₁`, while
`sameKey = false` (`DIFFKEY`) uses independent `(dk₁, dk₂)`. -/
structure LeakBindKCTClaim (CT : Type) where
  /-- Key-reuse bit (`true` = `SAMEKEY`, `false` = `DIFFKEY`). -/ sameKey : Bool
  /-- First ciphertext. -/ ct₁ : CT
  /-- Second ciphertext. -/ ct₂ : CT
/-- Byte-level `LEAK-BIND-K-CT` claim. -/
abbrev ByteBindKCTClaim := LeakBindKCTClaim (List Byte)
/-- Framed encoding of `ByteBindKCTClaim`. -/
enc_structure encBindKCTClaim : LeakBindKCTClaim (List Byte) where
  sameKey : encBool, ct₁ : encByteList, ct₂ : encByteList
/-- Framed encoding of `ByteHybridSK`. -/
enc_structure encHybridSK : HybridSecretKey (List Byte) (List Byte) (List Byte) (List Byte) where
  skPQ : encByteList, skTrad : encByteList, pkPQ : encByteList, pkTrad : encByteList
/-- Two-key input `(1^n, ek₁, dk₁, ek₂, dk₂)` to `LEAK-BIND-K-PK` and `LEAK-BIND-K-CT`
(`CDM23` Figure 5; [ConnollyBarnesGrubbs2026], §6.4.2). -/
structure LeakBindInput (SK : Type) where
  /-- Security parameter. -/ secParam : ℕ
  /-- First public key. -/ ek₁ : List Byte
  /-- First secret key. -/ dk₁ : SK
  /-- Second public key. -/ ek₂ : List Byte
  /-- Second secret key. -/ dk₂ : SK
/-- Framed encoding of `LeakBindInput SK`. -/
enc_structure encLeakBindIn (SK : Type) (encSK : SK ↪ List Bool) : LeakBindInput SK where
  secParam : encUnary, ek₁ : encByteList, dk₁ : encSK, ek₂ : encByteList, dk₂ : encSK
/-- Framed encoding of a cross-instantiation binding claim `(sk₁, ct₁, sk₂, ct₂)`. -/
abbrev encCrossClaim {SK₁ SK₂ : Type} (e₁ : SK₁ ↪ List Bool) (e₂ : SK₂ ↪ List Bool) :=
  encProd e₁ (encProd encByteList (encProd e₂ encByteList))
/-- Keyed `LEAK-BIND-K-PK` adversary. -/
abbrev KeyedKPKAdv (SK : Type) := List Bool × LeakBindInput SK → ProbComp ByteBindClaim
/-- Keyed `LEAK-BIND-K-CT` adversary (`CDM23` Figure 5). -/
abbrev KeyedKCTAdv (SK : Type) := List Bool × LeakBindInput SK → ProbComp ByteBindKCTClaim
/-- Framed encoding of a keyed two-key binding adversary input. -/
abbrev encKeyedBindIn {SK : Type} (encSK : SK ↪ List Bool) :=
  encProd encBits (encLeakBindIn SK encSK)
private abbrev KCTArg (SK : Type) := ℕ × LeakBindInput SK × ByteBindKCTClaim
private abbrev KPKArg (SK : Type) := ℕ × LeakBindInput SK × ByteBindClaim
private theorem poly_splitBytes {α : Type} {eA : α ↪ List Bool} {a b : α → ℕ} {bs : α → List Byte}
    (ha : ComputableInPolyTime a eA encUnary) (hb : ComputableInPolyTime b eA encUnary)
    (hbs : ComputableInPolyTime bs eA encByteList) :
    ComputableInPolyTime (fun x => splitBytes (a x) (b x) (bs x)) eA encOptBytePair := by
  have heq : (fun x => splitBytes (a x) (b x) (bs x)) = fun x =>
      if (bs x).length = a x + b x then some ((bs x).take (a x), (bs x).drop (a x)) else none :=
    funext fun x => by simp [splitBytes]
  exact heq ▸ .ite_decide (.decide_eq' (.byteList_length' hbs) (by polytime))
    ((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.byteList_take' hbs ha).prod
      (ComputableInPolyTime.byteList_drop' hbs ha))) (.const none)
/-- Byte-serialized `ComponentKEM` family ([ConnollyBarnesGrubbs2026], §4.1). -/
structure ByteKEMFamily where
  /-- Component KEM. -/
  kem : ℕ → ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)
  /-- Byte sizes. -/ sizes : ℕ → ComponentKEM.ByteSizes
namespace ByteKEMFamily
/-- Every parameter `n` satisfies `ComponentKEM.ByteWellFormed`. -/
def WellFormed (F : ByteKEMFamily) : Prop := ∀ n, (F.kem n).ByteWellFormed (F.sizes n)
/-- Decapsulation outputs satisfy fixed `nCT` and `nSS` byte lengths. -/
def DecapsWellFormed (F : ByteKEMFamily) : Prop := ∀ n sk ct ss,
  (F.kem n).decaps sk ct = some ss → ct.length = (F.sizes n).nCT ∧ ss.length = (F.sizes n).nSS
/-- Every `WellFormed` byte KEM family is `DecapsWellFormed`. -/
theorem WellFormed.decapsWellFormed {F : ByteKEMFamily} (h : F.WellFormed) :
    F.DecapsWellFormed := fun n dk ct ss hd =>
  ⟨((h n).decaps_lengths dk ct ss hd).2.1, ((h n).decaps_lengths dk ct ss hd).2.2⟩
/-- Uniform strict polynomial-time efficiency for a `ByteKEMFamily` (omits `encaps`, which binding
reductions do not call). -/
structure Efficient (F : ByteKEMFamily) : Prop where
  /-- Seed len. -/ nSeed_poly : ComputableInPolyTime (fun n => (F.sizes n).nSeed) encUnary encUnary
  /-- CT len. -/ nCT_poly : ComputableInPolyTime (fun n => (F.sizes n).nCT) encUnary encUnary
  /-- Keygen. -/
  generateKeyPair_ppt : IsPPTOn encUnary encOptBytePair (fun n => (F.kem n).generateKeyPair)
  /-- Derive. -/ deriveKeyPair_poly :
    ComputableInPolyTime (fun ⟨n, s⟩ => (F.kem n).deriveKeyPair s) encUnaryBytes encOptBytePair
  /-- Decaps. -/ decaps_poly : ComputableInPolyTime
    (fun ⟨n, sk, ct⟩ => (F.kem n).decaps sk ct) (encCallArg encByteList encByteList) encOptBytes
/-- Seed-keyed law (`Ndk = Nseed`, [ConnollyBarnes2026], §3.2.1): `generateKeyPair` samples a
uniform `nSeed`-byte seed as `dk`, and decapsulation under derived `dk` agrees with the seed. -/
def IsSeedKeyed (F : ByteKEMFamily) : Prop :=
  (∀ n, ProbComp.eval (F.kem n).generateKeyPair =
    (ProbComp.eval (sampleBytes (F.sizes n).nSeed)).bind fun s =>
      PMF.pure (((F.kem n).deriveKeyPair s).map fun p => (p.1, s))) ∧
  (∀ n s ek dk ct, (F.kem n).deriveKeyPair s = some (ek, dk) →
    (F.kem n).decaps dk ct = (F.kem n).decaps s ct)
end ByteKEMFamily
/-- Byte-serialized `NominalGroup` family ([ConnollyBarnesGrubbs2026], §4.2). -/
structure ByteNominalGroupFamily where
  /-- Decoded element type. -/ Elem : ℕ → Type
  /-- Nominal group. -/
  group : (n : ℕ) → NominalGroup (Elem n) (List Byte) (List Byte) (List Byte) (List Byte)
  /-- Fixed byte sizes. -/ sizes : ℕ → NominalGroup.Sizes
namespace ByteNominalGroupFamily
/-- Every parameter `n` satisfies `NominalGroup.ByteWellFormed`. -/
def WellFormed (G : ByteNominalGroupFamily) : Prop := ∀ n, (G.group n).ByteWellFormed (G.sizes n)
/-- Uniform strict polynomial-time efficiency for a `ByteNominalGroupFamily`. -/
structure Efficient (G : ByteNominalGroupFamily) : Prop where
  /-- Seed len. -/ nSeed_poly : ComputableInPolyTime (fun n => (G.sizes n).nSeed) encUnary encUnary
  /-- Elem len. -/ nElem_poly : ComputableInPolyTime (fun n => (G.sizes n).nElem) encUnary encUnary
  /-- Scalar. -/ sampleScalar_ppt : IsPPTOn encUnary encByteList (fun n => (G.group n).sampleScalar)
  /-- PK. -/ publicKey_poly :
    ComputableInPolyTime (fun ⟨n, sk⟩ => (G.group n).publicKey sk) encUnaryBytes encByteList
  /-- Random scalar. -/ randomScalar_poly :
    ComputableInPolyTime (fun ⟨n, s⟩ => (G.group n).randomScalar s) encUnaryBytes encOptBytes
  /-- DH. -/ dhSharedSecret_poly : ComputableInPolyTime
    (fun ⟨n, e, sk⟩ => (G.group n).dhSharedSecret e sk)
    (encCallArg encByteList encByteList) encOptBytes
/-- Probabilistic byte key generation for `G` (`sampleScalar` + `publicKey`). -/
noncomputable def keyGen (G : ByteNominalGroupFamily) (n : ℕ) :
    ProbComp (Option (List Byte × List Byte)) :=
  (fun sk => some ((G.group n).publicKey sk, sk)) <$> (G.group n).sampleScalar
/-- Deterministic byte key derivation for `G` (`randomScalar` + `publicKey`). -/
def deriveKey (G : ByteNominalGroupFamily) (n : ℕ) (seed : List Byte) :
    Option (List Byte × List Byte) :=
  ((G.group n).randomScalar seed).map fun sk => ((G.group n).publicKey sk, sk)
private noncomputable def toKEM (G : ByteNominalGroupFamily) : ByteKEMFamily where
  kem n := ⟨G.keyGen n, G.deriveKey n, fun ek => do
      match (G.group n).randomScalar (← (G.group n).sampleSeed) with
      | none => return none
      | some skE => return ((G.group n).dhSharedSecret ek skE).map fun ssT =>
          ((G.group n).publicKey skE, ssT),
    fun skT ctT => (G.group n).dhSharedSecret ctT skT⟩
  sizes n := ⟨(G.sizes n).nSeed, (G.sizes n).nElem, 0, (G.sizes n).nElem, (G.sizes n).nSS⟩
private theorem WellFormed.toKEM {G : ByteNominalGroupFamily} (hG : G.WellFormed) :
    G.toKEM.DecapsWellFormed := fun n _ ct ss h =>
  let ⟨e, hd, hs⟩ := (G.group n).dhSharedSecret_eq_some_iff.mp h
  ⟨(hG n).length_of_deserializeElement_eq_some ct e hd,
    (hG n).length_of_elementToSharedSecret_eq_some _ ss hs⟩
private theorem Efficient.toKEM {G : ByteNominalGroupFamily} (hG : G.Efficient) :
    G.toKEM.Efficient := by
  have ⟨_, _, _⟩ := (⟨hG.sampleScalar_ppt, hG.publicKey_poly, hG.randomScalar_poly⟩ : _ ∧ _ ∧ _)
  exact ⟨hG.nSeed_poly, hG.nElem_poly,
    by realize_ppt [ByteNominalGroupFamily.toKEM, ByteNominalGroupFamily.keyGen],
    by polytime [ByteNominalGroupFamily.toKEM, ByteNominalGroupFamily.deriveKey],
    hG.dhSharedSecret_poly.comp (g := fun p : ℕ × List Byte × List Byte => (p.1, p.2.2, p.2.1))
      (by polytime)⟩
end ByteNominalGroupFamily
/-- Winning predicate for `LEAK-BIND-K-PK` ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2, 6.4.2). -/
def isLeakBindKPKWin {PK SK CT SS Seed : Type} [DecidableEq PK] [DecidableEq SS]
    (E : ComponentKEM PK SK CT SS Seed) (ek₁ ek₂ : PK) (dk₁ dk₂ : SK) (c : BindKCTClaim CT) :
    Bool := decide (ek₁ ≠ ek₂) &&
  ((E.decaps dk₁ c.ct₁).isSome && decide (E.decaps dk₁ c.ct₁ = E.decaps dk₂ c.ct₂))
/-- Winning predicate for `CDM23` Figure 5 `LEAK-BIND-K-CT` ([ConnollyBarnesGrubbs2026],
§§6.1.4, 6.2.2, 6.4.2): `sameKey = true` (`SAMEKEY`) checks `(dk₁, dk₁)`; `false` (`DIFFKEY`)
checks `(dk₁, dk₂)`. -/
def isLeakBindKCTWin {PK SK CT SS Seed : Type} [DecidableEq CT] [DecidableEq SS]
    (E : ComponentKEM PK SK CT SS Seed) (dk₁ dk₂ : SK) (c : LeakBindKCTClaim CT) : Bool :=
  decide (c.ct₁ ≠ c.ct₂) && ((E.decaps dk₁ c.ct₁).isSome &&
    decide (E.decaps dk₁ c.ct₁ = E.decaps (if c.sameKey then dk₁ else dk₂) c.ct₂))
/-- Two-key component KEM binding runner sampling two independent honest key pairs of `F`. -/
noncomputable def runTwoKeyBind {Claim : Type} (F : ByteKEMFamily)
    (win : List Byte → List Byte → List Byte → List Byte → Claim → Bool)
    (A : LeakBindInput (List Byte) → ProbComp Claim) (n : ℕ) : ProbComp Bool := do
  match ← (F.kem n).generateKeyPair, ← (F.kem n).generateKeyPair with
  | some (ek₁, dk₁), some (ek₂, dk₂) => return win ek₁ dk₁ ek₂ dk₂ (← A ⟨n, ek₁, dk₁, ek₂, dk₂⟩)
  | _, _ => return false
/-- Component `LEAK-BIND-K-PK` game ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.4.2). -/
noncomputable abbrev leakBindKPKGame (F : ByteKEMFamily)
    (A : LeakBindInput (List Byte) → ProbComp ByteBindClaim) (n : ℕ) : ProbComp Bool :=
  runTwoKeyBind F (fun ek₁ dk₁ ek₂ dk₂ => isLeakBindKPKWin (F.kem n) ek₁ ek₂ dk₁ dk₂) A n
/-- Component `LEAK-BIND-K-CT` game with two honest keys and adversary-chosen `sameKey`
([ConnollyBarnesGrubbs2026], §§6.1.4, 6.4.2; `CDM23` Figure 5). -/
noncomputable abbrev leakBindKCTGame (F : ByteKEMFamily)
    (A : LeakBindInput (List Byte) → ProbComp ByteBindKCTClaim) (n : ℕ) : ProbComp Bool :=
  runTwoKeyBind F (fun _ dk₁ _ dk₂ => isLeakBindKCTWin (F.kem n) dk₁ dk₂) A n
/-- **Asymptotic `LEAK-BIND-K-PK` security** ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2, 6.4.2). -/
def ByteKEMFamily.LeakBindKPK (F : ByteKEMFamily) : Prop :=
  ∀ A, IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindClaim A →
    Negligible fun n => Experiment.succProbability (leakBindKPKGame F A n)
/-- **Asymptotic `LEAK-BIND-K-CT` security** ([ConnollyBarnesGrubbs2026], §§6.1.4, 6.2.2, 6.4.2;
`CDM23` Figure 5). -/
def ByteKEMFamily.LeakBindKCT (F : ByteKEMFamily) : Prop :=
  ∀ A, IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindKCTClaim A →
    Negligible fun n => Experiment.succProbability (leakBindKCTGame F A n)
/-! ### Section 2: Unified Binding Engine and Expanded-Key Standard-Model Theorems -/
/-- Keyed-KDF binding win predicate: `side` holds and both KDF inputs collide under `H hk`. -/
def isKDFBindWin (H : List Bool → List Bool → List Bool) (hk : List Bool) (side : Bool)
    (b₁? b₂? : Option (List Byte)) : Bool :=
  side && (b₁?.isSome && decide (b₁?.map (H hk ∘ encByteList) = b₂?.map (H hk ∘ encByteList)))
/-- Universal keyed-KDF binding engine parameterized by a key+claim runner `run n hk`. -/
noncomputable def runBind {Cfg : Type} (run : ℕ → List Bool → ProbComp (Option Cfg))
    (side : Cfg → Bool) (dec₁ dec₂ : ℕ → Cfg → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  match ← run n hk with
  | some cfg => return isKDFBindWin H hk (side cfg) (dec₁ n cfg) (dec₂ n cfg) | none => return false
/-- Universal collision-finder reduction from `runBind` to `CollisionResistant H`. -/
noncomputable def bindToCR {Cfg : Type} (run : ℕ → List Bool → ProbComp (Option Cfg))
    (dec₁ dec₂ : ℕ → Cfg → Option (List Byte)) : CollisionFinder := fun n hk => do
  match ← run n hk with
  | some cfg => return ((dec₁ n cfg).elim [] encByteList, (dec₂ n cfg).elim [] encByteList)
  | none => return ([], [])
/-- Standard-model runner sampling `setup n` and invoking `A (hk, inp)`. -/
noncomputable def setupRun {In Claim : Type} (setup : ℕ → ProbComp (Option In))
    (A : List Bool × In → ProbComp Claim) (n : ℕ) (hk : List Bool) :
    ProbComp (Option (In × Claim)) := do
  match ← setup n with | some inp => return some (inp, ← A (hk, inp)) | none => return none
/-- Sample two independent keys as a `LeakBindInput SK`. -/
noncomputable def setupTwoKeys {SK : Type} (keyGen : ℕ → ProbComp (Option (List Byte × SK)))
    (n : ℕ) : ProbComp (Option (LeakBindInput SK)) := do
  let k₁? ← keyGen n
  let k₂? ← keyGen n
  return k₁?.bind fun (ek₁, sk₁) => k₂?.map fun (ek₂, sk₂) => ⟨n, ek₁, sk₁, ek₂, sk₂⟩
/-- Keyed-KDF `LEAK-BIND-K-PK` game. -/
noncomputable abbrev keyedLeakBindKPKGame {SK : Type}
    (keyGen : ℕ → ProbComp (Option (List Byte × SK)))
    (decKDF : ℕ → SK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : KeyedKPKAdv SK) (n : ℕ) : ProbComp Bool :=
  runBind (setupRun (setupTwoKeys keyGen) A) (fun ⟨i, _⟩ => decide (i.ek₁ ≠ i.ek₂))
    (fun n ⟨i, c⟩ => decKDF n i.dk₁ c.ct₁) (fun n ⟨i, c⟩ => decKDF n i.dk₂ c.ct₂) H n
/-- Keyed-KDF `LEAK-BIND-K-CT` game (`CDM23` Figure 5: two honest keys + `sameKey`). -/
noncomputable abbrev keyedLeakBindKCTGame {SK : Type}
    (keyGen : ℕ → ProbComp (Option (List Byte × SK)))
    (decKDF : ℕ → SK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : KeyedKCTAdv SK) (n : ℕ) : ProbComp Bool :=
  runBind (setupRun (setupTwoKeys keyGen) A) (fun ⟨_, c⟩ => decide (c.ct₁ ≠ c.ct₂))
    (fun n ⟨i, c⟩ => decKDF n i.dk₁ c.ct₁)
    (fun n ⟨i, c⟩ => decKDF n (if c.sameKey then i.dk₁ else i.dk₂) c.ct₂) H n
section BindEngine
variable {Cfg : Type} {encCfg : Cfg ↪ List Bool} {run : ℕ → List Bool → ProbComp (Option Cfg)}
  {side : Cfg → Bool} {dec₁ dec₂ : ℕ → Cfg → Option (List Byte)}
  {H : List Bool → List Bool → List Bool}
private theorem runBind_le_add (run : ℕ → List Bool → ProbComp (Option Cfg)) (side wPQ : Cfg → Bool)
    (dec₁ dec₂ : ℕ → Cfg → Option (List Byte)) {n : ℕ}
    (hsplit : ∀ hk cfg, some cfg ∈ (ProbComp.eval (run n hk)).support → side cfg = true →
      ∀ b₁ b₂, dec₁ n cfg = some b₁ → dec₂ n cfg = some b₂ → b₁ = b₂ → wPQ cfg = true) :
    (ProbComp.eval (runBind run side dec₁ dec₂ H n)) true ≤
      (ProbComp.eval (collisionGame H (fun _ _ => true) (bindToCR run dec₁ dec₂) n)) true +
      (ProbComp.eval (do
        let hk ← BitString.sampleList n
        return (← run n hk).elim false wPQ)) true := by
  simp only [runBind, collisionGame, bindToCR, pmf_norm]
  refine PMF.bind_apply_le_add_on_support _ true fun hk _ =>
    PMF.bind_apply_le_add_on_support _ true fun c? hc? => ?_
  cases c? with | none => simp | some cfg =>
  simp only [ProbComp.eval_pure, Option.elim_some]
  cases hwin : isKDFBindWin H hk (side cfg) (dec₁ n cfg) (dec₂ n cfg) with | false => simp | true =>
  simp only [isKDFBindWin, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hwin
  obtain ⟨hs, ⟨b₁, hb₁⟩, hmap⟩ := hwin
  obtain ⟨b₂, hb₂, hH⟩ := Option.map_eq_some_iff.mp (by simpa [hb₁] using hmap.symm)
  by_cases hbeq : b₁ = b₂
  · simp [hsplit hk cfg hc? hs b₁ b₂ hb₁ hb₂ hbeq]
  · simp [hb₁, hb₂, hH, hbeq]
private theorem succProbability_le_add_const {g g₁ g₂ : Game} {c : ℝ≥0}
    (h : g true ≤ g₁ true + g₂ true + (c : ℝ≥0∞)) :
    Game.succProbability g ≤ Game.succProbability g₁ + Game.succProbability g₂ + c := by
  ennreal_to_nnreal [Game.succProbability] using h
variable (hRun : IsPPT (encSilentOption encCfg) run)
  (hDec₁ : ComputableInPolyTime (fun p : ℕ × Cfg => dec₁ p.1 p.2)
    (encProd encUnary encCfg) encOptBytes)
  (hDec₂ : ComputableInPolyTime (fun p : ℕ × Cfg => dec₂ p.1 p.2)
    (encProd encUnary encCfg) encOptBytes)
include hRun hDec₁ hDec₂
/-- Uniform strict-PPT certificate for `bindToCR`. -/
theorem isPPT_bindToCR : IsPPT (encProd encBits encBits) (bindToCR run dec₁ dec₂) := by
  realize_ppt [bindToCR]
private theorem bind_of_cr_and_pq {pqGame : ℕ → ProbComp Bool} (hCR : CollisionResistant H)
    (hPQ : Negligible fun n => Experiment.succProbability (pqGame n))
    (hBound : ∀ n, (ProbComp.eval (runBind run side dec₁ dec₂ H n)) true ≤
      (ProbComp.eval (collisionGame H (fun _ _ => true) (bindToCR run dec₁ dec₂) n)) true +
      (ProbComp.eval (pqGame n)) true) :
    Negligible fun n => Experiment.succProbability (runBind run side dec₁ dec₂ H n) := by
  have _ := hCR.negligible _ (isPPT_bindToCR hRun hDec₁ hDec₂)
  negligible using fun n => by
    simpa only [add_zero] using succProbability_le_add_const (c := 0)
      (by simpa only [ENNReal.coe_zero, add_zero] using hBound n)
private theorem bind_of_cr (hCR : CollisionResistant H)
    (hInj : ∀ n hk cfg b₁ b₂, some cfg ∈ (ProbComp.eval (run n hk)).support →
      side cfg = true → dec₁ n cfg = some b₁ → dec₂ n cfg = some b₂ → b₁ ≠ b₂) :
    Negligible fun n => Experiment.succProbability (runBind run side dec₁ dec₂ H n) :=
  bind_of_cr_and_pq hRun hDec₁ hDec₂ (pqGame := fun _ => pure false) hCR
    (by simp [Experiment.succProbability, Game.succProbability]) fun n =>
    (runBind_le_add run side (fun _ => false) dec₁ dec₂ fun hk cfg hc hs b₁ b₂ h₁ h₂ heq =>
      absurd heq (hInj n hk cfg b₁ b₂ hc hs h₁ h₂)).trans <| by
      simp [ProbComp.eval_bind, PMF.bind_apply,
        show ∀ c? : Option Cfg, c?.elim false (fun _ => false) = false from
          fun c? => by cases c? <;> rfl]
end BindEngine
private theorem mem_support_setupTwoKeys {SK Claim : Type}
    {keyGen : ℕ → ProbComp (Option (List Byte × SK))}
    {A : List Bool × LeakBindInput SK → ProbComp Claim} {n : ℕ} {hk : List Bool}
    {inp : LeakBindInput SK} {c : Claim}
    (h : some (inp, c) ∈ (ProbComp.eval (setupRun (setupTwoKeys keyGen) A n hk)).support) :
    some (inp.ek₁, inp.dk₁) ∈ (ProbComp.eval (keyGen n)).support ∧
      some (inp.ek₂, inp.dk₂) ∈ (ProbComp.eval (keyGen n)).support := by
  supp_cases h [setupRun] with ⟨i?, hi?, hrest⟩
  cases i? with | none => simp at hrest | some _ =>
  supp_cases hrest with ⟨_, _, hres⟩
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hres)
  supp_cases hi? [setupTwoKeys] with ⟨_, hk₁, _, hk₂, hres'⟩
  obtain ⟨⟨_, _⟩, rfl, h2⟩ := Option.bind_eq_some_iff.mp hres'.symm
  obtain ⟨⟨_, _⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨hk₁, hk₂⟩
section KeyedCR
variable {SK : Type} {encSK : SK ↪ List Bool} {keyGen : ℕ → ProbComp (Option (List Byte × SK))}
  {decKDF : ℕ → SK → List Byte → Option (List Byte)} {H : List Bool → List Bool → List Bool}
  (hCR : CollisionResistant H)
  (hDec : ComputableInPolyTime (fun p : ℕ × SK × List Byte => decKDF p.1 p.2.1 p.2.2)
    (encCallArg encSK encByteList) encOptBytes)
  (hKG : IsPPTOn encUnary (encSilentOption (encProd encByteList encSK)) keyGen)
include hCR hKG hDec
private theorem keyedBindKPK_of_cr {A : KeyedKPKAdv SK}
    (hA : IsPPTOn (encKeyedBindIn encSK) encBindClaim A)
    (hInj : ∀ n ek₁ sk₁ ek₂ sk₂ ct₁ ct₂ b,
      some (ek₁, sk₁) ∈ (ProbComp.eval (keyGen n)).support →
      some (ek₂, sk₂) ∈ (ProbComp.eval (keyGen n)).support → ek₁ ≠ ek₂ →
      decKDF n sk₁ ct₁ = some b → decKDF n sk₂ ct₂ = some b → False) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKPKGame keyGen decKDF H A n) :=
  bind_of_cr (encCfg := encProd (encLeakBindIn SK encSK) encBindClaim)
    (by realize_ppt [setupRun, setupTwoKeys])
    (hDec.comp (g := fun p : KPKArg SK => (p.1, p.2.1.dk₁, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KPKArg SK => (p.1, p.2.1.dk₂, p.2.2.ct₂)) (by polytime))
    hCR fun n _ ⟨_, _⟩ b₁ _ hi hs hb₁ hb₂ heq =>
      let ⟨hk₁, hk₂⟩ := mem_support_setupTwoKeys hi
      hInj n _ _ _ _ _ _ b₁ hk₁ hk₂ (decide_eq_true_eq.mp hs) hb₁ (heq ▸ hb₂)
private theorem keyedBindKCT_of_cr {A : KeyedKCTAdv SK}
    (hA : IsPPTOn (encKeyedBindIn encSK) encBindKCTClaim A)
    (hInj : ∀ n ek₁ sk₁ ek₂ sk₂ ct₁ ct₂ b,
      some (ek₁, sk₁) ∈ (ProbComp.eval (keyGen n)).support →
      some (ek₂, sk₂) ∈ (ProbComp.eval (keyGen n)).support → ct₁ ≠ ct₂ →
      decKDF n sk₁ ct₁ = some b → decKDF n sk₂ ct₂ = some b → False) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKCTGame keyGen decKDF H A n) :=
  bind_of_cr (encCfg := encProd (encLeakBindIn SK encSK) encBindKCTClaim)
    (by realize_ppt [setupRun, setupTwoKeys])
    (hDec.comp (g := fun p : KCTArg SK => (p.1, p.2.1.dk₁, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KCTArg SK =>
      (p.1, if p.2.2.sameKey then p.2.1.dk₁ else p.2.1.dk₂, p.2.2.ct₂)) (by polytime))
    hCR fun n _ ⟨_, c⟩ b₁ _ hi hs hb₁ hb₂ heq => by
      obtain ⟨hk₁, hk₂⟩ := mem_support_setupTwoKeys hi
      cases hsk : c.sameKey <;> simp only [hsk, ↓reduceIte] at hb₂
      · exact hInj n _ _ _ _ _ _ b₁ hk₁ hk₂ (decide_eq_true_eq.mp hs) hb₁ (heq ▸ hb₂)
      · exact hInj n _ _ _ _ _ _ b₁ hk₁ hk₁ (decide_eq_true_eq.mp hs) hb₁ (heq ▸ hb₂)
end KeyedCR
/-! #### Wire Adapters and Standard-Model Expanded-Key `UG`, `CG`, `CK` Theorems -/
/-- Independent expanded-key generator combining `pq` with traditional key generator `keyGenT`. -/
noncomputable def expandedKeyGenPair (pq : ByteKEMFamily)
    (keyGenT : ℕ → ProbComp (Option (List Byte × List Byte))) (n : ℕ) :
    ProbComp (Option (List Byte × ByteHybridSK)) := do
  let p? ← (pq.kem n).generateKeyPair
  let t? ← keyGenT n
  return p?.bind fun (ekP, skP) => t?.map fun (ekT, skT) =>
    (encodeHybridPublicKeyBytes ⟨ekP, ekT⟩, ⟨skP, skT, ekP, ekT⟩)
/-- Wire-level hybrid KDF input extraction parameterized by combiner framing `combine`. -/
def wireDecKDF (pq : ByteKEMFamily) (nCTT : ℕ → ℕ)
    (decapsT : ℕ → List Byte → List Byte → Option (List Byte))
    (combine : ℕ → ByteHybridSK → List Byte × List Byte → List Byte → List Byte → List Byte)
    (n : ℕ) (sk : ByteHybridSK) (ctBytes : List Byte) : Option (List Byte) :=
  (splitBytes (pq.sizes n).nCT (nCTT n) ctBytes).bind fun ct =>
    ((pq.kem n).decaps sk.skPQ ct.1).bind fun ssP =>
      (decapsT n sk.skTrad ct.2).map fun ssT => combine n sk ct ssP ssT
/-- Wire-level UG expanded-key KDF input extraction (`encodeUniversalBytes`). -/
abbrev ugExpandedDecKDF (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (label : ℕ → List Byte) :=
  wireDecKDF pq (fun n => (grp.sizes n).nElem) (fun n sk ct => (grp.group n).dhSharedSecret ct sk)
    fun n sk ct ssP ssT => encodeUniversalBytes ⟨ssP, ssT, ct.1, ct.2, sk.pkPQ, sk.pkTrad, label n⟩
/-- Wire-level CG expanded-key KDF input extraction (`encodeC2PRIBytes`). -/
abbrev cgExpandedDecKDF (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (label : ℕ → List Byte) :=
  wireDecKDF pq (fun n => (grp.sizes n).nElem) (fun n sk ct => (grp.group n).dhSharedSecret ct sk)
    fun n sk ct ssP ssT => encodeC2PRIBytes ⟨ssP, ssT, ct.2, sk.pkTrad, label n⟩

/-- Exact wire-format equivalence between `cgExpandedDecKDF` and `Frameworks.cgDecapsKDFInput`
composed with `Framing.decodeHybridCiphertextBytes`. -/
theorem cgExpandedDecKDF_eq_decapsByteKDFInput (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (label : ℕ → List Byte) (n : ℕ) (sk : ByteHybridSK) (ctBytes : List Byte) :
    cgExpandedDecKDF pq grp label n sk ctBytes =
      (decodeHybridCiphertextBytes (pq.sizes n).nCT (grp.sizes n).nElem ctBytes).bind fun ct =>
        cgDecapsKDFInput (pq.kem n) (grp.group n) encodeC2PRIBytes (label n) sk ct := by
  simp only [cgExpandedDecKDF, wireDecKDF, decodeHybridCiphertextBytes]
  cases splitBytes (pq.sizes n).nCT (grp.sizes n).nElem ctBytes with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_some, cgDecapsKDFInput, ugDecapsKDFInput,
      prepareDecapsG]
    cases (pq.kem n).decaps sk.skPQ p.1 with
    | none => rfl
    | some ssP =>
      simp only [Option.bind_some]
      cases (grp.group n).dhSharedSecret p.2 sk.skTrad <;> rfl

/-- Exact bridge linking `Frameworks.cgByteKEM.decaps` to `cgExpandedDecKDF`: expanding the
shared-seed `dk` and evaluating `kdf` on `cgExpandedDecKDF` produces the exact same output as
`cgByteKEM.decaps`. -/
theorem cgByteKEM_decaps_eq_eval_cgExpandedDecKDF (pq : ByteKEMFamily)
    (grp : ByteNominalGroupFamily) (label : ℕ → List Byte) (nSeedH : ℕ)
    (prg kdf : List Byte → List Byte) (sampleSeed : ProbComp (List Byte))
    (n : ℕ) (dk ctBytes : List Byte) :
    (cgByteKEM (pq.kem n) (pq.sizes n) (grp.group n) (grp.sizes n) nSeedH prg kdf (label n)
        sampleSeed).decaps dk ctBytes =
      ((expandDecapsKeyG (pq.kem n) (grp.group n)
        (prgExpandSeedBytes nSeedH (pq.sizes n).nSeed (grp.sizes n).nSeed prg) dk).bind fun sk =>
          cgExpandedDecKDF pq grp label n sk ctBytes).map kdf := by
  rw [← evalPure_decapsByteOracle_cg (pq.kem n) (pq.sizes n) (grp.group n) (grp.sizes n) nSeedH
    prg kdf (label n) sampleSeed dk ctBytes, decapsByteOracle, evalPure_queryKDFOption]
  congr 1
  cases hExp : expandDecapsKeyG (pq.kem n) (grp.group n)
      (prgExpandSeedBytes nSeedH (pq.sizes n).nSeed (grp.sizes n).nSeed prg) dk with
  | none =>
    cases decodeHybridCiphertextBytes (pq.sizes n).nCT (grp.sizes n).nElem ctBytes <;>
      simp only [Option.bind_none, Option.bind_some]
  | some sk =>
    rw [Option.bind_some, cgExpandedDecKDF_eq_decapsByteKDFInput]
    cases decodeHybridCiphertextBytes (pq.sizes n).nCT (grp.sizes n).nElem ctBytes <;>
      simp only [Option.bind_none, Option.bind_some]
/-- Wire-level CK expanded-key KDF input extraction (`encodeC2PRIBytes`). -/
abbrev c2priExpandedDecKDF (pq T : ByteKEMFamily) (label : ℕ → List Byte) :=
  wireDecKDF pq (fun n => (T.sizes n).nCT) (fun n => (T.kem n).decaps) fun n sk ct ssP ssT =>
    encodeC2PRIBytes ⟨ssP, ssT, ct.2, sk.pkTrad, label n⟩
/-- Pair of PQ ciphertext byte slices extracted from a hybrid binding claim. -/
abbrev pqCTPair (pq T : ByteKEMFamily) (n : ℕ) (c : ByteBindClaim) : ByteBindClaim :=
  ⟨(splitBytes (pq.sizes n).nCT (T.sizes n).nCT c.ct₁).elim [] Prod.fst,
    (splitBytes (pq.sizes n).nCT (T.sizes n).nCT c.ct₂).elim [] Prod.fst⟩
/-- PQ ciphertext-binding claim extracted from a hybrid `LEAK-BIND-K-CT` claim. -/
abbrev pqKCTClaim (pq T : ByteKEMFamily) (n : ℕ) (c : ByteBindKCTClaim) : ByteBindKCTClaim :=
  ⟨c.sameKey, (splitBytes (pq.sizes n).nCT (T.sizes n).nCT c.ct₁).elim [] Prod.fst,
    (splitBytes (pq.sizes n).nCT (T.sizes n).nCT c.ct₂).elim [] Prod.fst⟩
private theorem poly_pqCT {α : Type} {eA : α ↪ List Bool} {pq T : ByteKEMFamily}
    (hPQ : pq.Efficient) (hT : T.Efficient) {n : α → ℕ} {ct : α → List Byte}
    (hn : ComputableInPolyTime n eA encUnary) (hct : ComputableInPolyTime ct eA encByteList) :
    ComputableInPolyTime
      (fun a => (splitBytes (pq.sizes (n a)).nCT (T.sizes (n a)).nCT (ct a)).elim [] Prod.fst)
      eA encByteList := by
  have h1 : ComputableInPolyTime (fun a => (pq.sizes (n a)).nCT) eA encUnary := hPQ.nCT_poly.comp hn
  have h2 : ComputableInPolyTime (fun a => (T.sizes (n a)).nCT) eA encUnary := hT.nCT_poly.comp hn
  exact (poly_splitBytes h1 h2 hct).optionElimWithInput (body := fun _ x => x.1) (.const [])
    (by polytime)
private theorem poly_pqCTPair {pq T : ByteKEMFamily} (hPQ : pq.Efficient) (hT : T.Efficient) :
    ComputableInPolyTime (fun p : ℕ × ByteBindClaim => pqCTPair pq T p.1 p.2)
      (encProd encUnary encBindClaim) encBindClaim := by
  have ⟨_, _⟩ := And.intro
    (poly_pqCT (eA := encProd encUnary encBindClaim) hPQ hT (n := Prod.fst)
      (ct := fun p => p.2.ct₁) (by polytime) (by polytime))
    (poly_pqCT (eA := encProd encUnary encBindClaim) hPQ hT (n := Prod.fst)
      (ct := fun p => p.2.ct₂) (by polytime) (by polytime))
  polytime [pqCTPair]
private theorem poly_pqKCTClaim {pq T : ByteKEMFamily} (hPQ : pq.Efficient) (hT : T.Efficient) :
    ComputableInPolyTime (fun p : ℕ × ByteBindKCTClaim => pqKCTClaim pq T p.1 p.2)
      (encProd encUnary encBindKCTClaim) encBindKCTClaim := by
  have ⟨_, _⟩ := And.intro
    (poly_pqCT (eA := encProd encUnary encBindKCTClaim) hPQ hT (n := Prod.fst)
      (ct := fun p => p.2.ct₁) (by polytime) (by polytime))
    (poly_pqCT (eA := encProd encUnary encBindKCTClaim) hPQ hT (n := Prod.fst)
      (ct := fun p => p.2.ct₂) (by polytime) (by polytime))
  polytime [pqKCTClaim]
section ExpandedKeyProofs
variable {pq T : ByteKEMFamily} {grp : ByteNominalGroupFamily}
  {H : List Bool → List Bool → List Bool} {label : ℕ → List Byte}
private theorem isPPTOn_expandedKeyGenPair (hPQ : pq.Efficient) (hT : T.Efficient) :
    IsPPTOn encUnary (encSilentOption (encProd encByteList encHybridSK))
      (expandedKeyGenPair pq fun n => (T.kem n).generateKeyPair) := by
  have ⟨_, _⟩ := (⟨hPQ.generateKeyPair_ppt, hT.generateKeyPair_ppt⟩ : _ ∧ _)
  realize_ppt [expandedKeyGenPair, encodeHybridPublicKeyBytes]
private theorem poly_wireDecKDF (hPQ : pq.Efficient) (hT : T.Efficient)
    {combine : ℕ → ByteHybridSK → List Byte × List Byte → List Byte → List Byte → List Byte}
    (hC : ComputableInPolyTime (fun p : (((ℕ × ByteHybridSK × List Byte) × List Byte × List Byte) ×
        List Byte) × List Byte => combine p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encCallArg encHybridSK encByteList)
        (encProd encByteList encByteList)) encByteList) encByteList) encByteList) :
    PolyDec encHybridSK
      (wireDecKDF pq (fun n => (T.sizes n).nCT) (fun n => (T.kem n).decaps) combine) := by
  have ⟨_, _⟩ := (⟨hPQ.nCT_poly, hT.nCT_poly⟩ : _ ∧ _)
  exact .optionBindWithInput (poly_splitBytes (by polytime) (by polytime) (by polytime)) <|
    .optionBindWithInput (hPQ.decaps_poly.comp (g := fun p : (ℕ × ByteHybridSK × List Byte) ×
      List Byte × List Byte => (p.1.1, p.1.2.1.skPQ, p.2.1)) (by polytime)) <|
    .optionMapWithInput (hT.decaps_poly.comp (g := fun p : ((ℕ × ByteHybridSK × List Byte) ×
      List Byte × List Byte) × List Byte => (p.1.1.1, p.1.1.2.1.skTrad, p.1.2.2)) (by polytime)) hC
private theorem poly_ugExpandedDecKDF (hPQ : pq.Efficient) (hGrp : grp.Efficient)
    (hL : ComputableInPolyTime label encUnary encByteList) :
    PolyDec encHybridSK (ugExpandedDecKDF pq grp label) :=
  poly_wireDecKDF hPQ hGrp.toKEM (by polytime [encodeUniversalBytes])
private theorem poly_c2priExpandedDecKDF (hPQ : pq.Efficient) (hT : T.Efficient)
    (hL : ComputableInPolyTime label encUnary encByteList) :
    PolyDec encHybridSK (c2priExpandedDecKDF pq T label) :=
  poly_wireDecKDF hPQ hT (by polytime [encodeC2PRIBytes])
/-- **Joint wire-level injectivity of `ugExpandedDecKDF`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ugExpandedDecKDF_inj (hPQWF : pq.DecapsWellFormed) (hGrpWF : grp.WellFormed) {n : ℕ}
    {sk₁ sk₂ : ByteHybridSK} {ct₁ ct₂ b : List Byte}
    (hb₁ : ugExpandedDecKDF pq grp label n sk₁ ct₁ = some b)
    (hb₂ : ugExpandedDecKDF pq grp label n sk₂ ct₂ = some b) :
    encodeHybridPublicKeyBytes sk₁.publicKey = encodeHybridPublicKeyBytes sk₂.publicKey ∧
      ct₁ = ct₂ := by
  simp only [ugExpandedDecKDF, wireDecKDF, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hb₁ hb₂
  obtain ⟨⟨c₁, hc₁, s₁, hp₁, t₁, ht₁, rfl⟩, ⟨c₂, hc₂, s₂, hp₂, t₂, ht₂, heq⟩⟩ := And.intro hb₁ hb₂
  have ⟨⟨hcP₁, hsP₁⟩, ⟨hcP₂, hsP₂⟩⟩ := And.intro (hPQWF n _ _ _ hp₁) (hPQWF n _ _ _ hp₂)
  have ⟨⟨hcT₁, hsT₁⟩, ⟨hcT₂, hsT₂⟩⟩ :=
    And.intro (hGrpWF.toKEM n _ _ _ ht₁) (hGrpWF.toKEM n _ _ _ ht₂)
  have heq' : ((s₁ ++ t₁) ++ (c₁.1 ++ c₁.2)) ++ ((sk₁.pkPQ ++ sk₁.pkTrad) ++ label n) =
      ((s₂ ++ t₂) ++ (c₂.1 ++ c₂.2)) ++ ((sk₂.pkPQ ++ sk₂.pkTrad) ++ label n) := by
    simpa only [encodeUniversalBytes, List.append_assoc] using heq.symm
  have ⟨hpre, hpkLab⟩ := List.append_inj heq' (by simp [hsP₁, hsP₂, hsT₁, hsT₂, hcP₁, hcP₂,
    hcT₁, hcT₂])
  have hct := (List.append_inj hpre (by simp [hsP₁, hsP₂, hsT₁, hsT₂])).2
  exact ⟨List.append_cancel_right hpkLab, (splitBytes_eq_some_iff.mp hc₁).2.2.symm.trans <|
    hct.trans (splitBytes_eq_some_iff.mp hc₂).2.2⟩
private theorem mem_support_expandedKeyGenPair_ek {n : ℕ}
    {keyGenT : ℕ → ProbComp (Option (List Byte × List Byte))} {ek : List Byte} {sk : ByteHybridSK}
    (h : some (ek, sk) ∈ (ProbComp.eval (expandedKeyGenPair pq keyGenT n)).support) :
    ek = encodeHybridPublicKeyBytes sk.publicKey := by
  supp_cases h [expandedKeyGenPair] with ⟨_, _, _, _, hres⟩
  obtain ⟨⟨_, _⟩, rfl, h2⟩ := Option.bind_eq_some_iff.mp hres.symm
  obtain ⟨⟨_, _⟩, rfl, hpair⟩ := Option.map_eq_some_iff.mp h2
  exact (Prod.mk.inj hpair).1.symm.trans (congrArg (fun x => encodeHybridPublicKeyBytes x.publicKey)
    (Prod.mk.inj hpair).2)
private noncomputable def expandedC2PRIToPQ {Claim : Type} (T : ByteKEMFamily)
    (proj : ℕ → Claim → Claim) (bot : Claim)
    (A : List Bool × LeakBindInput ByteHybridSK → ProbComp Claim) :
    LeakBindInput (List Byte) → ProbComp Claim := fun i => do
  let hk ← BitString.sampleList i.secParam
  match ← (T.kem i.secParam).generateKeyPair, ← (T.kem i.secParam).generateKeyPair with
  | some (ekT₁, skT₁), some (ekT₂, skT₂) => return proj i.secParam (← A (hk, ⟨i.secParam,
      encodeHybridPublicKeyBytes ⟨i.ek₁, ekT₁⟩, ⟨i.dk₁, skT₁, i.ek₁, ekT₁⟩,
      encodeHybridPublicKeyBytes ⟨i.ek₂, ekT₂⟩, ⟨i.dk₂, skT₂, i.ek₂, ekT₂⟩⟩))
  | _, _ => return bot
private theorem isPPTOn_expandedC2PRIToPQ {Claim : Type} {encC : Claim ↪ List Bool}
    (hT : T.Efficient) {proj : ℕ → Claim → Claim} {bot : Claim}
    (hProj : ComputableInPolyTime (fun p : ℕ × Claim => proj p.1 p.2) (encProd encUnary encC) encC)
    {A : List Bool × LeakBindInput ByteHybridSK → ProbComp Claim}
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encC A) :
    IsPPTOn (encLeakBindIn (List Byte) encByteList) encC (expandedC2PRIToPQ T proj bot A) := by
  have _ := hT.generateKeyPair_ppt
  realize_ppt [expandedC2PRIToPQ, encodeHybridPublicKeyBytes]
private theorem expandedTwoKey_le {Claim : Type} {n : ℕ}
    {A : List Bool × LeakBindInput ByteHybridSK → ProbComp Claim} {proj : ℕ → Claim → Claim}
    {bot : Claim} {w : List Byte → List Byte → List Byte → List Byte → Claim → Bool} :
    (ProbComp.eval (do
      let hk ← BitString.sampleList n
      return (← setupRun (setupTwoKeys (expandedKeyGenPair pq fun n => (T.kem n).generateKeyPair))
        A n hk).elim false fun p =>
          w p.1.dk₁.pkPQ p.1.dk₁.skPQ p.1.dk₂.pkPQ p.1.dk₂.skPQ (proj n p.2))) true ≤
    (ProbComp.eval (runTwoKeyBind pq w (expandedC2PRIToPQ T proj bot A) n)) true := by
  simp only [runTwoKeyBind, setupRun, setupTwoKeys, expandedKeyGenPair, expandedC2PRIToPQ,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  pmf_hoist (ProbComp.eval (pq.kem n).generateKeyPair)
  let M {α} {μ : PMF α} {f g} := @PMF.bind_apply_mono_on_support α Bool μ f g true
  refine M fun p1 _ => M fun p2 _ => ?_
  cases p1 with | none => simp [PMF.bind_const] | some _ =>
  cases p2 with | none => simp [PMF.bind_const] | some _ =>
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
  exact M fun _ _ => M fun t1 _ => M fun t2 _ => by cases t1 <;> cases t2 <;> simp
private theorem wireC2PRI_split {n : ℕ} (hPQWF : pq.DecapsWellFormed) (hTWF : T.DecapsWellFormed)
    {sk₁ sk₂ : ByteHybridSK} {ct₁ ct₂ b : List Byte}
    (hb₁ : c2priExpandedDecKDF pq T label n sk₁ ct₁ = some b)
    (hb₂ : c2priExpandedDecKDF pq T label n sk₂ ct₂ = some b) : sk₁.pkTrad = sk₂.pkTrad ∧
      ∃ c₁ c₂ ssP, splitBytes (pq.sizes n).nCT (T.sizes n).nCT ct₁ = some c₁ ∧
        splitBytes (pq.sizes n).nCT (T.sizes n).nCT ct₂ = some c₂ ∧ c₁.2 = c₂.2 ∧
        (pq.kem n).decaps sk₁.skPQ c₁.1 = some ssP ∧
        (pq.kem n).decaps sk₂.skPQ c₂.1 = some ssP := by
  simp only [c2priExpandedDecKDF, wireDecKDF, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hb₁ hb₂
  obtain ⟨⟨c₁, hc₁, ssP₁, hp₁, _, ht₁, rfl⟩, ⟨c₂, hc₂, _, hp₂, _, ht₂, heq⟩⟩ := And.intro hb₁ hb₂
  have hinp := encodeC2PRIBytes_injective (inp₁ := ⟨ssP₁, _, c₁.2, sk₁.pkTrad, label n⟩)
    (inp₂ := ⟨_, _, c₂.2, sk₂.pkTrad, label n⟩) rfl
    ((hPQWF n _ _ _ hp₁).2.trans (hPQWF n _ _ _ hp₂).2.symm)
    ((hTWF n _ _ _ ht₁).2.trans (hTWF n _ _ _ ht₂).2.symm)
    ((hTWF n _ _ _ ht₁).1.trans (hTWF n _ _ _ ht₂).1.symm) heq.symm
  exact ⟨congrArg C2PRIInput.pkTrad hinp, c₁, c₂, ssP₁, hc₁, hc₂, congrArg C2PRIInput.ctTrad hinp,
    hp₁, hp₂.trans (congrArg some (congrArg C2PRIInput.ssPQ hinp).symm)⟩
private theorem c2pri_eq_implies_pq_kpk {n : ℕ} (hPQWF : pq.DecapsWellFormed)
    (hTWF : T.DecapsWellFormed) {ek₁ ek₂ : List Byte} {sk₁ sk₂ : ByteHybridSK}
    {claim : ByteBindClaim} (he₁ : ek₁ = encodeHybridPublicKeyBytes sk₁.publicKey)
    (he₂ : ek₂ = encodeHybridPublicKeyBytes sk₂.publicKey) (hne : ek₁ ≠ ek₂) {b : List Byte}
    (hb₁ : c2priExpandedDecKDF pq T label n sk₁ claim.ct₁ = some b)
    (hb₂ : c2priExpandedDecKDF pq T label n sk₂ claim.ct₂ = some b) :
    isLeakBindKPKWin (pq.kem n) sk₁.pkPQ sk₂.pkPQ sk₁.skPQ sk₂.skPQ
      (pqCTPair pq T n claim) = true := by
  obtain ⟨hpkT, _, _, ssP, hc₁, hc₂, _, hp₁, hp₂⟩ := wireC2PRI_split hPQWF hTWF hb₁ hb₂
  simp only [isLeakBindKPKWin, Bool.and_eq_true, decide_eq_true_eq, hc₁, hc₂, Option.elim_some,
    hp₁, hp₂, Option.isSome_some, and_self, and_true]
  exact fun h => hne (he₁.trans ((congrArg₂ (· ++ ·) h hpkT).trans he₂.symm))
private theorem c2pri_eq_implies_pq_kct {n : ℕ} (hPQWF : pq.DecapsWellFormed)
    (hTWF : T.DecapsWellFormed) {sk₁ sk₂ : ByteHybridSK} {claim : ByteBindKCTClaim}
    (hne : claim.ct₁ ≠ claim.ct₂) {b : List Byte}
    (hb₁ : c2priExpandedDecKDF pq T label n sk₁ claim.ct₁ = some b)
    (hb₂ : c2priExpandedDecKDF pq T label n (if claim.sameKey then sk₁ else sk₂) claim.ct₂ =
      some b) : isLeakBindKCTWin (pq.kem n) sk₁.skPQ sk₂.skPQ (pqKCTClaim pq T n claim) = true := by
  obtain ⟨_, _, c₂, ssP, hc₁, hc₂, hctT, hp₁, hp₂⟩ := wireC2PRI_split hPQWF hTWF hb₁ hb₂
  have hp₂' : (pq.kem n).decaps (if claim.sameKey then sk₁.skPQ else sk₂.skPQ) c₂.1 = some ssP := by
    cases hsk : claim.sameKey <;> simpa [hsk] using hp₂
  simp only [isLeakBindKCTWin, Bool.and_eq_true, decide_eq_true_eq, hc₁, hc₂, Option.elim_some,
    hp₁, hp₂', Option.isSome_some, and_self, and_true]
  exact fun h => hne <| (splitBytes_eq_some_iff.mp hc₁).2.2.symm.trans <|
    (congrArg₂ (· ++ ·) h hctT).trans (splitBytes_eq_some_iff.mp hc₂).2.2
section ExpandedTheorems
variable (hCR : CollisionResistant H) (hPQE : pq.Efficient)
  (hLabel : ComputableInPolyTime label encUnary encByteList)
include hCR hPQE hLabel
/-- **Standard-model expanded-key UG `LEAK-BIND-K-PK`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ugExpanded_leakBindKPK_of_collisionResistant (hPQWF : pq.DecapsWellFormed)
    (hGrpWF : grp.WellFormed) (hGrpE : grp.Efficient) (A : KeyedKPKAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encBindClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKPKGame (expandedKeyGenPair pq grp.keyGen)
        (ugExpandedDecKDF pq grp label) H A n) :=
  keyedBindKPK_of_cr hCR (poly_ugExpandedDecKDF hPQE hGrpE hLabel)
    (isPPTOn_expandedKeyGenPair hPQE hGrpE.toKEM) hA fun _ _ _ _ _ _ _ _ hk₁ hk₂ hne hb₁ hb₂ =>
    hne ((mem_support_expandedKeyGenPair_ek hk₁).trans <|
      (ugExpandedDecKDF_inj hPQWF hGrpWF hb₁ hb₂).1.trans
        (mem_support_expandedKeyGenPair_ek hk₂).symm)
/-- **Standard-model expanded-key UG `LEAK-BIND-K-CT`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ugExpanded_leakBindKCT_of_collisionResistant (hPQWF : pq.DecapsWellFormed)
    (hGrpWF : grp.WellFormed) (hGrpE : grp.Efficient) (A : KeyedKCTAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encBindKCTClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKCTGame (expandedKeyGenPair pq grp.keyGen)
        (ugExpandedDecKDF pq grp label) H A n) :=
  keyedBindKCT_of_cr hCR (poly_ugExpandedDecKDF hPQE hGrpE hLabel)
    (isPPTOn_expandedKeyGenPair hPQE hGrpE.toKEM) hA fun _ _ _ _ _ _ _ _ _ _ hne hb₁ hb₂ =>
    hne (ugExpandedDecKDF_inj hPQWF hGrpWF hb₁ hb₂).2
/-- **Standard-model expanded-key CK `LEAK-BIND-K-PK`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ckExpanded_leakBindKPK (hPQWF : pq.DecapsWellFormed) (hPQBind : pq.LeakBindKPK)
    (hTWF : T.DecapsWellFormed) (hTE : T.Efficient) (A : KeyedKPKAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encBindClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKPKGame
      (expandedKeyGenPair pq fun n => (T.kem n).generateKeyPair)
      (c2priExpandedDecKDF pq T label) H A n) := by
  have ⟨_, hDec⟩ := And.intro (isPPTOn_expandedKeyGenPair hPQE hTE)
    (poly_c2priExpandedDecKDF hPQE hTE hLabel)
  refine bind_of_cr_and_pq (encCfg := encProd (encLeakBindIn ByteHybridSK encHybridSK) encBindClaim)
    (by realize_ppt [setupRun, setupTwoKeys])
    (hDec.comp (g := fun p : KPKArg ByteHybridSK => (p.1, p.2.1.dk₁, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KPKArg ByteHybridSK => (p.1, p.2.1.dk₂, p.2.2.ct₂)) (by polytime)) hCR
    (hPQBind _ (isPPTOn_expandedC2PRIToPQ hTE (bot := ⟨[], []⟩) (poly_pqCTPair hPQE hTE) hA))
    fun n => by
      refine (runBind_le_add _ _ (fun p => isLeakBindKPKWin (pq.kem n) p.1.dk₁.pkPQ p.1.dk₂.pkPQ
        p.1.dk₁.skPQ p.1.dk₂.skPQ (pqCTPair pq T n p.2)) _ _ fun _ ⟨_, _⟩ hi hs _ _ h₁ h₂ e =>
          let ⟨hk₁, hk₂⟩ := mem_support_setupTwoKeys hi
          c2pri_eq_implies_pq_kpk hPQWF hTWF (mem_support_expandedKeyGenPair_ek hk₁)
            (mem_support_expandedKeyGenPair_ek hk₂) (decide_eq_true_eq.mp hs) h₁ (e ▸ h₂)).trans ?_
      exact add_le_add le_rfl (expandedTwoKey_le (pq := pq) (T := T) (n := n) (A := A)
        (proj := pqCTPair pq T) (bot := ⟨[], []⟩)
        (w := fun e₁ d₁ e₂ d₂ => isLeakBindKPKWin (pq.kem n) e₁ e₂ d₁ d₂))
/-- **Standard-model expanded-key CK `LEAK-BIND-K-CT`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem ckExpanded_leakBindKCT (hPQWF : pq.DecapsWellFormed) (hPQBind : pq.LeakBindKCT)
    (hTWF : T.DecapsWellFormed) (hTE : T.Efficient) (A : KeyedKCTAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encBindKCTClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKCTGame
      (expandedKeyGenPair pq fun n => (T.kem n).generateKeyPair)
      (c2priExpandedDecKDF pq T label) H A n) := by
  have ⟨_, hDec⟩ := And.intro (isPPTOn_expandedKeyGenPair hPQE hTE)
    (poly_c2priExpandedDecKDF hPQE hTE hLabel)
  refine bind_of_cr_and_pq
    (encCfg := encProd (encLeakBindIn ByteHybridSK encHybridSK) encBindKCTClaim)
    (by realize_ppt [setupRun, setupTwoKeys])
    (hDec.comp (g := fun p : KCTArg ByteHybridSK => (p.1, p.2.1.dk₁, p.2.2.ct₁)) (by polytime))
    (hDec.comp (g := fun p : KCTArg ByteHybridSK =>
      (p.1, if p.2.2.sameKey then p.2.1.dk₁ else p.2.1.dk₂, p.2.2.ct₂)) (by polytime)) hCR
    (hPQBind _ (isPPTOn_expandedC2PRIToPQ hTE (bot := ⟨false, [], []⟩) (poly_pqKCTClaim hPQE hTE)
      hA)) fun n => by
      refine (runBind_le_add _ _ (fun p => isLeakBindKCTWin (pq.kem n) p.1.dk₁.skPQ
        p.1.dk₂.skPQ (pqKCTClaim pq T n p.2)) _ _ fun _ ⟨_, _⟩ _ hs _ _ h₁ h₂ heq =>
        c2pri_eq_implies_pq_kct hPQWF hTWF (decide_eq_true_eq.mp hs) h₁ (heq ▸ h₂)).trans ?_
      exact add_le_add le_rfl (expandedTwoKey_le (pq := pq) (T := T) (n := n) (A := A)
        (proj := pqKCTClaim pq T) (bot := ⟨false, [], []⟩)
        (w := fun _ d₁ _ d₂ => isLeakBindKCTWin (pq.kem n) d₁ d₂))
/-- **Standard-model expanded-key CG `LEAK-BIND-K-PK`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem cgExpanded_leakBindKPK (hPQWF : pq.DecapsWellFormed) (hPQBind : pq.LeakBindKPK)
    (hGrpWF : grp.WellFormed) (hGrpE : grp.Efficient) (A : KeyedKPKAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encBindClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKPKGame (expandedKeyGenPair pq grp.keyGen)
        (cgExpandedDecKDF pq grp label) H A n) :=
  ckExpanded_leakBindKPK hCR hPQE hLabel hPQWF hPQBind hGrpWF.toKEM hGrpE.toKEM A hA
/-- **Standard-model expanded-key CG `LEAK-BIND-K-CT`** ([ConnollyBarnesGrubbs2026], §6.4.2). -/
theorem cgExpanded_leakBindKCT (hPQWF : pq.DecapsWellFormed) (hPQBind : pq.LeakBindKCT)
    (hGrpWF : grp.WellFormed) (hGrpE : grp.Efficient) (A : KeyedKCTAdv ByteHybridSK)
    (hA : IsPPTOn (encKeyedBindIn encHybridSK) encBindKCTClaim A) : Negligible fun n =>
      Experiment.succProbability (keyedLeakBindKCTGame (expandedKeyGenPair pq grp.keyGen)
        (cgExpandedDecKDF pq grp label) H A n) :=
  ckExpanded_leakBindKCT hCR hPQE hLabel hPQWF hPQBind hGrpWF.toKEM hGrpE.toKEM A hA
end ExpandedTheorems
/-! ### Section 3: Shared-Seed Format — Explicit Model Split (PR `#130`, Section 6.4.2) -/
/-- Decode expanded `PRG` output bits `(sP ‖ sT)` into `(ek, sk)` (`expandDecapsKeyG/K`). -/
def expandFromPRGBits (pq : ByteKEMFamily) (nSeedT : ℕ → ℕ)
    (deriveT : ℕ → List Byte → Option (List Byte × List Byte)) (n : ℕ) (prgBits : List Bool) :
    Option (List Byte × ByteHybridSK) :=
  (splitBytes (pq.sizes n).nSeed (nSeedT n) (Decoder.byteList.decode prgBits)).bind fun p =>
    ((pq.kem n).deriveKeyPair p.1).bind fun pqk =>
      (deriveT n p.2).map fun tk =>
        (encodeHybridPublicKeyBytes ⟨pqk.1, tk.1⟩, ⟨pqk.2, tk.2, pqk.1, tk.1⟩)
private theorem poly_expandFromPRGBits (hPQ : pq.Efficient) (hT : T.Efficient) :
    ComputableInPolyTime (fun p : ℕ × List Bool => expandFromPRGBits pq (fun n => (T.sizes n).nSeed)
        (fun n => (T.kem n).deriveKeyPair) p.1 p.2)
      (encProd encUnary encBits) (encSilentOption (encProd encByteList encHybridSK)) := by
  have ⟨_, _, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly, Decoder.byteList.computableInPolyTime⟩ :
    _ ∧ _ ∧ _)
  exact .optionBindWithInput (poly_splitBytes (by polytime) (by polytime) (by polytime)) <|
    .optionBindWithInput (hPQ.deriveKeyPair_poly.comp (g := fun p : (ℕ × List Bool) ×
      List Byte × List Byte => (p.1.1, p.2.1)) (by polytime)) <|
    .optionMapWithInput (hT.deriveKeyPair_poly.comp (g := fun p : ((ℕ × List Bool) ×
      List Byte × List Byte) × List Byte × List Byte => (p.1.1.1, p.1.2.2)) (by polytime))
      (by polytime [encodeHybridPublicKeyBytes])
/-! #### 3A. Shared-Seed `UG` in the Standard Model (Fixed `PRG`, `CollisionResistant H` Alone) -/
/-- Shared-seed UG key generator sampling a `seedLen n`-byte seed and expanding it via `prg`. -/
noncomputable def ugSharedSeedKeyGen (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (prg : ℕ → List Byte → List Byte) (seedLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (Option (List Byte × List Byte)) := do
  let seed ← sampleBytes (seedLen n)
  return (expandFromPRGBits pq (fun n => (grp.sizes n).nSeed) grp.deriveKey n
    (encByteList (prg n seed))).map fun p => (p.1, seed)
/-- Shared-seed UG KDF input extraction re-expanding `seed` on decapsulation. -/
noncomputable def ugSharedSeedDecKDF (pq : ByteKEMFamily) (grp : ByteNominalGroupFamily)
    (prg : ℕ → List Byte → List Byte) (label : ℕ → List Byte) (n : ℕ) (seed ct : List Byte) :
    Option (List Byte) :=
  (expandFromPRGBits pq (fun n => (grp.sizes n).nSeed) grp.deriveKey n
    (encByteList (prg n seed))).bind fun p => ugExpandedDecKDF pq grp label n p.2 ct
section SharedSeedUG
variable {prg : ℕ → List Byte → List Byte} {seedLen : ℕ → ℕ} (hPQE : pq.Efficient)
  (hGrpE : grp.Efficient)
  (hPRG : ComputableInPolyTime (fun p : ℕ × List Byte => prg p.1 p.2) encUnaryBytes encByteList)
include hPQE hGrpE hPRG
private theorem isPPTOn_ugSharedSeedKeyGen (hS : ComputableInPolyTime seedLen encUnary encUnary) :
    IsPPTOn encUnary encOptBytePair (ugSharedSeedKeyGen pq grp prg seedLen) := by
  have _ := (poly_expandFromPRGBits hPQE hGrpE.toKEM).comp
    (g := fun p : ℕ × List Byte => (p.1, encByteList (prg p.1 p.2))) (by polytime)
  realize_ppt [ugSharedSeedKeyGen]
private theorem poly_ugSharedSeedDecKDF (hLabel : ComputableInPolyTime label encUnary encByteList) :
    PolyDec encByteList (ugSharedSeedDecKDF pq grp prg label) :=
  .optionBindWithInput (encB := encProd encByteList encHybridSK)
    ((poly_expandFromPRGBits hPQE hGrpE.toKEM).comp
      (g := fun p : ℕ × List Byte × List Byte => (p.1, encByteList (prg p.1 p.2.1))) (by polytime))
    ((poly_ugExpandedDecKDF hPQE hGrpE hLabel).comp (g := fun p : (ℕ × List Byte × List Byte) ×
      List Byte × ByteHybridSK => (p.1.1, p.2.2, p.1.2.2)) (by polytime))
variable (hCR : CollisionResistant H) (hGrpWF : grp.WellFormed)
  (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
  (hLabel : ComputableInPolyTime label encUnary encByteList)
include hCR hGrpWF hSeed hLabel
/-- **Standard-model shared-seed UG `LEAK-BIND-K-PK`** (PR `#130`, §6.4.2; any polytime `prg`). -/
theorem ugSharedSeed_leakBindKPK_of_collisionResistant (hPQWF : pq.DecapsWellFormed)
    (A : KeyedKPKAdv (List Byte)) (hA : IsPPTOn (encKeyedBindIn encByteList) encBindClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKPKGame
      (ugSharedSeedKeyGen pq grp prg seedLen) (ugSharedSeedDecKDF pq grp prg label) H A n) := by
  refine keyedBindKPK_of_cr hCR (poly_ugSharedSeedDecKDF hPQE hGrpE hPRG hLabel)
    (isPPTOn_ugSharedSeedKeyGen hPQE hGrpE hPRG hSeed) hA
    fun n _ _ _ _ _ _ _ hk₁ hk₂ hne hb₁ hb₂ => ?_
  have hex {ek s ct b}
      (h : some (ek, s) ∈ (ProbComp.eval (ugSharedSeedKeyGen pq grp prg seedLen n)).support)
      (hb : ugSharedSeedDecKDF pq grp prg label n s ct = some b) : ∃ sk,
        ek = encodeHybridPublicKeyBytes sk.publicKey ∧
        ugExpandedDecKDF pq grp label n sk ct = some b := by
    supp_cases h [ugSharedSeedKeyGen] with ⟨_, _, hmap⟩
    obtain ⟨⟨_, _⟩, hE, hpair⟩ := Option.map_eq_some_iff.mp hmap.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    simp only [ugSharedSeedDecKDF, hE, Option.bind_some] at hb
    simp only [expandFromPRGBits, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨_, _, _, _, _, _, hmk⟩ := hE
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    exact ⟨_, rfl, hb⟩
  obtain ⟨⟨_, he₁, hd₁⟩, ⟨_, he₂, hd₂⟩⟩ := And.intro (hex hk₁ hb₁) (hex hk₂ hb₂)
  exact hne (he₁.trans <| (ugExpandedDecKDF_inj hPQWF hGrpWF hd₁ hd₂).1.trans he₂.symm)
/-- **Standard-model shared-seed UG `LEAK-BIND-K-CT`** (PR `#130`, §6.4.2; any polytime `prg`). -/
theorem ugSharedSeed_leakBindKCT_of_collisionResistant (hPQWF : pq.DecapsWellFormed)
    (A : KeyedKCTAdv (List Byte)) (hA : IsPPTOn (encKeyedBindIn encByteList) encBindKCTClaim A) :
    Negligible fun n => Experiment.succProbability (keyedLeakBindKCTGame
      (ugSharedSeedKeyGen pq grp prg seedLen) (ugSharedSeedDecKDF pq grp prg label) H A n) :=
  keyedBindKCT_of_cr hCR (poly_ugSharedSeedDecKDF hPQE hGrpE hPRG hLabel)
    (isPPTOn_ugSharedSeedKeyGen hPQE hGrpE hPRG hSeed) hA fun _ _ _ _ _ _ _ _ _ _ hne hb₁ hb₂ =>
      hne (ugExpandedDecKDF_inj hPQWF hGrpWF (Option.bind_eq_some_iff.mp hb₁).choose_spec.2
        (Option.bind_eq_some_iff.mp hb₂).choose_spec.2).2
end SharedSeedUG
end ExpandedKeyProofs
/-! #### 3B. Shared-Seed `CG` and `CK` in the Programmable `PRG` Random Oracle Model -/
/-- Lazy programmable `PRG` RO mapping `(8 * seedLen)`-bit seeds to `(8 * outLen)` bits. -/
noncomputable def prgRandomOracle (seedLen outLen : ℕ) (query : List Bool) (cache : ROCache) :
    ProbComp (List Bool × ROCache) := cachedSamplerOracle (fun q => q.length == 8 * seedLen)
  (BitString.sampleList (8 * outLen)) query cache
/-- Two-stage programmable-`PRG`-ROM adversary (PR `#130`, §6.4.2). -/
structure SharedSeedROMAdv (In Out : Type) where
  /-- Stage 1. -/ phase1 : ℕ → List Bool → FunctionOracleComp Unit (List Bool)
  /-- Stage 2. -/ phase2 : List Bool → In → FunctionOracleComp Unit Out
namespace SharedSeedROMAdv
/-- Both stages are uniform strict oracle-PPT. -/
structure IsPPT {In Out : Type} (encIn : In ↪ List Bool) (encOut : Out ↪ List Bool)
    (A : SharedSeedROMAdv In Out) : Prop where
  /-- Stage 1 PPT. -/ phase1_ppt : IsOraclePPT encBits A.phase1
  /-- Stage 2 PPT. -/ phase2_ppt :
    IsOraclePPTOn (encProd encBits encIn) encOut (fun ⟨st, x⟩ => A.phase2 st x)
/-- Stage 1 makes at most `Q₁ n` queries to the `PRG` random oracle. -/
def IsPreQueryBounded {In Out : Type} (A : SharedSeedROMAdv In Out) (Q₁ : ℕ → ℕ) : Prop :=
  ∀ n hk, hk.length = n → (A.phase1 n hk).IsQueryBounded (Q₁ n)
/-- Every uniform strict oracle-PPT `SharedSeedROMAdv` admits a polynomial pre-keygen bound. -/
theorem IsPPT.exists_preQueryBound {In Out : Type} {encIn : In ↪ List Bool}
    {encOut : Out ↪ List Bool} {A : SharedSeedROMAdv In Out} (hA : A.IsPPT encIn encOut) :
    ∃ Q₁ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ A.IsPreQueryBounded Q₁ :=
  let ⟨Q, _, hpoly, hq⟩ := hA.phase1_ppt.exists_computable_queryBound
  ⟨fun n => Q (2 * n), hpoly.comp (by fun_prop), fun n hk hlen => by
    simpa [hlen, two_mul] using (hq n hk).1⟩
end SharedSeedROMAdv
/-- Stage-2 input for shared-seed ROM `LEAK-BIND-K-PK` and `LEAK-BIND-K-CT`. -/
abbrev ROMBindIn := List Bool × LeakBindInput (List Byte)
section ROMDefs
variable (pq : ByteKEMFamily) (nSeedT : ℕ → ℕ)
  (deriveT : ℕ → List Byte → Option (List Byte × List Byte)) (seedLen : ℕ → ℕ)
/-- Request handler for `prgRandomOracle` at security parameter `n`. -/
noncomputable abbrev prgRO (n : ℕ) : Unit × List Bool → ROCache → ProbComp (List Bool × ROCache) :=
  fun req => prgRandomOracle (seedLen n) ((pq.sizes n).nSeed + nSeedT n) req.2
/-- Run an oracle computation against `prgRO pq nSeedT seedLen n` starting from cache `c`. -/
noncomputable abbrev runPRG {α : Type} (p : FunctionOracleComp Unit α) (n : ℕ) (c : ROCache) :
    ProbComp (α × ROCache) := (p.runState (prgRO pq nSeedT seedLen n)).run c
/-- Draw one shared-seed hybrid key through `prgRandomOracle`. -/
noncomputable def romSampleKey (n : ℕ) (c : ROCache) :
    ProbComp (Option (List Byte × ByteHybridSK × List Byte) × ROCache) := do
  let seed ← sampleBytes (seedLen n)
  let (bits, c') ← prgRO pq nSeedT seedLen n ((), encByteList seed) c
  return ((expandFromPRGBits pq nSeedT deriveT n bits).map fun (ek, sk) => (ek, sk, seed), c')
/-- Two-key programmable-`PRG`-ROM runner feeding into `runBind`. -/
noncomputable def romRun {Out : Type} (A : SharedSeedROMAdv ROMBindIn Out) (n : ℕ)
    (hk : List Bool) :
    ProbComp (Option (((ByteHybridSK × ByteHybridSK) × LeakBindInput (List Byte)) × Out)) := do
  let (st, c₁) ← runPRG pq nSeedT seedLen (A.phase1 n hk) n []
  let (k₁?, c₂) ← romSampleKey pq nSeedT deriveT seedLen n c₁
  let (k₂?, c₃) ← romSampleKey pq nSeedT deriveT seedLen n c₂
  match k₁?, k₂? with
  | some (ek₁, sk₁, s₁), some (ek₂, sk₂, s₂) =>
    let inp : LeakBindInput (List Byte) := ⟨n, ek₁, s₁, ek₂, s₂⟩
    return some (((sk₁, sk₂), inp), (← runPRG pq nSeedT seedLen (A.phase2 st (hk, inp)) n c₃).1)
  | _, _ => return none
/-- Shared-seed `LEAK-BIND-K-CT` game in the **programmable `PRG` ROM** (PR `#130`, §6.4.2;
`CDM23` Figure 5: two honest keys + adversary-chosen `sameKey`). -/
noncomputable abbrev sharedSeedPRGROMLeakBindKCTGame
    (decKDF : ℕ → ByteHybridSK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim)
    (n : ℕ) : ProbComp Bool :=
  runBind (romRun pq nSeedT deriveT seedLen A) (fun ⟨_, c⟩ => decide (c.ct₁ ≠ c.ct₂))
    (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => decKDF n sk₁ c.ct₁)
    (fun n ⟨⟨⟨sk₁, sk₂⟩, _⟩, c⟩ => decKDF n (if c.sameKey then sk₁ else sk₂) c.ct₂) H n
/-- Shared-seed `LEAK-BIND-K-PK` game in the **programmable `PRG` ROM** (PR `#130`, §6.4.2). -/
noncomputable abbrev sharedSeedPRGROMLeakBindKPKGame
    (decKDF : ℕ → ByteHybridSK → List Byte → Option (List Byte))
    (H : List Bool → List Bool → List Bool) (A : SharedSeedROMAdv ROMBindIn ByteBindClaim)
    (n : ℕ) : ProbComp Bool :=
  runBind (romRun pq nSeedT deriveT seedLen A) (fun ⟨⟨_, inp⟩, _⟩ => decide (inp.ek₁ ≠ inp.ek₂))
    (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => decKDF n sk₁ c.ct₁)
    (fun n ⟨⟨⟨_, sk₂⟩, _⟩, c⟩ => decKDF n sk₂ c.ct₂) H n
/-- Shared programmable-`PRG`-ROM reduction template to `pq` two-key binding. -/
noncomputable def sharedSeedROMToPQ {Out : Type} (T : ByteKEMFamily) (proj : ℕ → Out → Out)
    (bot : Out) (A : SharedSeedROMAdv ROMBindIn Out) :
    LeakBindInput (List Byte) → ProbComp Out := fun inp => do
  let n := inp.secParam
  let hk ← BitString.sampleList n
  let (st, c₁) ← runPRG pq (fun n => (T.sizes n).nSeed) seedLen (A.phase1 n hk) n []
  let seed₁ ← sampleBytes (seedLen n)
  let seed₂ ← sampleBytes (seedLen n)
  let sT₁ ← sampleBytes (T.sizes n).nSeed
  let sT₂ ← sampleBytes (T.sizes n).nSeed
  match (T.kem n).deriveKeyPair sT₁, (T.kem n).deriveKeyPair sT₂ with
  | some (ekT₁, _), some (ekT₂, _) =>
    return proj n (← runPRG pq (fun n => (T.sizes n).nSeed) seedLen (A.phase2 st (hk, ⟨n,
      encodeHybridPublicKeyBytes ⟨inp.ek₁, ekT₁⟩, seed₁, encodeHybridPublicKeyBytes ⟨inp.ek₂, ekT₂⟩,
      seed₂⟩)) n ((encByteList seed₂, encByteList (inp.dk₂ ++ sT₂)) ::
      (encByteList seed₁, encByteList (inp.dk₁ ++ sT₁)) :: c₁)).1
  | _, _ => return bot
/-- Explicit programmable-`PRG`-ROM reduction to `pq.LeakBindKCT`. -/
noncomputable abbrev sharedSeedROMKCTToPQ (T : ByteKEMFamily)
    (A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim) :=
  sharedSeedROMToPQ pq seedLen T (pqKCTClaim pq T) ⟨false, [], []⟩ A
/-- Explicit programmable-`PRG`-ROM reduction to `pq.LeakBindKPK`. -/
noncomputable abbrev sharedSeedROMKPKToPQ (T : ByteKEMFamily)
    (A : SharedSeedROMAdv ROMBindIn ByteBindClaim) :=
  sharedSeedROMToPQ pq seedLen T (pqCTPair pq T) ⟨[], []⟩ A
end ROMDefs
section SharedSeedROMProofs
variable {pq T : ByteKEMFamily} {grp : ByteNominalGroupFamily} {seedLen Q₁ : ℕ → ℕ}
  {H : List Bool → List Bool → List Bool} {label : ℕ → List Byte}
section ROMPPT
variable (hPQ : pq.Efficient) (hT : T.Efficient)
  (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
include hPQ hT hSeed
private theorem isPPT_prgRO {α : Type} {eA : α ↪ List Bool} {sec : α → ℕ} {q : α → List Bool}
    {c : α → ROCache} (hs : ComputableInPolyTime sec eA encUnary)
    (hq : ComputableInPolyTime q eA encBits) (hc : ComputableInPolyTime c eA encROCache) :
    IsPPTOn eA (encProd encBits encROCache) (fun a => prgRandomOracle (seedLen (sec a))
      ((pq.sizes (sec a)).nSeed + (T.sizes (sec a)).nSeed) (q a) (c a)) := by
  have ⟨_, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly⟩ : _ ∧ _)
  exact isPPTOn_cachedSamplerOracle (valid := fun a x => x.length == 8 * seedLen (sec a))
    (sampleReply := fun a => BitString.sampleList (8 * ((pq.sizes (sec a)).nSeed +
      (T.sizes (sec a)).nSeed))) (by polytime) (by realize_ppt) hq hc
private theorem isPPT_p1 {p1 : ℕ → List Bool → FunctionOracleComp Unit (List Bool)}
    (hp1 : IsOraclePPT encBits p1) : IsPPTOn (encProd encUnary encBits) (encProd encBits encROCache)
      (fun p : ℕ × List Bool =>
        runPRG pq (fun n => (T.sizes n).nSeed) seedLen (p1 p.1 p.2) p.1 []) := by
  have ⟨_, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly⟩ : _ ∧ _)
  exact isPPTOn_runState_cachedSamplerOracle (input := encProd encUnary encBits)
    (program := fun p : ℕ × List Bool => p1 p.1 p.2) (prepare := id)
    (valid := fun p : ℕ × List Bool => fun q => q.length == 8 * seedLen p.1)
    (sampleReply := fun p : ℕ × List Bool => BitString.sampleList (8 * ((pq.sizes p.1).nSeed +
      (T.sizes p.1).nSeed))) hp1 (by polytime) (by polytime) (by realize_ppt)
private theorem isPPT_p2 {In Out : Type} {encIn : In ↪ List Bool} {encOut : Out ↪ List Bool}
    {p2 : List Bool → In → FunctionOracleComp Unit Out}
    (hp2 : IsOraclePPTOn (encProd encBits encIn) encOut (fun ⟨st, x⟩ => p2 st x)) :
    IsPPTOn (encProd encUnary (encProd (encProd encBits encIn) encROCache))
      (encProd encOut encROCache) (fun p : ℕ × (List Bool × In) × ROCache =>
        runPRG pq (fun n => (T.sizes n).nSeed) seedLen (p2 p.2.1.1 p.2.1.2) p.1 p.2.2) := by
  have ⟨_, _⟩ := (⟨hPQ.nSeed_poly, hT.nSeed_poly⟩ : _ ∧ _)
  let D := ℕ × (List Bool × In) × ROCache
  exact isPPTOn_runState_cachedSamplerOracle_from (input := encProd encUnary
      (encProd (encProd encBits encIn) encROCache)) (prepare := fun p : D => p.2.1)
    (valid := fun p : D => fun q => q.length == 8 * seedLen p.1)
    (sampleReply := fun p : D => BitString.sampleList (8 * ((pq.sizes p.1).nSeed +
      (T.sizes p.1).nSeed))) (initial := fun p : D => p.2.2)
    hp2 (by polytime) (by polytime) (by realize_ppt) (by polytime)
private theorem isPPTOn_romSampleKey : IsPPTOn (encProd encUnary encROCache)
    (encProd (encSilentOption (encProd encByteList (encProd encHybridSK encByteList))) encROCache)
    (fun p : ℕ × ROCache => romSampleKey pq (fun n => (T.sizes n).nSeed)
      (fun n => (T.kem n).deriveKeyPair) seedLen p.1 p.2) := by
  have ⟨_, _⟩ := And.intro (isPPT_prgRO hPQ hT hSeed (sec := fun p : ℕ × List Bool × ROCache => p.1)
    (eA := encProd encUnary (encProd encBits encROCache)) (q := fun p => p.2.1)
    (c := fun p => p.2.2) (by polytime) (by polytime) (by polytime)) (poly_expandFromPRGBits hPQ hT)
  realize_ppt [romSampleKey, prgRO]
private theorem isPPTOn_sharedSeedROMToPQ {Out : Type} {encOut : Out ↪ List Bool}
    {proj : ℕ → Out → Out} {bot : Out}
    (hProj : ComputableInPolyTime (fun p : ℕ × Out => proj p.1 p.2)
      (encProd encUnary encOut) encOut)
    {A : SharedSeedROMAdv ROMBindIn Out} (hA : A.IsPPT (encKeyedBindIn encByteList) encOut) :
    IsPPTOn (encLeakBindIn (List Byte) encByteList) encOut
      (sharedSeedROMToPQ pq seedLen T proj bot A) := by
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨hT.nSeed_poly, hT.deriveKeyPair_poly,
    isPPT_p1 hPQ hT hSeed hA.phase1_ppt, isPPT_p2 hPQ hT hSeed hA.phase2_ppt⟩
  realize_ppt [sharedSeedROMToPQ, encodeHybridPublicKeyBytes]
/-- Uniform strict-PPT certificate for `sharedSeedROMKCTToPQ`. -/
theorem isPPTOn_sharedSeedROMKCTToPQ {A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim}
    (hA : A.IsPPT (encKeyedBindIn encByteList) encBindKCTClaim) :
    IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindKCTClaim
      (sharedSeedROMKCTToPQ pq seedLen T A) :=
  isPPTOn_sharedSeedROMToPQ hPQ hT hSeed (poly_pqKCTClaim hPQ hT) hA
/-- Uniform strict-PPT certificate for `sharedSeedROMKPKToPQ`. -/
theorem isPPTOn_sharedSeedROMKPKToPQ {A : SharedSeedROMAdv ROMBindIn ByteBindClaim}
    (hA : A.IsPPT (encKeyedBindIn encByteList) encBindClaim) :
    IsPPTOn (encLeakBindIn (List Byte) encByteList) encBindClaim
      (sharedSeedROMKPKToPQ pq seedLen T A) :=
  isPPTOn_sharedSeedROMToPQ hPQ hT hSeed (poly_pqCTPair hPQ hT) hA
private theorem isPPT_romBindToCR {Out : Type} {encOut : Out ↪ List Bool}
    {A : SharedSeedROMAdv ROMBindIn Out} {get₂ : ByteHybridSK × ByteHybridSK → Out → ByteHybridSK}
    {getCT₁ getCT₂ : Out → List Byte} (hA : A.IsPPT (encKeyedBindIn encByteList) encOut)
    (hL : ComputableInPolyTime label encUnary encByteList)
    (hg₂ : ComputableInPolyTime (fun p : (ByteHybridSK × ByteHybridSK) × Out => get₂ p.1 p.2)
      (encProd (encProd encHybridSK encHybridSK) encOut) encHybridSK)
    (hc₁ : ComputableInPolyTime getCT₁ encOut encByteList)
    (hc₂ : ComputableInPolyTime getCT₂ encOut encByteList) :
    IsPPT (encProd encBits encBits) (bindToCR
      (romRun pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair) seedLen A)
      (fun n ⟨⟨⟨sk₁, _⟩, _⟩, cl⟩ => c2priExpandedDecKDF pq T label n sk₁ (getCT₁ cl))
      (fun n ⟨⟨c, _⟩, cl⟩ => c2priExpandedDecKDF pq T label n (get₂ c cl) (getCT₂ cl))) := by
  have ⟨_, _, _, hD⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨isPPTOn_romSampleKey hPQ hT hSeed,
    isPPT_p1 hPQ hT hSeed hA.phase1_ppt, isPPT_p2 hPQ hT hSeed hA.phase2_ppt,
    poly_c2priExpandedDecKDF hPQ hT hL⟩
  let Arg := ℕ × ((ByteHybridSK × ByteHybridSK) × LeakBindInput (List Byte)) × Out
  refine isPPT_bindToCR (encCfg := encProd (encProd (encProd encHybridSK encHybridSK)
      (encLeakBindIn (List Byte) encByteList)) encOut) (by realize_ppt [romRun])
    (hD.comp (g := fun p : Arg => (p.1, p.2.1.1.1, getCT₁ p.2.2)) (by polytime))
    (hD.comp (g := fun p : Arg => (p.1, get₂ p.2.1.1 p.2.2, getCT₂ p.2.2)) (by polytime))
end ROMPPT
private theorem prgRandomOracle_miss {sL outLen : ℕ} {seed : List Byte} {cache : ROCache}
    (hlen : seed.length = sL) (hmiss : cache.lookup (encByteList seed) = none) :
    ProbComp.eval (prgRandomOracle sL outLen (encByteList seed) cache) =
      (BitString.uniformList (8 * outLen)).map fun v => (v, (encByteList seed, v) :: cache) := by
  simp only [prgRandomOracle, eval_cachedSamplerOracle, cachedDistOracle, length_encByteList, hlen,
    beq_self_eq_true, ↓reduceIte, Cslib.memoize, hmiss, BitString.eval_sampleList, PMF.map]
  rfl
private theorem prgRandomOracle_hit_same {sL outLen : ℕ} {seed : List Byte} {cache c' : ROCache}
    {v : List Bool} (hlen : seed.length = sL)
    (hmem : (v, c') ∈
      (ProbComp.eval (prgRandomOracle sL outLen (encByteList seed) cache)).support) :
    ProbComp.eval (prgRandomOracle sL outLen (encByteList seed) c') = PMF.pure (v, c') := by
  simp only [prgRandomOracle, eval_cachedSamplerOracle, cachedDistOracle, length_encByteList, hlen,
    beq_self_eq_true, ↓reduceIte] at hmem ⊢
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with ⟨hl, hc⟩ | ⟨_, _, hc⟩
  · simp [show c' = cache from hc, Cslib.memoize, hl]
  · simp [show c' = (encByteList seed, v) :: cache from hc, Cslib.memoize]
private theorem eval_prgRO_miss_bind {α : Type} {n : ℕ} {seed : List Byte} {cache : ROCache}
    (hlen : seed.length = seedLen n) (hmiss : cache.lookup (encByteList seed) = none)
    (f : List Bool × ROCache → PMF α) :
    (ProbComp.eval (prgRandomOracle (seedLen n) ((pq.sizes n).nSeed + (T.sizes n).nSeed)
      (encByteList seed) cache)).bind f =
      (ProbComp.eval (sampleBytes (pq.sizes n).nSeed)).bind fun sP =>
      (ProbComp.eval (sampleBytes (T.sizes n).nSeed)).bind fun sT =>
        f (encByteList (sP ++ sT), (encByteList seed, encByteList (sP ++ sT)) :: cache) := by
  rw [prgRandomOracle_miss hlen hmiss, PMF.bind_map, Nat.mul_add, BitString.uniformList_add,
    PMF.bind_bind, ← map_encByteList_sampleBytes, ← map_encByteList_sampleBytes, PMF.bind_map]
  exact PMF.bind_congr_on_support _ _ _ fun _ _ => by
    simp only [Function.comp_def, PMF.map_comp, PMF.bind_map, encByteList_append]
private theorem expandFromPRGBits_append {n : ℕ} {sP sT : List Byte}
    (hP : sP.length = (pq.sizes n).nSeed) (hT : sT.length = (T.sizes n).nSeed) :
    expandFromPRGBits pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair) n
      (encByteList (sP ++ sT)) = ((pq.kem n).deriveKeyPair sP).bind fun pqk =>
      ((T.kem n).deriveKeyPair sT).map fun tk =>
        (encodeHybridPublicKeyBytes ⟨pqk.1, tk.1⟩, ⟨pqk.2, tk.2, pqk.1, tk.1⟩) := by
  simp only [expandFromPRGBits, Decoder.byteList_decode_enc, splitBytes_append hP hT,
    Option.bind_some]
private theorem sampleBytes_miss_le {m Q : ℕ} {c : ℝ≥0∞} (cache : ROCache) (hlen : cache.length ≤ Q)
    (f g : List Byte → Game)
    (hagree : ∀ s, s.length = m → cache.lookup (encByteList s) = none → f s true ≤ g s true + c) :
    ((ProbComp.eval (sampleBytes m)).bind f) true ≤ ((ProbComp.eval (sampleBytes m)).bind g) true +
      c + ((Q : ℝ≥0) / (2 : ℝ≥0) ^ (8 * m) : ℝ≥0) := by
  let μ := ProbComp.eval (sampleBytes m)
  let hit : Set (List Byte) := {s | (cache.lookup (encByteList s)).isSome}
  have h1 : (μ.bind f) true ≤ (μ.bind g) true + c + μ.toOuterMeasure hit := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using
      Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le μ f g {true} {true} hit c
        fun s hs hhit => by
          simpa only [PMF.toOuterMeasure_apply_singleton] using
            hagree s (length_of_mem_support_sampleBytes hs) (Option.not_isSome_iff_eq_none.mp hhit)
  have hout : μ.toOuterMeasure hit ≤ (cache.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ (8 * m)) := by
    rw [show μ.toOuterMeasure hit = (μ.map encByteList).toOuterMeasure {w | (cache.lookup w).isSome}
      from (PMF.toOuterMeasure_map_apply encByteList μ {w | (cache.lookup w).isSome}).symm,
      map_encByteList_sampleBytes]
    exact BitString.toOuterMeasure_lookup_uniformList_le (8 * m) cache
  refine h1.trans (add_le_add le_rfl (hout.trans ?_))
  rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num)), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv, one_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hlen) _
private theorem mem_support_romSampleKey {n : ℕ} {c₀ c' : ROCache} {ek s : List Byte}
    {sk : ByteHybridSK} {nSeedT : ℕ → ℕ} {deriveT : ℕ → List Byte → Option (List Byte × List Byte)}
    (hs : (some (ek, sk, s), c') ∈
      (ProbComp.eval (romSampleKey pq nSeedT deriveT seedLen n c₀)).support) :
    ek = encodeHybridPublicKeyBytes sk.publicKey := by
  supp_cases hs [romSampleKey] with ⟨_, _, _, _, hres⟩
  obtain ⟨⟨_, _⟩, hE, hpair⟩ := Option.map_eq_some_iff.mp hres.1.symm
  obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj hpair
  simp only [expandFromPRGBits, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
  obtain ⟨_, _, _, _, _, _, hEq⟩ := hE
  exact (Prod.mk.inj hEq).1.symm.trans (congrArg (fun x => encodeHybridPublicKeyBytes x.publicKey)
    (Prod.mk.inj hEq).2)
private theorem mem_support_romRun {Out : Type} {n : ℕ} {hk : List Bool} {nSeedT : ℕ → ℕ}
    {deriveT : ℕ → List Byte → Option (List Byte × List Byte)} {A : SharedSeedROMAdv ROMBindIn Out}
    {sk₁ sk₂ : ByteHybridSK} {inp : LeakBindInput (List Byte)} {c : Out}
    (h : some (((sk₁, sk₂), inp), c) ∈
      (ProbComp.eval (romRun pq nSeedT deriveT seedLen A n hk)).support) :
    inp.ek₁ = encodeHybridPublicKeyBytes sk₁.publicKey ∧
      inp.ek₂ = encodeHybridPublicKeyBytes sk₂.publicKey := by
  supp_cases h [romRun] with ⟨_, _, ⟨k₁?, _⟩, hk₁, ⟨k₂?, _⟩, hk₂, hrest⟩
  cases k₁? with | none => simp at hrest | some _ =>
  cases k₂? with | none => simp at hrest | some _ =>
  supp_cases hrest with ⟨_, _, hres⟩
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := Option.some.inj hres
  exact ⟨mem_support_romSampleKey hk₁, mem_support_romSampleKey hk₂⟩
private noncomputable def progROTwo {Out : Type} (pq T : ByteKEMFamily) (seedLen : ℕ → ℕ)
    (w : List Byte → List Byte → List Byte → List Byte → Out → Bool)
    (A : SharedSeedROMAdv ROMBindIn Out) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let (st, c₁) ← runPRG pq (fun n => (T.sizes n).nSeed) seedLen (A.phase1 n hk) n []
  let seed₁ ← sampleBytes (seedLen n)
  let seed₂ ← sampleBytes (seedLen n)
  let sP₁ ← sampleBytes (pq.sizes n).nSeed
  let sT₁ ← sampleBytes (T.sizes n).nSeed
  let sP₂ ← sampleBytes (pq.sizes n).nSeed
  let sT₂ ← sampleBytes (T.sizes n).nSeed
  match (pq.kem n).deriveKeyPair sP₁, (T.kem n).deriveKeyPair sT₁,
      (pq.kem n).deriveKeyPair sP₂, (T.kem n).deriveKeyPair sT₂ with
  | some (ekP₁, dkP₁), some (ekT₁, _), some (ekP₂, dkP₂), some (ekT₂, _) =>
    let (claim, _) ← runPRG pq (fun n => (T.sizes n).nSeed) seedLen (A.phase2 st (hk, ⟨n,
      encodeHybridPublicKeyBytes ⟨ekP₁, ekT₁⟩, seed₁, encodeHybridPublicKeyBytes ⟨ekP₂, ekT₂⟩,
      seed₂⟩)) n ((encByteList seed₂, encByteList (sP₂ ++ sT₂)) ::
      (encByteList seed₁, encByteList (sP₁ ++ sT₁)) :: c₁)
    return w ekP₁ dkP₁ ekP₂ dkP₂ claim
  | _, _, _, _ => return false
private theorem prgRO_cache_le {In Out : Type} {nSeedT : ℕ → ℕ} {A : SharedSeedROMAdv In Out}
    {n : ℕ} {hk : List Bool} {stc : List Bool × ROCache} (hQ : A.IsPreQueryBounded Q₁)
    (hhk : hk ∈ (ProbComp.eval (BitString.sampleList n)).support)
    (hm : stc ∈ (ProbComp.eval (runPRG pq nSeedT seedLen (A.phase1 n hk) n [])).support) :
    stc.2.length ≤ Q₁ n := by
  unfold runPRG prgRO prgRandomOracle at hm
  exact length_le_of_mem_runState_cachedSamplerOracle
    (hQ n hk (BitString.length_of_mem_support_uniformList (by simpa using hhk))) hm
private theorem eval_progROTwo_le {Out : Type} {proj : ℕ → Out → Out} {bot : Out} {n : ℕ}
    {w : List Byte → List Byte → List Byte → List Byte → Out → Bool} (hPQSeed : pq.IsSeedKeyed)
    (hw : ∀ sP₁ sP₂ ek₁ dk₁ ek₂ dk₂ cl, (pq.kem n).deriveKeyPair sP₁ = some (ek₁, dk₁) →
      (pq.kem n).deriveKeyPair sP₂ = some (ek₂, dk₂) → w ek₁ dk₁ ek₂ dk₂ cl = w ek₁ sP₁ ek₂ sP₂ cl)
    (A : SharedSeedROMAdv ROMBindIn Out) :
    (ProbComp.eval (progROTwo pq T seedLen (fun e₁ d₁ e₂ d₂ c => w e₁ d₁ e₂ d₂ (proj n c))
      A n)) true ≤
    (ProbComp.eval (runTwoKeyBind pq w (sharedSeedROMToPQ pq seedLen T proj bot A) n)) true := by
  simp only [progROTwo, runTwoKeyBind, sharedSeedROMToPQ, ProbComp.eval_bind, hPQSeed.1 n,
    PMF.bind_bind, PMF.pure_bind]
  pmf_hoist (ProbComp.eval (sampleBytes (pq.sizes n).nSeed))
  let M {α} {μ : PMF α} {f g} := @PMF.bind_apply_mono_on_support α Bool μ f g true
  refine M fun sP₁ _ => M fun sP₂ _ => ?_
  cases hd₁ : (pq.kem n).deriveKeyPair sP₁ with | none => simp [PMF.bind_const] | some p₁ =>
  cases hd₂ : (pq.kem n).deriveKeyPair sP₂ with | none => simp [PMF.bind_const] | some p₂ =>
  simp only [Option.map_some, ProbComp.eval_bind, PMF.bind_bind]
  exact M fun _ _ => M fun _ _ => M fun _ _ => M fun _ _ => M fun sT₁ _ => M fun sT₂ _ => by
    cases (T.kem n).deriveKeyPair sT₁ <;> cases (T.kem n).deriveKeyPair sT₂ <;>
      simp [hw _ _ _ _ _ _ _ hd₁ hd₂, ProbComp.eval_pure]
private theorem romTwo_le_progROTwo {Out : Type} {n : ℕ} {A : SharedSeedROMAdv ROMBindIn Out}
    {w : List Byte → List Byte → List Byte → List Byte → Out → Bool}
    (hQ : A.IsPreQueryBounded Q₁) {k : ℕ}
    (hmode : (k = 0 ∧ ∀ ek dk cl, w ek dk ek dk cl = false) ∨ k = 1) :
    (ProbComp.eval (do
      let hk ← BitString.sampleList n
      return (← romRun pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair)
        seedLen A n hk).elim false fun p =>
          w p.1.1.1.pkPQ p.1.1.1.skPQ p.1.1.2.pkPQ p.1.1.2.skPQ p.2)) true ≤
    (ProbComp.eval (progROTwo pq T seedLen w A n)) true +
      (((2 * Q₁ n + k : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) := by
  simp only [romRun, romSampleKey, progROTwo, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_add_const_on_support _ true fun hk hhk =>
    PMF.bind_apply_le_add_const_on_support _ true fun stc₁ hstc₁ => ?_
  have hlen : stc₁.2.length ≤ Q₁ n := prgRO_cache_le hQ hhk hstc₁
  have h2ε : ((((Q₁ n + k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) +
      (((Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) =
      (((2 * Q₁ n + k : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_add ..).symm.trans (congrArg ENNReal.ofNNReal (by push_cast; ring))
  rw [← h2ε, ← add_assoc]
  conv_lhs => arg 1; arg 2; ext s₁; rw [PMF.bind_comm]
  refine sampleBytes_miss_le stc₁.2 hlen _ _ fun s₁ hl₁ hm₁ => ?_
  let cache₂ : ROCache := if k = 1 then (encByteList s₁, []) :: stc₁.2 else stc₁.2
  have hlen₂ : cache₂.length ≤ Q₁ n + k := by
    rcases hmode with ⟨rfl, _⟩ | rfl <;> simp [cache₂, hlen]
  simpa only [add_zero] using sampleBytes_miss_le (c := 0) cache₂ hlen₂ _ _ fun s₂ hl₂ hm₂ => by
    rw [add_zero]
    let C {α β : Type} {p : PMF α} {f g : α → PMF β} := PMF.bind_congr_on_support p f g
    by_cases heq : s₁ = s₂
    · subst heq
      rcases hmode with ⟨rfl, hfalse⟩ | rfl
      · refine le_trans (le_of_eq (congrArg (fun μ : PMF Bool => μ true)
          ((C fun pc₂ hpc₂ => by
            rw [prgRandomOracle_hit_same hl₁ hpc₂, PMF.pure_bind]
            cases expandFromPRGBits pq (fun n => (T.sizes n).nSeed)
              (fun n => (T.kem n).deriveKeyPair) n pc₂.1 <;>
              simp [hfalse, PMF.map, Function.comp_def, PMF.bind_const]).trans
            (PMF.bind_const _ (PMF.pure false))))) (by simp)
      · simp [cache₂] at hm₂
    · have hne' : encByteList s₂ ≠ encByteList s₁ := fun h => heq (encByteList.injective h).symm
      have hm₂₀ : stc₁.2.lookup (encByteList s₂) = none := by
        rcases hmode with ⟨rfl, _⟩ | rfl <;>
          simpa [cache₂, List.lookup, beq_false_of_ne hne'] using hm₂
      rw [eval_prgRO_miss_bind hl₁ hm₁]
      refine le_of_eq (congrArg (fun μ : PMF Bool => μ true)
        (C fun sP₁ hsP₁ => C fun sT₁ hsT₁ => ?_))
      rw [eval_prgRO_miss_bind hl₂ (by simp [List.lookup, beq_false_of_ne hne', hm₂₀])]
      refine C fun sP₂ hsP₂ => C fun sT₂ hsT₂ => ?_
      rw [expandFromPRGBits_append (length_of_mem_support_sampleBytes hsP₁)
          (length_of_mem_support_sampleBytes hsT₁),
        expandFromPRGBits_append (length_of_mem_support_sampleBytes hsP₂)
          (length_of_mem_support_sampleBytes hsT₂)]
      cases (pq.kem n).deriveKeyPair sP₁ <;> cases (T.kem n).deriveKeyPair sT₁ <;>
        cases (pq.kem n).deriveKeyPair sP₂ <;> cases (T.kem n).deriveKeyPair sT₂ <;>
        simp [PMF.map, Function.comp_def]
/-- **Concrete programmable-`PRG`-ROM `LEAK-BIND-K-CT` bound** (PR `#130`, §6.4.2). -/
theorem succProbability_sharedSeedPRGROMLeakBindKCTGame_le {n : ℕ}
    (hPQWF : pq.DecapsWellFormed) (hPQSeed : pq.IsSeedKeyed) (hTWF : T.DecapsWellFormed)
    {A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim} (hQ : A.IsPreQueryBounded Q₁) :
    let dec := c2priExpandedDecKDF pq T label
    Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame pq (fun n => (T.sizes n).nSeed)
        (fun n => (T.kem n).deriveKeyPair) seedLen dec H A n) ≤
      Experiment.succProbability (collisionGame H (fun _ _ => true)
        (bindToCR (romRun pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair)
            seedLen A) (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => dec n sk₁ c.ct₁)
          (fun n ⟨⟨⟨sk₁, sk₂⟩, _⟩, c⟩ => dec n (if c.sameKey then sk₁ else sk₂) c.ct₂)) n) +
      Experiment.succProbability (leakBindKCTGame pq (sharedSeedROMKCTToPQ pq seedLen T A) n) +
      (2 * Q₁ n + 1 : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) := by
  intro dec
  apply succProbability_le_add_const
  refine (runBind_le_add _ _ (fun p => isLeakBindKCTWin (pq.kem n) p.1.1.1.skPQ p.1.1.2.skPQ
    (pqKCTClaim pq T n p.2)) _ _ fun _ ⟨⟨⟨_, _⟩, _⟩, _⟩ _ hs _ _ h₁ h₂ heq =>
      c2pri_eq_implies_pq_kct hPQWF hTWF (decide_eq_true_eq.mp hs) h₁ (heq ▸ h₂)).trans ?_
  rw [add_assoc]
  have hrom := romTwo_le_progROTwo (pq := pq) (T := T) (seedLen := seedLen) (n := n)
    (w := fun _ d₁ _ d₂ c => isLeakBindKCTWin (pq.kem n) d₁ d₂ (pqKCTClaim pq T n c))
    hQ (k := 1) (Or.inr rfl)
  rw [Nat.cast_one] at hrom
  refine add_le_add le_rfl <| hrom.trans (add_le_add (eval_progROTwo_le (n := n)
    (proj := pqKCTClaim pq T) (bot := ⟨false, [], []⟩) hPQSeed
    (w := fun _ d₁ _ d₂ => isLeakBindKCTWin (pq.kem n) d₁ d₂)
    (fun _ _ _ _ _ _ cl hd₁ hd₂ => by cases hsk : cl.sameKey <;>
      simp [isLeakBindKCTWin, hsk, hPQSeed.2 n _ _ _ _ hd₁, hPQSeed.2 n _ _ _ _ hd₂]) A) le_rfl)
/-- **Concrete programmable-`PRG`-ROM `LEAK-BIND-K-PK` bound** (PR `#130`, §6.4.2). -/
theorem succProbability_sharedSeedPRGROMLeakBindKPKGame_le {n : ℕ}
    (hPQWF : pq.DecapsWellFormed) (hPQSeed : pq.IsSeedKeyed) (hTWF : T.DecapsWellFormed)
    {A : SharedSeedROMAdv ROMBindIn ByteBindClaim} (hQ : A.IsPreQueryBounded Q₁) :
    let dec := c2priExpandedDecKDF pq T label
    Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame pq (fun n => (T.sizes n).nSeed)
        (fun n => (T.kem n).deriveKeyPair) seedLen dec H A n) ≤
      Experiment.succProbability (collisionGame H (fun _ _ => true)
        (bindToCR (romRun pq (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair)
            seedLen A) (fun n ⟨⟨⟨sk₁, _⟩, _⟩, c⟩ => dec n sk₁ c.ct₁)
          (fun n ⟨⟨⟨_, sk₂⟩, _⟩, c⟩ => dec n sk₂ c.ct₂)) n) +
      Experiment.succProbability (leakBindKPKGame pq (sharedSeedROMKPKToPQ pq seedLen T A) n) +
      (2 * Q₁ n : ℝ≥0) / (2 : ℝ≥0) ^ (8 * seedLen n) := by
  intro dec
  apply succProbability_le_add_const
  refine (runBind_le_add _ _ (fun p => isLeakBindKPKWin (pq.kem n) p.1.1.1.pkPQ p.1.1.2.pkPQ
    p.1.1.1.skPQ p.1.1.2.skPQ (pqCTPair pq T n p.2)) _ _ fun _ ⟨⟨⟨_, _⟩, _⟩, _⟩ hrun hs _ _ h₁ h₂
      heq => let ⟨he₁, he₂⟩ := mem_support_romRun hrun
        c2pri_eq_implies_pq_kpk hPQWF hTWF he₁ he₂ (decide_eq_true_eq.mp hs) h₁ (heq ▸ h₂)).trans ?_
  rw [add_assoc]
  have hrom := romTwo_le_progROTwo (pq := pq) (T := T) (seedLen := seedLen) (n := n)
    (w := fun e₁ d₁ e₂ d₂ c => isLeakBindKPKWin (pq.kem n) e₁ e₂ d₁ d₂ (pqCTPair pq T n c))
    hQ (k := 0) (Or.inl ⟨rfl, fun _ _ _ => by simp [isLeakBindKPKWin]⟩)
  rw [Nat.cast_zero, add_zero] at hrom
  refine add_le_add le_rfl <| hrom.trans (add_le_add (eval_progROTwo_le (n := n)
    (proj := pqCTPair pq T) (bot := ⟨[], []⟩) hPQSeed
    (w := fun e₁ d₁ e₂ d₂ => isLeakBindKPKWin (pq.kem n) e₁ e₂ d₁ d₂)
    (fun _ _ _ _ _ _ _ hd₁ hd₂ => by
      simp [isLeakBindKPKWin, hPQSeed.2 n _ _ _ _ hd₁, hPQSeed.2 n _ _ _ _ hd₂]) A) le_rfl)
section ROMTheorems
variable (hCR : CollisionResistant H) (hPQWF : pq.DecapsWellFormed) (hPQSeed : pq.IsSeedKeyed)
  (hPQE : pq.Efficient) (hSeed : ComputableInPolyTime seedLen encUnary encUnary)
  (hSeedLen : ∀ n, n ≤ 8 * seedLen n) (hLabel : ComputableInPolyTime label encUnary encByteList)
include hCR hPQWF hPQSeed hPQE hSeed hSeedLen hLabel
/-- **Programmable-`PRG`-ROM shared-seed CK `LEAK-BIND-K-CT`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem ckSharedSeed_prgROM_leakBindKCT (hPQBind : pq.LeakBindKCT) (hTWF : T.DecapsWellFormed)
    (hTE : T.Efficient) (A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim)
    (hA : A.IsPPT (encKeyedBindIn encByteList) encBindKCTClaim) :
    Negligible fun n => Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame pq
      (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair) seedLen
      (c2priExpandedDecKDF pq T label) H A n) := by
  obtain ⟨Q₁, hQPoly, hQB⟩ := hA.exists_preQueryBound
  have _ := hCR.negligible _ (isPPT_romBindToCR hPQE hTE hSeed
    (get₂ := fun c cl => if cl.sameKey then c.1 else c.2)
    (getCT₁ := LeakBindKCTClaim.ct₁) (getCT₂ := LeakBindKCTClaim.ct₂)
    hA hLabel (by polytime) (by polytime) (by polytime))
  have _ := hPQBind _ (isPPTOn_sharedSeedROMKCTToPQ hPQE hTE hSeed hA)
  have _ := negligible_inv_two_pow_of_le hSeedLen
  negligible using fun n =>
    succProbability_sharedSeedPRGROMLeakBindKCTGame_le hPQWF hPQSeed hTWF hQB
/-- **Programmable-`PRG`-ROM shared-seed CK `LEAK-BIND-K-PK`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem ckSharedSeed_prgROM_leakBindKPK (hPQBind : pq.LeakBindKPK)
    (hTWF : T.DecapsWellFormed) (hTE : T.Efficient) (A : SharedSeedROMAdv ROMBindIn ByteBindClaim)
    (hA : A.IsPPT (encKeyedBindIn encByteList) encBindClaim) :
    Negligible fun n => Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame pq
      (fun n => (T.sizes n).nSeed) (fun n => (T.kem n).deriveKeyPair) seedLen
      (c2priExpandedDecKDF pq T label) H A n) := by
  obtain ⟨Q₁, hQPoly, hQB⟩ := hA.exists_preQueryBound
  have _ := hCR.negligible _ (isPPT_romBindToCR hPQE hTE hSeed (get₂ := fun c _ => c.2)
    (getCT₁ := BindKCTClaim.ct₁) (getCT₂ := BindKCTClaim.ct₂)
    hA hLabel (by polytime) (by polytime) (by polytime))
  have _ := hPQBind _ (isPPTOn_sharedSeedROMKPKToPQ hPQE hTE hSeed hA)
  have _ := negligible_inv_two_pow_of_le hSeedLen
  negligible using fun n =>
    succProbability_sharedSeedPRGROMLeakBindKPKGame_le hPQWF hPQSeed hTWF hQB
/-- **Programmable-`PRG`-ROM shared-seed CG `LEAK-BIND-K-CT`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem cgSharedSeed_prgROM_leakBindKCT (hPQBind : pq.LeakBindKCT) (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim)
    (hA : A.IsPPT (encKeyedBindIn encByteList) encBindKCTClaim) : Negligible fun n =>
      Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame pq (fun n => (grp.sizes n).nSeed)
        grp.deriveKey seedLen (cgExpandedDecKDF pq grp label) H A n) :=
  ckSharedSeed_prgROM_leakBindKCT hCR hPQWF hPQSeed hPQE hSeed hSeedLen hLabel hPQBind
    hGrpWF.toKEM hGrpE.toKEM A hA
/-- **Programmable-`PRG`-ROM shared-seed CG `LEAK-BIND-K-PK`** (PR `#130`, §6.4.2; `PRG` ROM). -/
theorem cgSharedSeed_prgROM_leakBindKPK (hPQBind : pq.LeakBindKPK) (hGrpWF : grp.WellFormed)
    (hGrpE : grp.Efficient) (A : SharedSeedROMAdv ROMBindIn ByteBindClaim)
    (hA : A.IsPPT (encKeyedBindIn encByteList) encBindClaim) : Negligible fun n =>
      Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame pq (fun n => (grp.sizes n).nSeed)
        grp.deriveKey seedLen (cgExpandedDecKDF pq grp label) H A n) :=
  ckSharedSeed_prgROM_leakBindKPK hCR hPQWF hPQSeed hPQE hSeed hSeedLen hLabel hPQBind
    hGrpWF.toKEM hGrpE.toKEM A hA
end ROMTheorems
end SharedSeedROMProofs
/-! ### Section 4: Cross-Instantiation Domain Separation (Section 6.5.1) -/
section CrossInstance
variable {SK₁ SK₂ : Type} {e₁ : SK₁ ↪ List Bool} {e₂ : SK₂ ↪ List Bool}
  {dec₁ : ℕ → SK₁ → List Byte → Option (List Byte)}
  {dec₂ : ℕ → SK₂ → List Byte → Option (List Byte)} {H : List Bool → List Bool → List Bool}
/-- Cross-instantiation multi-instance binding game ([ConnollyBarnesGrubbs2026], §6.5.1). -/
noncomputable abbrev crossInstanceBindGame (dec₁ : ℕ → SK₁ → List Byte → Option (List Byte))
    (dec₂ : ℕ → SK₂ → List Byte → Option (List Byte)) (H : List Bool → List Bool → List Bool)
    (A : ℕ → List Bool → ProbComp (SK₁ × List Byte × SK₂ × List Byte)) (n : ℕ) : ProbComp Bool :=
  runBind (fun n hk => some <$> A n hk) (fun _ => true)
    (fun n ⟨sk₁, ct₁, _, _⟩ => dec₁ n sk₁ ct₁) (fun n ⟨_, _, sk₂, ct₂⟩ => dec₂ n sk₂ ct₂) H n
variable (hCR : CollisionResistant H)
  (hDec₁ : ComputableInPolyTime (fun p : ℕ × SK₁ × List Byte => dec₁ p.1 p.2.1 p.2.2)
    (encCallArg e₁ encByteList) encOptBytes)
  (hDec₂ : ComputableInPolyTime (fun p : ℕ × SK₂ × List Byte => dec₂ p.1 p.2.1 p.2.2)
    (encCallArg e₂ encByteList) encOptBytes)
  (A : ℕ → List Bool → ProbComp (SK₁ × List Byte × SK₂ × List Byte))
  (hA : IsPPT (encCrossClaim e₁ e₂) A)
include hCR hDec₁ hDec₂ A hA
/-- **Asymptotic cross-instantiation binding security** ([ConnollyBarnesGrubbs2026], §6.5.1). -/
theorem crossInstanceBind_of_collisionResistant {labels : ℕ → Set (List Byte)}
    {l₁ l₂ : ℕ → List Byte} (hSF : ∀ n, Cslib.Language.IsSuffixFree (labels n))
    (hl₁ : ∀ n, l₁ n ∈ labels n) (hl₂ : ∀ n, l₂ n ∈ labels n) (hne : ∀ n, l₁ n ≠ l₂ n)
    (hSuf₁ : ∀ n sk ct b, dec₁ n sk ct = some b → ∃ p, b = p ++ l₁ n)
    (hSuf₂ : ∀ n sk ct b, dec₂ n sk ct = some b → ∃ p, b = p ++ l₂ n) :
    Negligible fun n => Experiment.succProbability (crossInstanceBindGame dec₁ dec₂ H A n) := by
  let X := ℕ × SK₁ × List Byte × SK₂ × List Byte
  refine bind_of_cr (encCfg := encCrossClaim e₁ e₂) (by realize_ppt)
    (hDec₁.comp (g := fun p : X => (p.1, p.2.1, p.2.2.1)) (by polytime))
    (hDec₂.comp (g := fun p : X => (p.1, p.2.2.2.1, p.2.2.2.2)) (by polytime))
    hCR fun n _ _ _ _ _ _ hb₁ hb₂ heq => ?_
  obtain ⟨⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩ := And.intro (hSuf₁ n _ _ _ hb₁) (hSuf₂ n _ _ _ hb₂)
  exact hne n ((hSF n).append_inj (hl₁ n) (hl₂ n) heq).2
/-- **Cross-instantiation binding for concrete CFRG labels** ([ConnollyBarnes2026], §6). -/
theorem concreteHybridLabels_crossInstanceBind_of_cr {l₁ l₂ : List Byte}
    (hl₁ : l₁ ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)))
    (hl₂ : l₂ ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)))
    (hne : l₁ ≠ l₂) (hSuf₁ : ∀ n sk ct b, dec₁ n sk ct = some b → ∃ p, b = p ++ l₁)
    (hSuf₂ : ∀ n sk ct b, dec₂ n sk ct = some b → ∃ p, b = p ++ l₂) :
    Negligible fun n => Experiment.succProbability (crossInstanceBindGame dec₁ dec₂ H A n) :=
  crossInstanceBind_of_collisionResistant hCR hDec₁ hDec₂ A hA
    (labels := fun _ => {mlkem768P256Label, xWingLabel, mlkem1024P384Label})
    (fun _ => concreteHybridLabels_isSuffixFree) (fun _ => hl₁) (fun _ => hl₂) (fun _ => hne)
    hSuf₁ hSuf₂
end CrossInstance
/-! ### Section 5: Checked Negative Attack Witnesses and Non-Vacuity -/
/-- Compressing 1-byte constant-secret `ByteKEMFamily` sampling `[0x00]` or `[0x01]` uniformly. -/
noncomputable def twoKeyConstByteKEMFamily : ByteKEMFamily where
  kem _ := ⟨(fun b => some (if b then [0x01] else [0x00], [0x00])) <$> ProbComp.uniform Bool,
    fun seed => if seed.length = 1 then some (seed, [0x00]) else none,
    fun ek => if ek.length = 1 then pure (some ([0x00], [0x00])) else pure none,
    fun _ ct => if ct.length = 1 then some [0x00] else none⟩
  sizes _ := ⟨1, 1, 1, 1, 1⟩
/-- Trivial constant KDF ignoring both key and input. -/
def constKDF : List Bool → List Bool → List Bool := fun _ _ => []
private theorem succProb_eq_one {g : ProbComp Bool} (h : ProbComp.eval g = PMF.pure true) :
    Experiment.succProbability g = 1 := by
  simp [Experiment.succProbability, Game.succProbability, h]
private noncomputable def twoCoinNeq : ProbComp Bool := do
  return decide ((← ProbComp.uniform Bool) ≠ (← ProbComp.uniform Bool))
private theorem succProbability_twoCoinNeq : Experiment.succProbability twoCoinNeq = 1 / 2 := by
  have hev : (ProbComp.eval twoCoinNeq) true = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simp only [twoCoinNeq, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      tsum_bool]
    norm_num
    simpa [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv] using congrArg ENNReal.ofNNReal
      (show ((2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ : ℝ≥0) = 1 / 2 by norm_num)
  ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using hev
/-- Checked negative witness for `leakBindKPKGame` (probability `1 / 2`). -/
theorem succProbability_leakBindKPKGame_const_eq_half (n : ℕ) :
    Experiment.succProbability (leakBindKPKGame twoKeyConstByteKEMFamily
      (fun _ => pure ⟨[0x00], [0x00]⟩) n) = 1 / 2 := (congrArg Game.succProbability <| by
    simp only [leakBindKPKGame, runTwoKeyBind, twoCoinNeq, twoKeyConstByteKEMFamily, pmf_norm,
      Function.comp_def]
    exact PMF.bind_congr_on_support _ _ _ fun b₁ _ => PMF.bind_congr_on_support _ _ _ fun b₂ _ => by
      cases b₁ <;> cases b₂ <;> simp [isLeakBindKPKWin]).trans succProbability_twoCoinNeq
/-- Non-vacuity of `ByteKEMFamily.LeakBindKPK`. -/
theorem not_leakBindKPK_constKey : ¬ twoKeyConstByteKEMFamily.LeakBindKPK := fun h =>
  not_negligible_const (c := 1 / 2) (by norm_num) (by
    simpa [succProbability_leakBindKPKGame_const_eq_half] using h (fun _ => pure ⟨[0x00], [0x00]⟩)
      (by realize_ppt))
/-- Checked negative witness for `leakBindKCTGame` (probability `1`, both `SAMEKEY` & `DIFFKEY`). -/
theorem succProbability_leakBindKCTGame_const_eq_one (b : Bool) (n : ℕ) :
    Experiment.succProbability (leakBindKCTGame twoKeyConstByteKEMFamily
      (fun _ => pure ⟨b, [0x00], [0x01]⟩) n) = 1 := succProb_eq_one <| by
  cases b <;> simp [leakBindKCTGame, runTwoKeyBind, twoKeyConstByteKEMFamily, isLeakBindKCTWin,
    PMF.map, Function.comp_def, PMF.bind_const]
/-- Non-vacuity of `ByteKEMFamily.LeakBindKCT`. -/
theorem not_leakBindKCT_constKey : ¬ twoKeyConstByteKEMFamily.LeakBindKCT := fun h =>
  not_negligible_const (c := 1) one_ne_zero (by
    simpa [succProbability_leakBindKCTGame_const_eq_one false] using
      h (fun _ => pure ⟨false, [0x00], [0x01]⟩) (by realize_ppt))
/-- Checked negative witness for `keyedLeakBindKPKGame` under `constKDF` (probability `1 / 2`). -/
theorem succProbability_keyedLeakBindKPKGame_constKDF_eq_half (n : ℕ) :
    Experiment.succProbability (keyedLeakBindKPKGame
      (fun n => (twoKeyConstByteKEMFamily.kem n).generateKeyPair) (fun _ _ _ => some [0x00])
      constKDF (fun _ => pure ⟨[0x00], [0x00]⟩) n) = 1 / 2 := (congrArg Game.succProbability <| by
    simp only [keyedLeakBindKPKGame, twoCoinNeq, runBind, setupRun, setupTwoKeys,
      twoKeyConstByteKEMFamily, pmf_norm, isKDFBindWin, constKDF, Option.bind_some, Option.map_some,
      Option.isSome_some, Function.comp_def, decide_true, Bool.and_true, PMF.bind_const]
    exact PMF.bind_congr_on_support _ _ _ fun b₁ _ => PMF.bind_congr_on_support _ _ _ fun b₂ _ => by
      cases b₁ <;> cases b₂ <;> simp).trans succProbability_twoCoinNeq
/-- Checked negative witness for `keyedLeakBindKCTGame` under `constKDF` (prob `1`, both modes). -/
theorem succProbability_keyedLeakBindKCTGame_constKDF_eq_one (b : Bool) (n : ℕ) :
    Experiment.succProbability (keyedLeakBindKCTGame
      (fun n => (twoKeyConstByteKEMFamily.kem n).generateKeyPair) (fun _ _ _ => some [0x00])
      constKDF (fun _ => pure ⟨b, [0x00], [0x01]⟩) n) = 1 := succProb_eq_one <| by
  simp [keyedLeakBindKCTGame, runBind, setupRun, setupTwoKeys, twoKeyConstByteKEMFamily,
    isKDFBindWin, constKDF, PMF.bind_const, PMF.map, Function.comp_def]
/-- Checked negative witness for `sharedSeedPRGROMLeakBindKCTGame` under `constKDF` (prob `1`). -/
theorem succProbability_sharedSeedPRGROMLeakBindKCTGame_constKDF_eq_one (b : Bool) (n : ℕ) :
    Experiment.succProbability (sharedSeedPRGROMLeakBindKCTGame twoKeyConstByteKEMFamily
      (fun _ => 0) (fun _ _ => some ([], [])) (fun _ => 1) (fun _ _ _ => some [0x00]) constKDF
      ⟨fun _ _ => pure [], fun _ _ => pure ⟨b, [0x00], [0x01]⟩⟩ n) = 1 := succProb_eq_one <| by
  simp only [sharedSeedPRGROMLeakBindKCTGame, runBind, romRun, romSampleKey, runPRG, prgRO,
    pmf_norm, ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure, twoKeyConstByteKEMFamily]
  let C {α β : Type} {p : PMF α} {f g : α → PMF β} := PMF.bind_congr_on_support p f g
  refine (C fun _ _ => (C fun s₁ hs₁ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  rw [prgRandomOracle_miss (length_of_mem_support_sampleBytes hs₁) rfl, PMF.bind_map]
  refine (C fun v₁ h₁ => (C fun s₂ h₂ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hl₁ := BitString.length_of_mem_support_uniformList h₁
  by_cases hEq : s₂ = s₁
  · subst hEq
    simp [prgRandomOracle, eval_cachedSamplerOracle, cachedDistOracle, Cslib.memoize,
      length_encByteList, length_of_mem_support_sampleBytes hs₁, expandFromPRGBits, splitBytes,
      Decoder.byteList, FixedBytes.length_toList, hl₁, isKDFBindWin, constKDF]
  · rw [prgRandomOracle_miss (length_of_mem_support_sampleBytes h₂) (by simp [List.lookup,
      beq_false_of_ne (fun h => hEq (encByteList.injective h))]), PMF.bind_map]
    refine (C fun v₂ hv₂ => ?_).trans (PMF.bind_const _ _)
    simp [expandFromPRGBits, splitBytes, Decoder.byteList, FixedBytes.length_toList, hl₁,
      BitString.length_of_mem_support_uniformList hv₂, isKDFBindWin, constKDF]
/-- Checked negative witness for `sharedSeedPRGROMLeakBindKPKGame` under `constKDF` (> 0). -/
theorem succProbability_sharedSeedPRGROMLeakBindKPKGame_constKDF_pos (n : ℕ) :
    0 < Experiment.succProbability (sharedSeedPRGROMLeakBindKPKGame twoKeyConstByteKEMFamily
      (fun _ => 0) (fun _ _ => some ([], [])) (fun _ => 1) (fun _ _ _ => some [0x00]) constKDF
      ⟨fun _ _ => pure [], fun _ _ => pure ⟨[0x00], [0x00]⟩⟩ n) := by
  have h8 (b : Byte) : encByteList [b] ∈ (BitString.uniformList 8).support :=
    BitString.mem_support_uniformList_iff.mpr (by simp)
  have hSB (b : Byte) : [b] ∈ (ProbComp.eval (sampleBytes 1)).support := by
    simpa [sampleBytes, ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff] using
      ⟨encByteList [b], h8 b, Decoder.byteList_decode_enc [b]⟩
  have hmiss (b : Byte) (c : ROCache) (hm : c.lookup (encByteList [b]) = none) :
      (encByteList [b], (encByteList [b], encByteList [b]) :: c) ∈
        (ProbComp.eval (prgRandomOracle 1 1 (encByteList [b]) c)).support :=
    (prgRandomOracle_miss (sL := 1) rfl hm).symm ▸ (PMF.mem_support_map_iff ..).mpr ⟨_, h8 b, rfl⟩
  have hexp (b : Byte) : expandFromPRGBits twoKeyConstByteKEMFamily (fun _ => 0)
      (fun _ _ => some ([], [])) n (encByteList [b]) = some ([b], ⟨[0x00], [], [b], []⟩) := by
    rw [expandFromPRGBits, Decoder.byteList_decode_enc]
    simp [splitBytes, twoKeyConstByteKEMFamily, encodeHybridPublicKeyBytes]
  refine ENNReal.toNNReal_pos ((PMF.mem_support_iff ..).mp ?_) (PMF.apply_ne_top _ _)
  simp only [sharedSeedPRGROMLeakBindKPKGame, runBind, romRun, romSampleKey, runPRG, prgRO,
    pmf_norm, BitString.eval_sampleList, ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure,
    PMF.mem_support_bind_iff]
  refine ⟨List.replicate n false, BitString.mem_support_uniformList_iff.mpr
    (List.length_replicate ..), [0x00], hSB 0x00, _, hmiss 0x00 [] rfl, [0x01], hSB 0x01, _,
    hmiss 0x01 _ (by simp only [List.lookup, beq_false_of_ne
      (fun h : encByteList [0x01] = encByteList [0x00] => by cases encByteList.injective h)]), ?_⟩
  rw [hexp, hexp]
  simp [isKDFBindWin, constKDF]
/-- Checked negative witness for `crossInstanceBindGame` under `constKDF` (probability `1`). -/
theorem succProbability_crossInstanceBindGame_constKDF_eq_one (n : ℕ) :
    Experiment.succProbability (crossInstanceBindGame (fun _ (_ _ : List Byte) => some [0x00])
      (fun _ (_ _ : List Byte) => some [0x01]) constKDF (fun _ _ => pure ([], [], [], [])) n) = 1 :=
  succProb_eq_one <| by simp [crossInstanceBindGame, runBind, isKDFBindWin, constKDF, PMF.map,
    Function.comp_def, PMF.bind_const]
/-- Non-vacuity of `SharedSeedROMAdv.IsPPT` for K-CT and K-PK claims with active PRG queries. -/
private example :
    (∃ A : SharedSeedROMAdv ROMBindIn ByteBindKCTClaim,
      A.IsPPT (encKeyedBindIn encByteList) encBindKCTClaim ∧
      ∀ n hk, ¬ (A.phase1 n hk).IsQueryBounded 0) ∧
    (∃ A : SharedSeedROMAdv ROMBindIn ByteBindClaim,
      A.IsPPT (encKeyedBindIn encByteList) encBindClaim ∧
      ∀ n hk, ¬ (A.phase1 n hk).IsQueryBounded 0) := by
  let q1 : ℕ → List Bool → FunctionOracleComp Unit (List Bool) := fun n hk =>
    List.take n <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), hk)
  have hq1 : IsOraclePPT encBits q1 :=
    (IsOraclePPTOn.query_take () (request := Prod.snd) (limit := Prod.fst)
      (by polytime) (by polytime)).isOraclePPT
  have hnz : ∀ n hk, ¬ (q1 n hk).IsQueryBounded 0 := fun n hk h =>
    Nat.not_succ_le_zero 0
      (OracleComp.IsCostBounded.liftBind_iff.mp ((OracleComp.isCostBounded_map_iff ..).mp h)).1
  let q2 : List Bool × ROMBindIn → FunctionOracleComp Unit (List Bool) := fun p =>
    List.take p.2.2.secParam <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.1)
  have hq2 : IsOraclePPTOn (encProd encBits (encKeyedBindIn encByteList)) encBits q2 :=
    IsOraclePPTOn.query_take () (request := fun p : List Bool × ROMBindIn => p.1)
      (limit := fun p : List Bool × ROMBindIn => p.2.2.secParam) (by polytime) (by polytime)
  refine ⟨⟨⟨q1, fun st x => (fun r => ⟨decide (r = x.1), x.2.ek₁, x.2.ek₂⟩) <$> q2 (st, x)⟩,
    ⟨hq1, hq2.map_with (by polytime)⟩, hnz⟩,
    ⟨⟨q1, fun st x => (fun r => ⟨if r = x.1 then x.2.ek₁ else x.2.dk₁, x.2.ek₂⟩) <$> q2 (st, x)⟩,
    ⟨hq1, hq2.map_with (by polytime)⟩, hnz⟩⟩
/-- Non-vacuity of `ByteKEMFamily.Efficient`, `WellFormed`, and `IsSeedKeyed` jointly. -/
private example : ∃ F : ByteKEMFamily, F.Efficient ∧ F.WellFormed ∧ F.IsSeedKeyed := by
  let F : ByteKEMFamily :=
    { kem n := ⟨(fun s => some (s, s)) <$> sampleBytes (n + 1),
        fun s => if s.length = n + 1 then some (s, s) else none,
        fun ek => if ek.length = n + 1 then pure (some (ek, ek)) else pure none,
        fun dk ct => if dk.length = n + 1 then
          if ct.length = n + 1 then some ct else none else none⟩
      sizes n := ⟨n + 1, n + 1, n + 1, n + 1, n + 1⟩ }
  refine ⟨F, ⟨by polytime, by polytime, by realize_ppt [F], ?_, ?_⟩, fun n => ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun n => ?_, fun n s ek dk ct h => ?_⟩⟩
  · exact .ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
      (by polytime) (.const none)
  · exact .ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
      (.ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
        (by polytime) (.const none)) (.const none)
  · intro k hk
    supp_cases hk [F] with ⟨s, hs, hEq⟩
    obtain rfl := Option.some.inj hEq
    exact ⟨length_of_mem_support_sampleBytes hs, length_of_mem_support_sampleBytes hs⟩
  · intro s k h
    simp only [F] at h
    split_ifs at h with hl
    cases h
    exact ⟨hl, hl, hl⟩
  · intro ek ct ss h
    simp only [F] at h
    split_ifs at h with hl
    · supp_cases h
      exact ⟨hl, hl, hl⟩
    · simp at h
  · intro dk ct ss h
    simp only [F] at h
    split_ifs at h with h1 h2
    cases h
    exact ⟨h1, h2, h2⟩
  · simp only [F, ProbComp.eval_map, PMF.map]
    exact PMF.bind_congr_on_support _ _ _ fun s hs => by
      simp [length_of_mem_support_sampleBytes hs]
  · simp only [F] at h
    split_ifs at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
/-- Non-vacuity of `ByteNominalGroupFamily.Efficient` and `WellFormed` jointly. -/
private example : ∃ G : ByteNominalGroupFamily, G.Efficient ∧ G.WellFormed := by
  let G : ByteNominalGroupFamily :=
    { Elem _ := List Byte
      group n :=
        { generator := List.replicate (n + 1) 0x00
          serializeElement := id
          deserializeElement bs := if bs.length = n + 1 then some bs else none
          expElem _ sk := sk
          randomScalar s := if s.length = n + 1 then some s else none
          sampleSeed := sampleBytes (n + 1)
          sampleScalar := sampleBytes (n + 1)
          elementToSharedSecret e := if e.length = n + 1 then some e else none
          validScalar s := s.length = n + 1
          validElem e := e.length = n + 1 }
      sizes n := ⟨n + 1, n + 1, n + 1⟩ }
  refine ⟨G, ⟨by polytime, by polytime, by realize_ppt [G], by polytime [NominalGroup.publicKey],
    ?_, ?_⟩, fun n => ⟨fun _ h => h, ?_, ?_, ?_⟩⟩
  · exact .ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
      (by polytime) (.const none)
  · have heq : (fun p : ℕ × List Byte × List Byte => (G.group p.1).dhSharedSecret p.2.1 p.2.2) =
        fun p => if p.2.1.length = p.1 + 1 then
          if p.2.2.length = p.1 + 1 then some p.2.2 else none else none :=
      funext fun ⟨n, e, sk⟩ => by
        simp only [G, NominalGroup.dhSharedSecret, NominalGroup.expToElem]
        split_ifs <;> simp_all
    exact heq ▸ .ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
      (.ite_decide (.decide_eq' (.byteList_length' (by polytime)) (by polytime))
        (by polytime) (.const none)) (.const none)
  · intro bs _ h
    dsimp only [G] at h
    split_ifs at h with hl
    exact hl
  · intro s _ h
    dsimp only [G] at h
    split_ifs at h with hl
    exact hl
  · intro _ _ h
    dsimp only [G] at h
    split_ifs at h with hl
    cases h
    exact hl
end Cslib.Crypto.Protocols.KEM.HybridCombiner
