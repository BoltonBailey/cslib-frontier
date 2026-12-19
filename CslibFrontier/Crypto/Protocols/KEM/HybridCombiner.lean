/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CCA
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Hybrid KEM combiners (QSF and X-Wing): word-level `MAL-BIND-K-CT`, IND-CCA, and attacks

A hybrid KEM combines a post-quantum KEM (`kemPQ`) and a classical ("traditional") KEM (`kemTrad`)
through a key-derivation combiner so that the hybrid KEM retains post-challenge IND-CCA security
whenever **either** component KEM is IND-CCA secure (even if the other is completely broken), and
achieves ciphertext-to-key binding (`BIND-K-CT` / `MAL-BIND-K-CT`). Downstream hybrid protocol
integrations (tracking issue `#18078`, with follow-ups tracked in `#18317`) import this module to
obtain both the typed core from `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Core` and the
asymptotic word-level security theorems below.

## Model boundaries and tracked follow-ups (`#18317`)

* **Post-challenge-only IND-CCA**: word-level IND-CCA uses `Encryption.kemCCARealGame` and
  `Encryption.kemCCAIdealGame`, which grant the adversary adaptive decapsulation queries only after
  receiving the challenge `(pk, key, ct*)` (no pre-challenge decapsulation phase). Full CCA2 with
  pre-challenge queries is tracked in `#18317`.
* **`MAL-BIND-K-CT` (not `MAL-BIND-K-PK`)**: `qsfWordMalBindKGame` and
  `qsfWordKEM_malBindK_of_collisionResistant` formalize malicious-key ciphertext-key binding
  requiring `ct₁ ≠ ct₂` only (not public-key binding `MAL-BIND-K-PK`, tracked in `#18317`).
* **X-Wing `C2PRI` gap**: `xWingWordKEM_bestOfBothWorlds_indCCA_of_pqBindKCT` is an **intermediate
  step under unconditional (support-wide / perfect) PQ honest-encapsulation ciphertext-key
  binding**, strictly stronger than computational `C2PRI` and false for ML-KEM and every
  compressing implicit-rejection KEM (`|CT| > |K|`). The remaining computational `C2PRI`
  collision-finding hop and independent primary-source verification of the cited drafts/papers
  (`locator not verified`) are tracked in `#18317` (part of `#18078`).

## Main contents

* **Word-level `WordKEM` and hybrid combiners**: `WordKEM`, `WordKEM.toKEM`, `WordKEM.Correct`,
  `WordKEM.Efficient`, `WordKEM.WellFormed`, `hybridWordKEM`, `qsfWordKEM`, `xWingWordKEM`, and
  exact correctness (`hybridWordKEM_correct`).
* **Certified `MAL-BIND-K-CT` security of QSF**: `qsfWordMalBindKGame`,
  `malBindKToCollisionFinder`, `isPPT_malBindKToCollisionFinder`,
  `succProbability_qsfWordMalBindKGame_le`, and `qsfWordKEM_malBindK_of_collisionResistant`
  reducing malicious-key ciphertext-key binding (`ct₁ ≠ ct₂`) directly to `CollisionResistant H`
  with zero assumptions on either component KEM.
* **Best-of-both-worlds post-challenge IND-CCA security**: concrete per-parameter advantage bound
  (`advantage_hybridWordKEM_cca_le_left`), `IsOraclePPT`-certified reductions
  (`hybridToLeftKEMCCA`, `hybridToLeftPRF`, `swapHybridAdversary`), single-leg theorems
  (`hybridWordKEM_indCCA_of_left`, `hybridWordKEM_indCCA_of_right`), the best-of-both-worlds QSF
  theorem (`qsfWordKEM_bestOfBothWorlds_indCCA`), and the intermediate X-Wing step under
  unconditional PQ binding (`xWingWordKEM_bestOfBothWorlds_indCCA_of_pqBindKCT`, `#18317`).
* **Asymptotic uniform strict-PPT IND-CCA refutation**: `brokenCombinerWordAttack`
  (`isOraclePPT_brokenCombinerWordAttack`) refutes post-challenge IND-CCA of ciphertext-dropping
  combiners with a malleable classical component (`not_wordINDCCA_naiveCombiner`).

## References

* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2 (locator not
  verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4, 8.1, and Exercise 12.5 (locator not verified).
* F. Giacon, F. Heuer, B. Poettering, *KEM Combiners* (PKC 2018, locator not verified);
  C. Cremers, A. Dax, N. Medinger, *Keeping Up with the KEMs* (USENIX Security 2024, locator not
  verified); M. Barbosa, D. Connolly, J. D. Duarte, A. Kaiser, P. Schwabe, K. Varner,
  B. Westerbaan, `draft-connolly-cfrg-xwing-kem` (Section 5.1, locator not verified);
  D. Connolly, S. Fluhrer, M. Ounsworth, `draft-irtf-cfrg-hybrid-kems` (QSF combiner, locator not
  verified). Independent primary-source verification is tracked in `#18317`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Word-Level Codecs, `WordKEM`, and Hybrid Combiners -/

/-- Framing encoding and total polynomial-time decoder for word-level `HybridPublicKey`. -/
dec_structure encHybridPublicKey decHybridPublicKey :
    HybridPublicKey (List Bool) (List Bool) where
  pq : Decoder.bits, trad : Decoder.bits

/-- Framing encoding and total polynomial-time decoder for word-level `HybridSecretKey`. -/
dec_structure encHybridSecretKey decHybridSecretKey :
    HybridSecretKey (List Bool) (List Bool) (List Bool) (List Bool) where
  skPQ : Decoder.bits, skTrad : Decoder.bits, pkPQ : Decoder.bits, pkTrad : Decoder.bits

/-- Framing encoding and total polynomial-time decoder for word-level `HybridCiphertext`. -/
dec_structure encHybridCiphertext decHybridCiphertext :
    HybridCiphertext (List Bool) (List Bool) where
  pq : Decoder.bits, trad : Decoder.bits

/-- Framing encoding and total polynomial-time decoder for word-level `MalBindKClaim`. -/
dec_structure encMalBindKClaim decMalBindKClaim : MalBindKClaim (List Bool) (List Bool) where
  sk₁ : Decoder.bits, ct₁ : Decoder.bits, sk₂ : Decoder.bits, ct₂ : Decoder.bits

/-- Total polynomial-time decoder for `Encryption.encKEMChallenge` (`(pk, (key, ct))`). -/
def decKEMChallenge : Decoder encKEMChallenge :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)

@[local fun_prop]
private theorem computableInPolyTime_decKEMChallenge :
    ComputableInPolyTime decKEMChallenge.decode encBits
      (encProd encBits (encProd encBits encBits)) :=
  decKEMChallenge.computableInPolyTime

/-- Bundled context inputs `(n, ct₁, ct₂, pk₁, pk₂)` for word-level combiners. -/
structure ContextInput where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- First ciphertext `ct₁`. -/
  ct₁ : List Bool
  /-- Second ciphertext `ct₂`. -/
  ct₂ : List Bool
  /-- First public key `pk₁`. -/
  pk₁ : List Bool
  /-- Second public key `pk₂`. -/
  pk₂ : List Bool
  deriving DecidableEq

/-- Framed encoding of `ContextInput`. -/
enc_structure encContextInput : ContextInput where
  secParam : encUnary, ct₁ : encBits, ct₂ : encBits, pk₁ : encBits, pk₂ : encBits

/-- Bundled three-argument KDF input `(ss₁, ss₂, ctx)` for word-level combiners. -/
structure KDFInput where
  /-- First shared secret `ss₁`. -/
  ss₁ : List Bool
  /-- Second shared secret `ss₂`. -/
  ss₂ : List Bool
  /-- Combiner context word `ctx`. -/
  ctx : List Bool
  deriving DecidableEq

/-- Framed encoding of `KDFInput`. -/
enc_structure encKDFInput : KDFInput where
  ss₁ : encBits, ss₂ : encBits, ctx : encBits

/-- A fixed-width word-level KEM family with `n`-bit shared secrets, public-key bit-length
`pkLen n`, ciphertext bit-length `ctLen n`, and ciphertext-space recognizer `ctSpace`. -/
structure WordKEM where
  /-- Public key bit-length at security parameter `n`. -/
  pkLen : ℕ → ℕ
  /-- Ciphertext bit-length at security parameter `n`. -/
  ctLen : ℕ → ℕ
  /-- Ciphertext-space validity predicate `C_kem`. -/
  ctSpace : ℕ → List Bool → Bool
  /-- Key generation returning `(pk, sk)`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Encapsulation returning `(k, ct)` (matching `Encryption.kemRealGameWith`). -/
  encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)
  /-- Deterministic decapsulation returning `Option (List Bool)`. -/
  decaps : ℕ → List Bool → List Bool → Option (List Bool)

namespace WordKEM

/-- View a `WordKEM` at security parameter `n` as a typed `Cslib.Crypto.KEM`. -/
def toKEM (E : WordKEM) (n : ℕ) : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := E.keyGen n
  encaps pk := (fun kc => (kc.2, kc.1)) <$> E.encaps n pk
  decaps sk ct := if E.ctSpace n ct then E.decaps n sk ct else none

/-- Exact correctness of a `WordKEM` at every security parameter `n`. -/
def Correct (E : WordKEM) : Prop :=
  ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support →
    ∀ kc ∈ (ProbComp.eval (E.encaps n keys.1)).support,
      E.ctSpace n kc.2 = true ∧ E.decaps n keys.2 kc.2 = some kc.1

/-- `WordKEM.Correct` implies `KEM.Correct` for `E.toKEM n` at every `n`. -/
theorem Correct.toKEM {E : WordKEM} (h : E.Correct) (n : ℕ) : (E.toKEM n).Correct := by
  intro keys hkeys ck hck
  supp_cases hck [WordKEM.toKEM] with ⟨kc, hkc, rfl⟩
  obtain ⟨hsp, hdec⟩ := h n keys hkeys kc hkc
  simp only [WordKEM.toKEM, hsp, ↓reduceIte, hdec]

/-- Uniform strict polynomial-time efficiency certificate for all algorithms of a `WordKEM`. -/
structure Efficient (E : WordKEM) : Prop where
  /-- `pkLen` is computable in unary polynomial time. -/
  pkLen_poly : ComputableInPolyTime E.pkLen encUnary encUnary
  /-- `ctLen` is computable in unary polynomial time. -/
  ctLen_poly : ComputableInPolyTime E.ctLen encUnary encUnary
  /-- `ctSpace` is computable in polynomial time. -/
  ctSpace_poly : ComputableInPolyTime (fun p : ℕ × List Bool => E.ctSpace p.1 p.2)
    (encProd encUnary encBits) encBool
  /-- `keyGen` is uniform strict PPT. -/
  keyGen_ppt : IsPPTOn encUnary (encProd encBits encBits) E.keyGen
  /-- `encaps` is uniform strict PPT. -/
  encaps_ppt : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => E.encaps p.1 p.2)
  /-- `decaps` is computable in deterministic polynomial time. -/
  decaps_poly : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => E.decaps n sk ct)
    (encKeyedInput encBits) (encSilentOption encBits)

/-- Purely syntactic fixed-width length contract for a `WordKEM` (no security or correctness). -/
structure WellFormed (E : WordKEM) : Prop where
  /-- Honest public keys have bit-length `pkLen n`. -/
  pk_length : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.1.length = E.pkLen n
  /-- Honest encapsulations produce `n`-bit keys and `ctLen n`-bit ciphertexts. -/
  encaps_length : ∀ n pk kc, pk.length = E.pkLen n →
    kc ∈ (ProbComp.eval (E.encaps n pk)).support → kc.1.length = n ∧ kc.2.length = E.ctLen n
  /-- Every accepted ciphertext in `ctSpace n` has bit-length `ctLen n`. -/
  ctSpace_length : ∀ n ct, E.ctSpace n ct = true → ct.length = E.ctLen n
  /-- Every non-rejected decapsulation output has bit-length `n`. -/
  decaps_length : ∀ n sk ct k, E.decaps n sk ct = some k → k.length = n

/-- Real post-challenge-only word-level IND-CCA experiment of `E` (`Encryption.kemCCARealGame`,
no pre-challenge decapsulation phase; full pre-challenge CCA2 is tracked in `#18317`). -/
abbrev ccaRealGame (E : WordKEM) (D : OracleDistinguisher) (n : ℕ) : ProbComp Bool :=
  kemCCARealGame E.ctSpace E.keyGen E.encaps E.decaps D n

/-- Ideal post-challenge-only word-level IND-CCA experiment of `E` (`Encryption.kemCCAIdealGame`,
no pre-challenge decapsulation phase; full pre-challenge CCA2 is tracked in `#18317`). -/
noncomputable abbrev ccaIdealGame (E : WordKEM) (keyLen : ℕ → ℕ) (D : OracleDistinguisher)
    (n : ℕ) : ProbComp Bool :=
  kemCCAIdealGame E.ctSpace keyLen E.keyGen E.encaps E.decaps D n

end WordKEM

/-- Left-keyed PRF view of `kdf : KDFInput → List Bool`. -/
def kdfLeft (kdf : KDFInput → List Bool) (key query : List Bool) : List Bool :=
  kdf ⟨key, query.take key.length, query.drop key.length⟩

/-- Right-keyed PRF view of `kdf : KDFInput → List Bool`. -/
def kdfRight (kdf : KDFInput → List Bool) (key query : List Bool) : List Bool :=
  kdf ⟨query.take key.length, key, query.drop key.length⟩

/-- `kdfLeft` recovers `kdf ⟨ssPQ, ssTrad, ctx⟩` when `ssPQ` and `ssTrad` have equal length. -/
@[simp, scoped grind =] theorem kdfLeft_append (kdf : KDFInput → List Bool)
    {ssPQ ssTrad ctx : List Bool} (hlen : ssTrad.length = ssPQ.length) :
    kdfLeft kdf ssPQ (ssTrad ++ ctx) = kdf ⟨ssPQ, ssTrad, ctx⟩ := by
  simp only [kdfLeft, ← hlen, List.take_left, List.drop_left]

/-- `kdfRight` recovers `kdf ⟨ssPQ, ssTrad, ctx⟩` when `ssPQ` and `ssTrad` have equal length. -/
@[simp, scoped grind =] theorem kdfRight_append (kdf : KDFInput → List Bool)
    {ssPQ ssTrad ctx : List Bool} (hlen : ssPQ.length = ssTrad.length) :
    kdfRight kdf ssTrad (ssPQ ++ ctx) = kdf ⟨ssPQ, ssTrad, ctx⟩ := by
  simp only [kdfRight, ← hlen, List.take_left, List.drop_left]

/-- Test whether a bit word is the canonical `encHybridCiphertext` encoding of a hybrid ciphertext.
-/
def isCanonicalHybridCT (w : List Bool) : Bool :=
  encHybridCiphertext (decHybridCiphertext.decode w) == w

/-- Every encoded `HybridCiphertext` passes `isCanonicalHybridCT`. -/
@[scoped grind =] theorem isCanonicalHybridCT_enc
    (ct : HybridCiphertext (List Bool) (List Bool)) :
    isCanonicalHybridCT (encHybridCiphertext ct) = true := by
  simp only [isCanonicalHybridCT, Decoder.decode_enc, beq_self_eq_true]

/-- Unified word-level hybrid KEM combining `kemPQ` and `kemTrad` through `kdf` and `ctx`. -/
def hybridWordKEM (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) : WordKEM where
  pkLen n := (encHybridPublicKey ⟨List.replicate (kemPQ.pkLen n) false,
    List.replicate (kemTrad.pkLen n) false⟩).length
  ctLen n := (encHybridCiphertext ⟨List.replicate (kemPQ.ctLen n) false,
    List.replicate (kemTrad.ctLen n) false⟩).length
  ctSpace n w :=
    let ct := decHybridCiphertext.decode w
    isCanonicalHybridCT w && kemPQ.ctSpace n ct.pq && kemTrad.ctSpace n ct.trad
  keyGen n := do
    let pq ← kemPQ.keyGen n
    let trad ← kemTrad.keyGen n
    return (encHybridPublicKey ⟨pq.1, trad.1⟩,
      encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩)
  encaps n pkWord := do
    let pk := decHybridPublicKey.decode pkWord
    let pq ← kemPQ.encaps n pk.pq
    let trad ← kemTrad.encaps n pk.trad
    return (kdf ⟨pq.1, trad.1, ctx ⟨n, pq.2, trad.2, pk.pq, pk.trad⟩⟩,
      encHybridCiphertext ⟨pq.2, trad.2⟩)
  decaps n skWord ctWord :=
    let sk := decHybridSecretKey.decode skWord
    let ct := decHybridCiphertext.decode ctWord
    if isCanonicalHybridCT ctWord && kemPQ.ctSpace n ct.pq && kemTrad.ctSpace n ct.trad then
      (kemPQ.decaps n sk.skPQ ct.pq).elim none fun ssPQ =>
        (kemTrad.decaps n sk.skTrad ct.trad).elim none fun ssTrad =>
          some (kdf ⟨ssPQ, ssTrad, ctx ⟨n, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad⟩⟩)
    else none

/-- QSF bit-level context `ctPQ ‖ ctTrad ‖ pkPQ ‖ pkTrad ‖ label n`. -/
def qsfWordContext (label : ℕ → List Bool) (c : ContextInput) : List Bool :=
  c.ct₁ ++ c.ct₂ ++ c.pk₁ ++ c.pk₂ ++ label c.secParam

/-- X-Wing bit-level context `ctTrad ‖ pkTrad ‖ xWingLabelBits`. -/
def xWingWordContext (c : ContextInput) : List Bool :=
  c.ct₂ ++ c.pk₂ ++ xWingLabelBits

/-- Word-level QSF hybrid KEM (`draft-irtf-cfrg-hybrid-kems`). -/
abbrev qsfWordKEM (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (label : ℕ → List Bool) : WordKEM :=
  hybridWordKEM kemPQ kemTrad kdf (qsfWordContext label)

/-- Word-level X-Wing hybrid KEM (`draft-connolly-cfrg-xwing-kem`, Section 5.1). -/
abbrev xWingWordKEM (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool) : WordKEM :=
  hybridWordKEM kemPQ kemTrad kdf xWingWordContext

/-- **Exact correctness of `hybridWordKEM`**. -/
theorem hybridWordKEM_correct {kemPQ kemTrad : WordKEM} (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (hPQ : kemPQ.Correct) (hTrad : kemTrad.Correct) :
    (hybridWordKEM kemPQ kemTrad kdf ctx).Correct := by
  intro n keys hkeys kc hkc
  supp_cases hkeys [hybridWordKEM] with ⟨kpq, hkpq, ktrad, hktrad, rfl⟩
  supp_cases hkc [hybridWordKEM, Decoder.decode_enc] with ⟨epq, hepq, etrad, hetrad, rfl⟩
  obtain ⟨hspPQ, hdecPQ⟩ := hPQ n kpq hkpq epq hepq
  obtain ⟨hspT, hdecT⟩ := hTrad n ktrad hktrad etrad hetrad
  simp only [hybridWordKEM, Decoder.decode_enc, isCanonicalHybridCT_enc, hspPQ, hspT,
    Bool.and_self, ↓reduceIte, hdecPQ, hdecT, Option.elim_some, and_self]

/-! ### Section 2: Certified `MAL-BIND-K-CT` Security of QSF from `CollisionResistant` -/

/-- Keyed word-level `MAL-BIND-K-CT` (`ct₁ ≠ ct₂` only, not `MAL-BIND-K-PK`; `#18317`) experiment
for `qsfWordKEM` under hash family `H`. -/
noncomputable def qsfWordMalBindKGame (kemPQ kemTrad : WordKEM)
    (H : List Bool → List Bool → List Bool) (label : ℕ → List Bool)
    (A : ℕ → List Bool → ProbComp (MalBindKClaim (List Bool) (List Bool))) (n : ℕ) :
    ProbComp Bool := do
  let hk ← BitString.sampleList n
  let claim ← A n hk
  return isMalBindKCollision
    ((qsfWordKEM kemPQ kemTrad (fun p => H hk (p.ss₁ ++ p.ss₂ ++ p.ctx)) label).toKEM n) claim

/-- Extract the QSF hash input `ssPQ ‖ ssTrad ‖ qsfWordContext …` from `(skWord, ctWord)`. -/
def extractQSFHashInput (kemPQ kemTrad : WordKEM) (label : ℕ → List Bool) (n : ℕ)
    (skWord ctWord : List Bool) : List Bool :=
  let sk := decHybridSecretKey.decode skWord
  let ct := decHybridCiphertext.decode ctWord
  (kemPQ.decaps n sk.skPQ ct.pq).elim [] fun ssPQ =>
    (kemTrad.decaps n sk.skTrad ct.trad).elim [] fun ssTrad =>
      ssPQ ++ ssTrad ++ qsfWordContext label ⟨n, ct.pq, ct.trad, sk.pkPQ, sk.pkTrad⟩

/-- Explicit certified collision-finder reduction from `MAL-BIND-K-CT` of `qsfWordKEM` to
`CollisionResistant H`. -/
def malBindKToCollisionFinder (kemPQ kemTrad : WordKEM) (label : ℕ → List Bool)
    (A : ℕ → List Bool → ProbComp (MalBindKClaim (List Bool) (List Bool))) : CollisionFinder :=
  fun n hk => do
    let claim ← A n hk
    return (extractQSFHashInput kemPQ kemTrad label n claim.sk₁ claim.ct₁,
      extractQSFHashInput kemPQ kemTrad label n claim.sk₂ claim.ct₂)

/-- **Uniform strict-PPT certificate** for `malBindKToCollisionFinder`. -/
theorem isPPT_malBindKToCollisionFinder {kemPQ kemTrad : WordKEM} {label : ℕ → List Bool}
    (hPQ : kemPQ.Efficient) (hTrad : kemTrad.Efficient)
    (hlabel : ComputableInPolyTime label encUnary encBits)
    {A : ℕ → List Bool → ProbComp (MalBindKClaim (List Bool) (List Bool))}
    (hA : IsPPT encMalBindKClaim A) :
    IsPPT (encProd encBits encBits) (malBindKToCollisionFinder kemPQ kemTrad label A) := by
  have _ := hPQ.decaps_poly
  have _ := hTrad.decaps_poly
  have _ : ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => extractQSFHashInput kemPQ kemTrad label n sk ct)
      (encKeyedInput encBits) encBits := by
    polytime [extractQSFHashInput, qsfWordContext]
  ppt [malBindKToCollisionFinder]

private theorem hybridWordKEM_toKEM_decaps_eq_some_iff {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool}
    {n : ℕ} {skWord ctWord k : List Bool} :
    ((hybridWordKEM kemPQ kemTrad kdf ctx).toKEM n).decaps skWord ctWord = some k ↔
      isCanonicalHybridCT ctWord = true ∧
      kemPQ.ctSpace n (decHybridCiphertext.decode ctWord).pq = true ∧
      kemTrad.ctSpace n (decHybridCiphertext.decode ctWord).trad = true ∧
      ∃ ssPQ ssTrad,
        kemPQ.decaps n (decHybridSecretKey.decode skWord).skPQ
          (decHybridCiphertext.decode ctWord).pq = some ssPQ ∧
        kemTrad.decaps n (decHybridSecretKey.decode skWord).skTrad
          (decHybridCiphertext.decode ctWord).trad = some ssTrad ∧
        kdf ⟨ssPQ, ssTrad, ctx ⟨n, (decHybridCiphertext.decode ctWord).pq,
          (decHybridCiphertext.decode ctWord).trad, (decHybridSecretKey.decode skWord).pkPQ,
          (decHybridSecretKey.decode skWord).pkTrad⟩⟩ = k := by
  simp only [WordKEM.toKEM, hybridWordKEM]
  split_ifs with hsp
  · simp only [Bool.and_eq_true] at hsp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hsp
    cases kemPQ.decaps n (decHybridSecretKey.decode skWord).skPQ
      (decHybridCiphertext.decode ctWord).pq <;>
      cases kemTrad.decaps n (decHybridSecretKey.decode skWord).skTrad
        (decHybridCiphertext.decode ctWord).trad <;> grind
  · simp only [false_iff]
    rintro ⟨h1, h2, h3, _⟩
    exact hsp (by simp only [h1, h2, h3, Bool.and_self])

private theorem isCollision_extractQSFHashInput_of_malBindK
    {kemPQ kemTrad : WordKEM} {H : List Bool → List Bool → List Bool} {label : ℕ → List Bool}
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed) (n : ℕ) (hk : List Bool)
    (claim : MalBindKClaim (List Bool) (List Bool))
    (hwin : isMalBindKCollision
      ((qsfWordKEM kemPQ kemTrad (fun p => H hk (p.ss₁ ++ p.ss₂ ++ p.ctx)) label).toKEM n) claim =
      true) :
    isCollision H (fun _ _ => true) n hk
      (extractQSFHashInput kemPQ kemTrad label n claim.sk₁ claim.ct₁)
      (extractQSFHashInput kemPQ kemTrad label n claim.sk₂ claim.ct₂) = true := by
  obtain ⟨hne, k, hd1, hd2⟩ := isMalBindKCollision_eq_true_iff.mp hwin
  obtain ⟨hcan1, hspP1, hspT1, s1, t1, hp1, ht1, hc1⟩ :=
    hybridWordKEM_toKEM_decaps_eq_some_iff.mp hd1
  obtain ⟨hcan2, hspP2, hspT2, s2, t2, hp2, ht2, hc2⟩ :=
    hybridWordKEM_toKEM_decaps_eq_some_iff.mp hd2
  rw [isCollision_eq_true_iff]
  refine ⟨rfl, rfl, ?_, by
    simp only [extractQSFHashInput, hp1, ht1, hp2, ht2, Option.elim_some]
    exact hc1.trans hc2.symm⟩
  simp only [extractQSFHashInput, hp1, ht1, hp2, ht2, Option.elim_some, qsfWordContext,
    List.append_assoc]
  intro heq
  obtain ⟨_, h1⟩ := List.append_inj heq
    ((hWF1.decaps_length _ _ _ _ hp1).trans (hWF1.decaps_length _ _ _ _ hp2).symm)
  obtain ⟨_, h2⟩ := List.append_inj h1
    ((hWF2.decaps_length _ _ _ _ ht1).trans (hWF2.decaps_length _ _ _ _ ht2).symm)
  obtain ⟨hctP, h3⟩ := List.append_inj h2
    ((hWF1.ctSpace_length _ _ hspP1).trans (hWF1.ctSpace_length _ _ hspP2).symm)
  obtain ⟨hctT, _⟩ := List.append_inj h3
    ((hWF2.ctSpace_length _ _ hspT1).trans (hWF2.ctSpace_length _ _ hspT2).symm)
  apply hne
  rw [← beq_iff_eq.mp hcan1, ← beq_iff_eq.mp hcan2, HybridCiphertext.ext hctP hctT]

/-- **Concrete `MAL-BIND-K-CT` reduction bound for `qsfWordKEM`** (`ct₁ ≠ ct₂` only, not
`MAL-BIND-K-PK`). -/
theorem succProbability_qsfWordMalBindKGame_le
    {kemPQ kemTrad : WordKEM} {H : List Bool → List Bool → List Bool} {label : ℕ → List Bool}
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (A : ℕ → List Bool → ProbComp (MalBindKClaim (List Bool) (List Bool))) (n : ℕ) :
    Experiment.succProbability (qsfWordMalBindKGame kemPQ kemTrad H label A n) ≤
      Experiment.succProbability
        (collisionGame H (fun _ _ => true) (malBindKToCollisionFinder kemPQ kemTrad label A) n) :=
  by
  apply Game.succProbability_mono
  simp only [qsfWordMalBindKGame, collisionGame, malBindKToCollisionFinder, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact Probability.PMF.bind_apply_mono_on_support _ true fun hk _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun claim _ => by
      by_cases hwin : isMalBindKCollision
          ((qsfWordKEM kemPQ kemTrad (fun p => H hk (p.ss₁ ++ p.ss₂ ++ p.ctx)) label).toKEM n)
          claim = true
      · rw [hwin, isCollision_extractQSFHashInput_of_malBindK hWF1 hWF2 n hk claim hwin]
      · simp only [Bool.eq_false_iff.mpr hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          zero_le]

/-- **Asymptotic `MAL-BIND-K-CT` security of `qsfWordKEM`**: under `CollisionResistant H` (with
zero security assumptions on either component KEM), every uniform strict-PPT adversary has
negligible `MAL-BIND-K-CT` (`ct₁ ≠ ct₂` only, not `MAL-BIND-K-PK`; `#18317`) advantage. -/
theorem qsfWordKEM_malBindK_of_collisionResistant
    {kemPQ kemTrad : WordKEM} {H : List Bool → List Bool → List Bool} {label : ℕ → List Bool}
    (hCR : CollisionResistant H) (hEff1 : kemPQ.Efficient) (hEff2 : kemTrad.Efficient)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hlabel : ComputableInPolyTime label encUnary encBits) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (qsfWordMalBindKGame kemPQ kemTrad H label A n))
      (fun _ _ => PMF.pure false)
      (IsPPT encMalBindKClaim) :=
  Game.Indistinguishable.of_negligible_succProbability fun A hA =>
    negligible_of_le
      (hCR.negligible _ (isPPT_malBindKToCollisionFinder hEff1 hEff2 hlabel hA))
      (succProbability_qsfWordMalBindKGame_le hWF1 hWF2 A)

/-! ### Section 3: Best-of-Both-Worlds IND-CCA Security via Five-Game Hop & Certified Reductions -/

/-- Context-binding condition for the `kem₁`-secure leg of `hybridWordKEM kem₁ kem₂ kdf ctx`:
distinct `kem₂` ciphertexts `ct₂ ≠ ct₂*` produce PRF queries `ss₂ ‖ ctx ⟨n, ct₁*, ct₂, pk₁, pk₂⟩`
distinct from the challenge query `ss₂* ‖ ctx ⟨n, ct₁*, ct₂*, pk₁, pk₂⟩`. -/
def CombinerDistinct (kem₁ kem₂ : WordKEM) (ctx : ContextInput → List Bool) : Prop :=
  ∀ n k1 k2, k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support →
    k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support →
    ∀ e1 e2, e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support →
    e2 ∈ (ProbComp.eval (kem₂.encaps n k2.1)).support →
    ∀ ct₂ ss₂, kem₂.ctSpace n ct₂ = true → ct₂ ≠ e2.2 → kem₂.decaps n k2.2 ct₂ = some ss₂ →
      ss₂ ++ ctx ⟨n, e1.2, ct₂, k1.1, k2.1⟩ ≠ e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩

/-- Swap the component fields of a `ContextInput`. -/
def swapContextInput (c : ContextInput) : ContextInput :=
  ⟨c.secParam, c.ct₂, c.ct₁, c.pk₂, c.pk₁⟩

/-- Swap the two shared secrets of a `KDFInput`. -/
private def swapKDFInput (p : KDFInput) : KDFInput :=
  ⟨p.ss₂, p.ss₁, p.ctx⟩

/-- `qsfWordContext` unconditionally satisfies `CombinerDistinct` on the PQ-secure leg. -/
theorem combinerDistinct_qsf_pq {kemPQ kemTrad : WordKEM} (label : ℕ → List Bool)
    (hWF2 : kemTrad.WellFormed) : CombinerDistinct kemPQ kemTrad (qsfWordContext label) := by
  intro n k1 k2 _ hk2 e1 e2 _ he2 ct₂ ss₂ hsp2 hne hdec2 heq
  obtain ⟨hss2Star, hct2Star⟩ := hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 hk2) he2
  simp only [qsfWordContext, List.append_assoc] at heq
  obtain ⟨_, h1⟩ := List.append_inj heq
    ((hWF2.decaps_length n k2.2 ct₂ ss₂ hdec2).trans hss2Star.symm)
  obtain ⟨_, h2⟩ := List.append_inj h1 rfl
  exact hne (List.append_inj h2 ((hWF2.ctSpace_length n ct₂ hsp2).trans hct2Star.symm)).1

/-- Swapped `qsfWordContext` unconditionally satisfies `CombinerDistinct` on the classical leg. -/
theorem combinerDistinct_qsf_trad {kemPQ kemTrad : WordKEM} (label : ℕ → List Bool)
    (hWF1 : kemPQ.WellFormed) :
    CombinerDistinct kemTrad kemPQ (qsfWordContext label ∘ swapContextInput) := by
  intro n k2 k1 _ hk1 e2 e1 _ he1 ct₁ ss₁ hsp1 hne hdec1 heq
  obtain ⟨hss1Star, hct1Star⟩ := hWF1.encaps_length n k1.1 e1 (hWF1.pk_length n k1 hk1) he1
  simp only [Function.comp_apply, swapContextInput, qsfWordContext, List.append_assoc] at heq
  obtain ⟨_, h1⟩ := List.append_inj heq
    ((hWF1.decaps_length n k1.2 ct₁ ss₁ hdec1).trans hss1Star.symm)
  exact hne (List.append_inj h1 ((hWF1.ctSpace_length n ct₁ hsp1).trans hct1Star.symm)).1

/-- `xWingWordContext` unconditionally satisfies `CombinerDistinct` on the ML-KEM-secure leg. -/
theorem combinerDistinct_xWing_pq {kemPQ kemTrad : WordKEM} (hWF2 : kemTrad.WellFormed) :
    CombinerDistinct kemPQ kemTrad xWingWordContext := by
  intro n k1 k2 _ hk2 e1 e2 _ he2 ct₂ ss₂ hsp2 hne hdec2 heq
  obtain ⟨hss2Star, hct2Star⟩ := hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 hk2) he2
  simp only [xWingWordContext, List.append_assoc] at heq
  obtain ⟨_, h1⟩ := List.append_inj heq
    ((hWF2.decaps_length n k2.2 ct₂ ss₂ hdec2).trans hss2Star.symm)
  exact hne (List.append_inj h1 ((hWF2.ctSpace_length n ct₂ hsp2).trans hct2Star.symm)).1

/-- Swapped `xWingWordContext` satisfies `CombinerDistinct` on the classical leg whenever `kemPQ`
satisfies unconditional (support-wide / perfect) honest-encapsulation ciphertext-key binding — a
hypothesis strictly stronger than computational `C2PRI` (for compressing KEMs with `|CT| > |K|`,
full computational `C2PRI` requires an additional computational collision-finding hop). -/
theorem combinerDistinct_xWing_trad_of_pqBind {kemPQ kemTrad : WordKEM}
    (hPQBind : ∀ n keys, keys ∈ (ProbComp.eval (kemPQ.keyGen n)).support →
      ∀ enc ∈ (ProbComp.eval (kemPQ.encaps n keys.1)).support,
      ∀ ct, kemPQ.ctSpace n ct = true → ct ≠ enc.2 → kemPQ.decaps n keys.2 ct ≠ some enc.1) :
    CombinerDistinct kemTrad kemPQ (xWingWordContext ∘ swapContextInput) := by
  intro n k2 k1 _ hk1 e2 e1 _ he1 ct₁ ss₁ hsp1 hne hdec1 heq
  simp only [Function.comp_apply, swapContextInput, xWingWordContext,
    List.append_cancel_right_eq] at heq
  exact hPQBind n k1 hk1 e1 he1 ct₁ hsp1 hne (heq ▸ hdec1)

/-- Stateless decapsulation handler for the left-component (`kem₁`) CCA reduction. -/
def hybridLeftCCAHandler (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (n : ℕ) (pk₁ ss₁Chal ct₁Star pk₂ sk₂ ct₂Star : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let ct := decHybridCiphertext.decode req.2
  if req.2 == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
      !(isCanonicalHybridCT req.2 && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then
    pure []
  else if ct.pq == ct₁Star then
    pure ((kem₂.decaps n sk₂ ct.trad).elim [] fun ss₂ =>
      encSilentOption encBits (some (kdf ⟨ss₁Chal, ss₂, ctx ⟨n, ct₁Star, ct.trad, pk₁, pk₂⟩⟩)))
  else do
    let reply ← List.take (n + 1) <$> ProbOracleComp.query ((), ct.pq)
    return encSilentOption encBits
      (((Decoder.option Decoder.bits).decode reply).elim none fun ss₁ =>
        (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
          some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩))

/-- Explicit `kem₁` post-challenge IND-CCA reduction for `hybridWordKEM kem₁ kem₂ kdf ctx`. -/
noncomputable def hybridToLeftKEMCCA (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (showReal : Bool) (A : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n input => do
    let (pk₁, ss₁Chal, ct₁Star) := decKEMChallenge.decode input
    let k2 ← ProbOracleComp.sample (kem₂.keyGen n)
    let e2 ← ProbOracleComp.sample (kem₂.encaps n k2.1)
    let kStar ← ProbOracleComp.sample
      (if showReal then pure (kdf ⟨ss₁Chal, e2.1, ctx ⟨n, ct₁Star, e2.2, pk₁, k2.1⟩⟩)
       else BitString.sampleList (outLen n))
    let chal := encKEMChallenge (encHybridPublicKey ⟨pk₁, k2.1⟩,
      (kStar, encHybridCiphertext ⟨ct₁Star, e2.2⟩))
    ProbOracleComp.simulate
      (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n pk₁ ss₁Chal ct₁Star k2.1 k2.2 e2.2) (A n chal)

/-- Stateless decapsulation handler for the left-PRF (`kdfLeft kdf`) reduction. -/
def hybridLeftPRFHandler (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (pk₁ sk₁ ct₁Star pk₂ sk₂ ct₂Star : List Bool) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let ct := decHybridCiphertext.decode req.2
  if req.2 == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
      !(isCanonicalHybridCT req.2 && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then
    pure []
  else if ct.pq == ct₁Star then
    (kem₂.decaps n sk₂ ct.trad).elim (pure []) fun ss₂ => do
      let k ← List.take (outLen n) <$>
        ProbOracleComp.query ((), ss₂ ++ ctx ⟨n, ct₁Star, ct.trad, pk₁, pk₂⟩)
      return encSilentOption encBits (some k)
  else
    pure (encSilentOption encBits
      ((kem₁.decaps n sk₁ ct.pq).elim none fun ss₁ =>
        (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
          some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩)))

/-- Post-encapsulation body of `hybridToLeftPRF`, computing the challenge key via the PRF oracle
(`showReal = true`) or uniform sampling (`showReal = false`) and simulating `A`. -/
noncomputable def hybridToLeftPRFBody (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (showReal : Bool) (A : OracleDistinguisher)
    (n : ℕ) (pk₁ sk₁ ct₁ pk₂ sk₂ ss₂ ct₂ : List Bool) : FunctionOracleComp Unit Bool :=
  if showReal then do
    let kStar ← List.take (outLen n) <$>
      ProbOracleComp.query ((), ss₂ ++ ctx ⟨n, ct₁, ct₂, pk₁, pk₂⟩)
    ProbOracleComp.simulate
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n pk₁ sk₁ ct₁ pk₂ sk₂ ct₂)
      (A n (encKEMChallenge (encHybridPublicKey ⟨pk₁, pk₂⟩,
        (kStar, encHybridCiphertext ⟨ct₁, ct₂⟩))))
  else do
    let kStar ← ProbOracleComp.sample (BitString.sampleList (outLen n))
    ProbOracleComp.simulate
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n pk₁ sk₁ ct₁ pk₂ sk₂ ct₂)
      (A n (encKEMChallenge (encHybridPublicKey ⟨pk₁, pk₂⟩,
        (kStar, encHybridCiphertext ⟨ct₁, ct₂⟩))))

/-- Explicit left-PRF distinguisher for `hybridWordKEM kem₁ kem₂ kdf ctx`. -/
noncomputable def hybridToLeftPRF (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (showReal : Bool) (A : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let k1 ← ProbOracleComp.sample (kem₁.keyGen n)
    let k2 ← ProbOracleComp.sample (kem₂.keyGen n)
    let e1 ← ProbOracleComp.sample (kem₁.encaps n k1.1)
    let e2 ← ProbOracleComp.sample (kem₂.encaps n k2.1)
    hybridToLeftPRFBody kem₁ kem₂ kdf ctx outLen showReal A n
      k1.1 k1.2 e1.2 k2.1 k2.2 e2.1 e2.2

/-- Swap the PQ and classical components of a canonical hybrid ciphertext word. -/
def swapHybridCTWord (w : List Bool) : List Bool :=
  if isCanonicalHybridCT w then
    let ct := decHybridCiphertext.decode w
    encHybridCiphertext ⟨ct.trad, ct.pq⟩
  else w

/-- Swapping a canonical hybrid ciphertext word exchanges its `pq` and `trad` components. -/
@[scoped grind =] theorem swapHybridCTWord_enc (ct₁ ct₂ : List Bool) :
    swapHybridCTWord (encHybridCiphertext ⟨ct₁, ct₂⟩) = encHybridCiphertext ⟨ct₂, ct₁⟩ := by
  simp only [swapHybridCTWord, isCanonicalHybridCT_enc, ↓reduceIte, Decoder.decode_enc]

/-- Certified symmetry adapter swapping the two hybrid KEM components for an IND-CCA adversary. -/
def swapHybridAdversary (outLen : ℕ → ℕ) (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n input =>
    let (pkWord, k, ctWord) := decKEMChallenge.decode input
    let pk := decHybridPublicKey.decode pkWord
    let ct := decHybridCiphertext.decode ctWord
    let chal := encKEMChallenge (encHybridPublicKey ⟨pk.trad, pk.pq⟩,
      (k, encHybridCiphertext ⟨ct.trad, ct.pq⟩))
    ProbOracleComp.simulate
      (fun (req : Unit × List Bool) =>
        List.take (outLen n + 1) <$> ProbOracleComp.query ((), swapHybridCTWord req.2))
      (A n chal)

@[local fun_prop]
private theorem isOraclePPTOn_simulate_leftCCA {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {pk₁ ss₁ ct₁ pk₂ sk₂ ct₂ : α → List Bool}
    {prog : α → FunctionOracleComp Unit Bool}
    (hn : ComputableInPolyTime n input encUnary) (hpk₁ : ComputableInPolyTime pk₁ input encBits)
    (hss₁ : ComputableInPolyTime ss₁ input encBits) (hct₁ : ComputableInPolyTime ct₁ input encBits)
    (hpk₂ : ComputableInPolyTime pk₂ input encBits) (hsk₂ : ComputableInPolyTime sk₂ input encBits)
    (hct₂ : ComputableInPolyTime ct₂ input encBits) (hprog : IsOraclePPTOn input encBool prog) :
    IsOraclePPTOn input encBool (fun a => ProbOracleComp.simulate
      (hybridLeftCCAHandler kem₁ kem₂ kdf ctx (n a) (pk₁ a) (ss₁ a) (ct₁ a) (pk₂ a) (sk₂ a) (ct₂ a))
      (prog a)) := by
  have _ := hEff1.ctSpace_poly
  have _ := hEff2.ctSpace_poly
  have _ := hEff2.decaps_poly
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  exact hprog.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit) .id'
    (by ppt [hybridLeftCCAHandler, isCanonicalHybridCT])

/-- **Uniform strict oracle-PPT certificate** for `hybridToLeftKEMCCA`. -/
theorem isOraclePPT_hybridToLeftKEMCCA {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) := by
  have _ := hEff2.keyGen_ppt
  have _ := hEff2.encaps_ppt
  have _ := hA.on
  unfold hybridToLeftKEMCCA
  cases showReal <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ppt

@[local fun_prop]
private theorem isOraclePPTOn_simulate_leftPRF {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hctSp1 : ComputableInPolyTime (fun p : ℕ × List Bool => kem₁.ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hdec1 : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => kem₁.decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hctSp2 : ComputableInPolyTime (fun p : ℕ × List Bool => kem₂.ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hdec2 : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => kem₂.decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {pk₁ sk₁ ct₁ pk₂ sk₂ ct₂ : α → List Bool}
    {prog : α → FunctionOracleComp Unit Bool}
    (hn : ComputableInPolyTime n input encUnary) (hpk₁ : ComputableInPolyTime pk₁ input encBits)
    (hsk₁ : ComputableInPolyTime sk₁ input encBits) (hct₁ : ComputableInPolyTime ct₁ input encBits)
    (hpk₂ : ComputableInPolyTime pk₂ input encBits) (hsk₂ : ComputableInPolyTime sk₂ input encBits)
    (hct₂ : ComputableInPolyTime ct₂ input encBits) (hprog : IsOraclePPTOn input encBool prog) :
    IsOraclePPTOn input encBool (fun a => ProbOracleComp.simulate
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen (n a) (pk₁ a) (sk₁ a) (ct₁ a)
        (pk₂ a) (sk₂ a) (ct₂ a))
      (prog a)) :=
  hprog.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit) .id'
    (by ppt [hybridLeftPRFHandler, isCanonicalHybridCT])

@[local fun_prop]
private theorem isOraclePPTOn_hybridToLeftPRFBody {kem₁ kem₂ : WordKEM}
    {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hctSp1 : ComputableInPolyTime (fun p : ℕ × List Bool => kem₁.ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hdec1 : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => kem₁.decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hctSp2 : ComputableInPolyTime (fun p : ℕ × List Bool => kem₂.ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hdec2 : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => kem₂.decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : OracleDistinguisher}
    (hA : IsOraclePPTOn (encProd encUnary encBits) encBool (fun p => A p.1 p.2))
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {pk₁ sk₁ ct₁ pk₂ sk₂ ss₂ ct₂ : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hpk₁ : ComputableInPolyTime pk₁ input encBits)
    (hsk₁ : ComputableInPolyTime sk₁ input encBits) (hct₁ : ComputableInPolyTime ct₁ input encBits)
    (hpk₂ : ComputableInPolyTime pk₂ input encBits) (hsk₂ : ComputableInPolyTime sk₂ input encBits)
    (hss₂ : ComputableInPolyTime ss₂ input encBits)
    (hct₂ : ComputableInPolyTime ct₂ input encBits) :
    IsOraclePPTOn input encBool (fun a => hybridToLeftPRFBody kem₁ kem₂ kdf ctx outLen showReal A
      (n a) (pk₁ a) (sk₁ a) (ct₁ a) (pk₂ a) (sk₂ a) (ss₂ a) (ct₂ a)) := by
  cases showReal <;> simp only [hybridToLeftPRFBody, ↓reduceIte, Bool.false_eq_true] <;> ppt

/-- **Uniform strict oracle-PPT certificate** for `hybridToLeftPRF`. -/
theorem isOraclePPT_hybridToLeftPRF {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen showReal A) := by
  have _ := hEff1.keyGen_ppt
  have _ := hEff1.encaps_ppt
  have _ := hEff2.keyGen_ppt
  have _ := hEff2.encaps_ppt
  realize_ppt [hybridToLeftPRF]

/-- **Uniform strict oracle-PPT certificate** for `swapHybridAdversary`. -/
theorem isOraclePPT_swapHybridAdversary {outLen : ℕ → ℕ}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (swapHybridAdversary outLen A) := by
  have _ : ComputableInPolyTime swapHybridCTWord encBits encBits := by
    polytime [swapHybridCTWord, isCanonicalHybridCT]
  exact (hA.on.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (prepare := fun p : ℕ × List Bool =>
      let (pkWord, k, ctWord) := decKEMChallenge.decode p.2
      let pk := decHybridPublicKey.decode pkWord
      let ct := decHybridCiphertext.decode ctWord
      (p.1, encKEMChallenge (encHybridPublicKey ⟨pk.trad, pk.pq⟩,
        (k, encHybridCiphertext ⟨ct.trad, ct.pq⟩))))
    (by polytime) (by ppt)).isOraclePPT

/-! #### Exact Five-Game Hops and Random-Function Puncturing Involution -/

private theorem kemCCAContinuation_eq_run (ctSpace : ℕ → List Bool → Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (D : OracleDistinguisher) (n : ℕ) (sk pk k ct : List Bool) :
    ProbComp.eval (kemCCAContinuation ctSpace decaps D n sk pk k ct) =
      ProbComp.eval ((D n (encKEMChallenge (pk, (k, ct)))).run fun req =>
        pure (if req.2 == ct then []
          else encSilentOption encBits (if ctSpace n req.2 then decaps n sk req.2 else none))) := by
  let f : Unit × List Bool → List Bool := fun req =>
    if req.2 == ct then []
    else encSilentOption encBits (if ctSpace n req.2 then decaps n sk req.2 else none)
  have hfn : (fun (q : Unit × List Bool) (state : Unit) =>
      ProbComp.eval (if (q.2 == ct) = true then pure ([], state)
        else pure (encSilentOption encBits
          (if ctSpace n q.2 = true then decaps n sk q.2 else none), state))) =
      fun q state => PMF.pure (f q, state) := by
    funext q state
    dsimp only [f]
    split_ifs <;> rfl
  simp only [kemCCAContinuation, cca2Phase2Oracle, encKEMChallenge, runWith_norm, pmf_norm, hfn,
    ProbOracleComp.runWith_pure_state, PMF.bind_map, Function.comp_def, PMF.bind_pure]
  rfl

private theorem eval_kemCCARealGame_eq_run (E : WordKEM) (D : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (E.ccaRealGame D n) =
      ProbComp.eval (do
        let keys ← E.keyGen n
        let enc ← E.encaps n keys.1
        (D n (encKEMChallenge (keys.1, (enc.1, enc.2)))).run fun req =>
          pure (if req.2 == enc.2 then []
            else encSilentOption encBits
              (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))) := by
  simp only [WordKEM.ccaRealGame, kemCCARealGame, kemRealGameWith, ProbComp.eval_bind]
  peel_binds keys enc
  exact kemCCAContinuation_eq_run E.ctSpace E.decaps D n keys.2 keys.1 enc.1 enc.2

private theorem eval_kemCCAIdealGame_eq_run (E : WordKEM) (keyLen : ℕ → ℕ)
    (D : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (E.ccaIdealGame keyLen D n) =
      ProbComp.eval (do
        let keys ← E.keyGen n
        let enc ← E.encaps n keys.1
        let kIdeal ← BitString.sampleList (keyLen n)
        (D n (encKEMChallenge (keys.1, (kIdeal, enc.2)))).run fun req =>
          pure (if req.2 == enc.2 then []
            else encSilentOption encBits
              (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))) := by
  simp only [WordKEM.ccaIdealGame, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith,
    ProbComp.eval_bind]
  peel_binds keys enc kIdeal
  exact kemCCAContinuation_eq_run E.ctSpace E.decaps D n keys.2 keys.1 kIdeal enc.2

private theorem eval_kemCCAGame_eq_run (E : WordKEM) (keyLen : ℕ → ℕ) (isReal : Bool)
    (D : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (if isReal then E.ccaRealGame D n else E.ccaIdealGame keyLen D n) =
      ProbComp.eval (do
        let keys ← E.keyGen n
        let enc ← E.encaps n keys.1
        (if isReal then pure enc.1 else BitString.sampleList (keyLen n)) >>= fun kStar =>
          (D n (encKEMChallenge (keys.1, (kStar, enc.2)))).run fun req =>
            pure (if req.2 == enc.2 then []
              else encSilentOption encBits
                (if E.ctSpace n req.2 then E.decaps n keys.2 req.2 else none))) := by
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_kemCCAIdealGame_eq_run]
  · simp only [↓reduceIte, pure_bind, eval_kemCCARealGame_eq_run]

private theorem eval_uniform_randomFunction_punctured {m w : ℕ} (xStar : BitString m)
    (body : List Bool → FunctionOracleComp Unit Bool)
    (hAvoid : ∀ (val : List Bool) (table : BitString m → BitString w) (y : BitString w),
      (body val).run
          (fun req => pure (randomFunctionOracle m (Function.update table xStar y) req.2))
        = (body val).run (fun req => pure (randomFunctionOracle m table req.2))) :
    ProbComp.eval (do
        let table ← ProbComp.uniform (BitString m → BitString w)
        (body (List.ofFn (table xStar))).run
          fun req => pure (randomFunctionOracle m table req.2)) =
      ProbComp.eval (do
        let table ← ProbComp.uniform (BitString m → BitString w)
        let kRand ← BitString.sampleList w
        (body kRand).run
          fun req => pure (randomFunctionOracle m table req.2)) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map, Function.comp_def]
  rw [← Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => xStar) (fun _ _ => rfl)]
  refine PMF.bind_congr_on_support _ _ _ fun table _ =>
    PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  rw [Function.update_self, hAvoid]

section FiveGameHops

variable {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool}
variable {inLen outLen : ℕ → ℕ}

private abbrev CtxLenSpec (kem₁ kem₂ : WordKEM) (ctx : ContextInput → List Bool)
    (inLen : ℕ → ℕ) : Prop :=
  ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
    c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
    c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam

private theorem query_length_of_ctxLenSpec (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    {n : ℕ} {ss ct₁ ct₂ pk₁ pk₂ : List Bool}
    (hss : ss.length = n) (hct1 : ct₁.length = kem₁.ctLen n)
    (hct2 : ct₂.length = kem₂.ctLen n) (hpk1 : pk₁.length = kem₁.pkLen n)
    (hpk2 : pk₂.length = kem₂.pkLen n) :
    (ss ++ ctx ⟨n, ct₁, ct₂, pk₁, pk₂⟩).length = inLen n := by
  rw [List.length_append, hss, Nat.add_comm]
  exact hctxLen ⟨n, ct₁, ct₂, pk₁, pk₂⟩ hct1 hct2 hpk1 hpk2

private theorem challenge_query_length (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) {n : ℕ} {k1 k2 e1 e2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (he2 : e2 ∈ (ProbComp.eval (kem₂.encaps n k2.1)).support) :
    (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩).length = inLen n := by
  have hpk1 := hWF1.pk_length n k1 hk1
  have hpk2 := hWF2.pk_length n k2 hk2
  obtain ⟨_, hct1⟩ := hWF1.encaps_length n k1.1 e1 hpk1 he1
  obtain ⟨hss2, hct2⟩ := hWF2.encaps_length n k2.1 e2 hpk2 he2
  exact query_length_of_ctxLenSpec hctxLen hss2 hct1 hct2 hpk1 hpk2

private theorem kdf_length_of_kdfLeft
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    {n : ℕ} {ss₁ ss₂ c : List Bool} (h1 : ss₁.length = n) (h2 : ss₂.length = n)
    (hq : (ss₂ ++ c).length = inLen n) :
    (kdf ⟨ss₁, ss₂, c⟩).length = outLen n := by
  rw [← kdfLeft_append kdf (h2.trans h1.symm)]
  simpa only [h1] using hkdfLen ss₁ _ (h1.symm ▸ hq)

private theorem computableInPolyTime_inLen_of_ctxLenSpec
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) :
    ComputableInPolyTime inLen encUnary encUnary := by
  have _ := hEff1.ctLen_poly
  have _ := hEff2.ctLen_poly
  have _ := hEff1.pkLen_poly
  have _ := hEff2.pkLen_poly
  have hEq : inLen = fun n => (ctx ⟨n, List.replicate (kem₁.ctLen n) false,
      List.replicate (kem₂.ctLen n) false, List.replicate (kem₁.pkLen n) false,
      List.replicate (kem₂.pkLen n) false⟩).length + n :=
    funext fun n => (hctxLen ⟨n, List.replicate (kem₁.ctLen n) false,
      List.replicate (kem₂.ctLen n) false, List.replicate (kem₁.pkLen n) false,
      List.replicate (kem₂.pkLen n) false⟩ List.length_replicate List.length_replicate
      List.length_replicate List.length_replicate).symm
  rw [hEq]
  have hbuild : ComputableInPolyTime (fun n => ctx ⟨n, List.replicate (kem₁.ctLen n) false,
      List.replicate (kem₂.ctLen n) false, List.replicate (kem₁.pkLen n) false,
      List.replicate (kem₂.pkLen n) false⟩) encUnary encBits := by
    polytime
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.length_bits_comp hbuild).prod ComputableInPolyTime.id')

private theorem hybrid_valid_of_not_bad {b0 b1 b2 b3 : Bool}
    (h : ¬((b0 || !(b1 && b2 && b3)) = true)) :
    b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all

private theorem run_hybridLeftCCAHandler (hWF1 : kem₁.WellFormed) (n : ℕ)
    (pk₁ sk₁ ss₁Chal ct₁Star pk₂ sk₂ ct₂Star : List Bool) (req : Unit × List Bool) :
    (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n pk₁ ss₁Chal ct₁Star pk₂ sk₂ ct₂Star req).run
        (fun q => pure (if q.2 == ct₁Star then []
          else encSilentOption encBits
            (if kem₁.ctSpace n q.2 then kem₁.decaps n sk₁ q.2 else none))) =
      pure (let ct := decHybridCiphertext.decode req.2
        if req.2 == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩ ||
            !(isCanonicalHybridCT req.2 && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then []
        else if ct.pq == ct₁Star then
          (kem₂.decaps n sk₂ ct.trad).elim [] fun ss₂ => encSilentOption encBits
            (some (kdf ⟨ss₁Chal, ss₂, ctx ⟨n, ct₁Star, ct.trad, pk₁, pk₂⟩⟩))
        else encSilentOption encBits
          ((kem₁.decaps n sk₁ ct.pq).elim none fun ss₁ =>
            (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
              some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩))) := by
  simp only [hybridLeftCCAHandler]
  split_ifs with hbad hpq
  · rfl
  · rfl
  · obtain ⟨_, _, hsp1, _⟩ := hybrid_valid_of_not_bad hbad
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, map_pure, pure_bind, hpq, hsp1, Bool.false_eq_true, ↓reduceIte]
    have hlen : (encSilentOption encBits
        (kem₁.decaps n sk₁ (decHybridCiphertext.decode req.2).pq)).length ≤ n + 1 := by
      cases hd : kem₁.decaps n sk₁ (decHybridCiphertext.decode req.2).pq with
      | none => simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
      | some k =>
        simp only [encSilentOption_some, encBits_apply, List.length_cons,
          hWF1.decaps_length n sk₁ _ k hd, le_rfl]
    rw [List.take_of_length_le hlen, Decoder.decode_enc]

private theorem leftCCA_oracle_eq_hybrid (hWF1 : kem₁.WellFormed) (n : ℕ)
    (pk₁ sk₁ ss₁ ct₁ pk₂ sk₂ ct₂ : List Bool) (hdec1 : kem₁.decaps n sk₁ ct₁ = some ss₁)
    (req : Unit × List Bool) :
    (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n pk₁ ss₁ ct₁ pk₂ sk₂ ct₂ req).run
        (fun q => pure (if q.2 == ct₁ then []
          else encSilentOption encBits
            (if kem₁.ctSpace n q.2 then kem₁.decaps n sk₁ q.2 else none))) =
      pure (if req.2 == encHybridCiphertext ⟨ct₁, ct₂⟩ then []
        else encSilentOption encBits
          (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
            (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
              (encHybridSecretKey ⟨sk₁, sk₂, pk₁, pk₂⟩) req.2
          else none)) := by
  rw [run_hybridLeftCCAHandler hWF1]
  simp only [hybridWordKEM, Decoder.decode_enc]
  by_cases hct : (req.2 == encHybridCiphertext ⟨ct₁, ct₂⟩) = true
  · simp only [hct, Bool.true_or, ↓reduceIte]
  · simp only [hct, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hvalid : (isCanonicalHybridCT req.2 &&
        kem₁.ctSpace n (decHybridCiphertext.decode req.2).pq &&
        kem₂.ctSpace n (decHybridCiphertext.decode req.2).trad) = true
    · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hpq : ((decHybridCiphertext.decode req.2).pq == ct₁) = true
      · simp only [↓reduceIte, beq_iff_eq.mp hpq, beq_self_eq_true, hdec1, Option.elim_some]
        cases kem₂.decaps n sk₂ (decHybridCiphertext.decode req.2).trad <;>
          simp only [Option.elim_none, Option.elim_some, encSilentOption_none]
      · simp only [hpq, Bool.false_eq_true, ↓reduceIte]
    · simp only [hvalid, Bool.not_false, Bool.false_eq_true, ↓reduceIte, encSilentOption_none]

private theorem hybridWordKEM_keyGen_eq (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (n : ℕ) :
    (hybridWordKEM kem₁ kem₂ kdf ctx).keyGen n = (do
      let pq ← kem₁.keyGen n
      let trad ← kem₂.keyGen n
      return (encHybridPublicKey ⟨pq.1, trad.1⟩,
        encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩)) := rfl

private theorem hybridWordKEM_encaps_eq (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (n : ℕ) (pk1 pk2 : List Bool) :
    (hybridWordKEM kem₁ kem₂ kdf ctx).encaps n (encHybridPublicKey ⟨pk1, pk2⟩) = (do
      let pq ← kem₁.encaps n pk1
      let trad ← kem₂.encaps n pk2
      return (kdf ⟨pq.1, trad.1, ctx ⟨n, pq.2, trad.2, pk1, pk2⟩⟩,
        encHybridCiphertext ⟨pq.2, trad.2⟩)) := by
  simp only [hybridWordKEM, Decoder.decode_enc]

private theorem eval_kemCCARealGame_hybridToLeftKEMCCA (hWF1 : kem₁.WellFormed)
    (hCorr1 : kem₁.Correct) (showReal : Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (kem₁.ccaRealGame
      (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) n) =
      ProbComp.eval (if showReal then (hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame A n
        else (hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen A n) := by
  rw [eval_kemCCARealGame_eq_run, eval_kemCCAGame_eq_run, hybridWordKEM_keyGen_eq]
  simp only [hybridToLeftKEMCCA, Decoder.decode_enc, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  peel_binds k1 k2
  rw [hybridWordKEM_encaps_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds e1 e2 kStar
  rw [ProbOracleComp.run_simulate]
  congr 2
  exact funext (leftCCA_oracle_eq_hybrid hWF1 n k1.1 k1.2 e1.1 e1.2 k2.1 k2.2 e2.2
    (hCorr1 n k1 k1_mem e1 e1_mem).2)

private theorem leftCCA_ideal_handler_eq_prfReal (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (n : ℕ) (pk₁ sk₁ ss₁ ct₁ pk₂ sk₂ ct₂ : List Bool)
    (hpk1 : pk₁.length = kem₁.pkLen n) (hpk2 : pk₂.length = kem₂.pkLen n)
    (hct1 : ct₁.length = kem₁.ctLen n) (hss₁ : ss₁.length = n) (req : Unit × List Bool) :
    (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n pk₁ ss₁ ct₁ pk₂ sk₂ ct₂ req).run
        (fun q => pure (if q.2 == ct₁ then []
          else encSilentOption encBits
            (if kem₁.ctSpace n q.2 then kem₁.decaps n sk₁ q.2 else none))) =
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n pk₁ sk₁ ct₁ pk₂ sk₂ ct₂ req).run
        (fun q => pure (prfOracle (kdfLeft kdf) (inLen n) ss₁ q.2)) := by
  rw [run_hybridLeftCCAHandler hWF1]
  simp only [hybridLeftPRFHandler]
  split_ifs with hbad hpq
  · rfl
  · cases hdec2 : kem₂.decaps n sk₂ (decHybridCiphertext.decode req.2).trad with
    | none => rfl
    | some ss₂ =>
      obtain ⟨_, _, _, hsp2⟩ := hybrid_valid_of_not_bad hbad
      have hss2Len := hWF2.decaps_length n sk₂ _ ss₂ hdec2
      have hqLen := query_length_of_ctxLenSpec hctxLen hss2Len hct1
        (hWF2.ctSpace_length n _ hsp2) hpk1 hpk2
      have hout := kdf_length_of_kdfLeft hkdfLen hss₁ hss2Len hqLen
      simp only [Option.elim_some, ProbOracleComp.run_bind, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, prfOracle, hqLen,
        ↓reduceIte, kdfLeft_append kdf (hss2Len.trans hss₁.symm), List.take_of_length_le hout.le]
  · rfl

private theorem eval_kemCCAIdealGame_hybridToLeftKEMCCA_eq_prfReal
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (showReal : Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (kem₁.ccaIdealGame id
      (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) n) =
      ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
        (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen showReal A) n) := by
  rw [eval_kemCCAIdealGame_eq_run]
  simp only [prfRealGame, hybridToLeftKEMCCA, hybridToLeftPRF, hybridToLeftPRFBody,
    Decoder.decode_enc, id_eq, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind]
  peel_binds k1 e1 ss₁ k2 e2
  have hss₁Len : ss₁.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ ss₁_mem)
  have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
  have hpk1 := hWF1.pk_length n k1 k1_mem
  have hpk2 := hWF2.pk_length n k2 k2_mem
  obtain ⟨_, hct1⟩ := hWF1.encaps_length n k1.1 e1 hpk1 e1_mem
  cases showReal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_simulate, ProbComp.eval_bind]
    congr 1
    funext kStar
    congr 2
    exact funext (leftCCA_ideal_handler_eq_prfReal hWF1 hWF2 hctxLen hkdfLen n k1.1 k1.2 ss₁
      e1.2 k2.1 k2.2 e2.2 hpk1 hpk2 hct1 hss₁Len)
  | true =>
    have hss2Star := (hWF2.encaps_length n k2.1 e2 hpk2 e2_mem).1
    have hout := kdf_length_of_kdfLeft hkdfLen hss₁Len hss2Star hqLenStar
    simp only [↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_simulate, ProbComp.eval_pure, PMF.pure_bind,
      map_pure, pure_bind, prfOracle, hqLenStar, kdfLeft_append kdf (hss2Star.trans hss₁Len.symm),
      List.take_of_length_le hout.le]
    congr 2
    exact funext (leftCCA_ideal_handler_eq_prfReal hWF1 hWF2 hctxLen hkdfLen n k1.1 k1.2 ss₁
      e1.2 k2.1 k2.2 e2.2 hpk1 hpk2 hct1 hss₁Len)

private theorem leftPRFHandler_avoids_xStar (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) (n : ℕ) {k1 k2 e1 e2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (he2 : e2 ∈ (ProbComp.eval (kem₂.encaps n k2.1)).support)
    (hqLenStar : (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩).length = inLen n)
    (table : BitString (inLen n) → BitString (outLen n)) (y : BitString (outLen n))
    (req : Unit × List Bool) :
    (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 req).run
        (fun q => pure (randomFunctionOracle (inLen n)
          (Function.update table
            (BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)) y) q.2)) =
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 req).run
        (fun q => pure (randomFunctionOracle (inLen n) table q.2)) := by
  simp only [hybridLeftPRFHandler]
  split_ifs with hbad hpq
  · rfl
  · cases hdec2 : kem₂.decaps n k2.2 (decHybridCiphertext.decode req.2).trad with
    | none => rfl
    | some ss₂ =>
      obtain ⟨hnotChal, hcan, _, hsp2⟩ := hybrid_valid_of_not_bad hbad
      have hct2Ne : (decHybridCiphertext.decode req.2).trad ≠ e2.2 := fun hEq => by
        have hEqW : req.2 = encHybridCiphertext ⟨e1.2, e2.2⟩ :=
          (beq_iff_eq.mp hcan).symm.trans
            (congrArg encHybridCiphertext (HybridCiphertext.ext (beq_iff_eq.mp hpq) hEq))
        simp only [hEqW, beq_self_eq_true, reduceCtorEq] at hnotChal
      have hpk1 := hWF1.pk_length n k1 hk1
      have hqLen := query_length_of_ctxLenSpec hctxLen (hWF2.decaps_length _ _ _ _ hdec2)
        (hWF1.encaps_length n k1.1 e1 hpk1 he1).2 (hWF2.ctSpace_length _ _ hsp2)
        hpk1 (hWF2.pk_length n k2 hk2)
      have hNeBit : BitString.ofList (inLen n)
          (ss₂ ++ ctx ⟨n, e1.2, (decHybridCiphertext.decode req.2).trad, k1.1, k2.1⟩) ≠
          BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩) := fun hEq =>
        hDist n k1 k2 hk1 hk2 e1 e2 he1 he2 _ ss₂ hsp2 hct2Ne hdec2 (by
          simpa only [BitString.ofFn_ofList hqLen, BitString.ofFn_ofList hqLenStar] using
            congrArg List.ofFn hEq)
      simp only [Option.elim_some, ProbOracleComp.run_bind, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind,
        randomFunctionOracle, hqLen, ↓reduceIte, Function.update_of_ne hNeBit]
  · rfl

private theorem eval_prfIdealGame_hybridToLeftPRF_true_eq_false
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGame inLen outLen
      (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen true A) n) =
      ProbComp.eval (prfIdealGame inLen outLen
        (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen false A) n) := by
  simp only [prfIdealGame, hybridToLeftPRF, hybridToLeftPRFBody, ↓reduceIte, Bool.false_eq_true,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  pmf_hoist (ProbComp.eval (kem₁.keyGen n))
  pmf_hoist (ProbComp.eval (kem₂.keyGen n))
  peel_binds k2 k1
  pmf_hoist (ProbComp.eval (kem₁.encaps n k1.1))
  pmf_hoist (ProbComp.eval (kem₂.encaps n k2.1))
  peel_binds e2 e1
  have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
  let xStar := BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)
  let body (kStar : List Bool) : FunctionOracleComp Unit Bool :=
    ProbOracleComp.simulate
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2)
      (A n (encKEMChallenge (encHybridPublicKey ⟨k1.1, k2.1⟩,
        (kStar, encHybridCiphertext ⟨e1.2, e2.2⟩))))
  simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_pure, map_pure,
    PMF.pure_bind, randomFunctionOracle, hqLenStar, ↓reduceIte,
    List.take_of_length_le (by simp only [List.length_ofFn, le_rfl] :
      (List.ofFn (_ : BitString (outLen n))).length ≤ outLen n)]
  simpa only [ProbComp.eval_bind, xStar, body, randomFunctionOracle] using
    eval_uniform_randomFunction_punctured xStar body fun _ table y => by
      simp only [body, ProbOracleComp.run_simulate]
      congr 1
      exact funext (leftPRFHandler_avoids_xStar hWF1 hWF2 hctxLen hDist n k1_mem k2_mem e1_mem
        e2_mem hqLenStar table y)

/-- **Concrete per-parameter post-challenge IND-CCA bound (left/PQ-secure leg)** for
`hybridWordKEM` (`Encryption.kemCCARealGame`, no pre-challenge decapsulation queries; `#18317`). -/
theorem advantage_hybridWordKEM_cca_le_left
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr1 : kem₁.Correct)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) (A : OracleDistinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval ((hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame A n))
        (ProbComp.eval ((hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen A n)) ≤
      Game.advantage
          (ProbComp.eval (kem₁.ccaRealGame (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen true A) n))
          (ProbComp.eval (kem₁.ccaIdealGame id
            (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen true A) n)) +
      Game.advantage
          (ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
            (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen true A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen true A) n)) +
      Game.advantage
          (ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
            (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen false A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen false A) n)) +
      Game.advantage
          (ProbComp.eval (kem₁.ccaRealGame
            (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen false A) n))
          (ProbComp.eval (kem₁.ccaIdealGame id
            (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen false A) n)) := by
  let g1 := ProbComp.eval (kem₁.ccaIdealGame id
    (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen true A) n)
  let g3 := ProbComp.eval (prfIdealGame inLen outLen
    (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen true A) n)
  let g5 := ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
    (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen false A) n)
  have h0 := eval_kemCCARealGame_hybridToLeftKEMCCA (kem₂ := kem₂) (kdf := kdf) (ctx := ctx)
    (outLen := outLen) hWF1 hCorr1 true A n
  have h7 := eval_kemCCARealGame_hybridToLeftKEMCCA (kem₂ := kem₂) (kdf := kdf) (ctx := ctx)
    (outLen := outLen) hWF1 hCorr1 false A n
  simp only [↓reduceIte, Bool.false_eq_true] at h0 h7
  have h12 := eval_kemCCAIdealGame_hybridToLeftKEMCCA_eq_prfReal hWF1 hWF2 hctxLen hkdfLen true A n
  have h34 := eval_prfIdealGame_hybridToLeftPRF_true_eq_false (kdf := kdf) (outLen := outLen)
    hWF1 hWF2 hctxLen hDist A n
  have h65 := eval_kemCCAIdealGame_hybridToLeftKEMCCA_eq_prfReal hWF1 hWF2 hctxLen hkdfLen false A n
  rw [← h0, ← h7]
  game_trans [g1, g3, g5] using [le_rfl, (congrArg (Game.advantage · g3) h12).le,
    ((congrArg (Game.advantage · g5) h34).trans (Game.advantage_comm _ _)).le,
    ((congrArg (Game.advantage · _) h65.symm).trans (Game.advantage_comm _ _)).le]

/-- **Asymptotic uniform strict oracle-PPT post-challenge IND-CCA security (left/PQ-secure leg)**
for `hybridWordKEM` (`Encryption.kemCCARealGame`, no pre-challenge decapsulation queries; `#18317`),
with `kem₂` completely arbitrary (neither security nor correctness required). -/
theorem hybridWordKEM_indCCA_of_left
    (hCCA₁ : Game.Indistinguishable
      (fun D n => ProbComp.eval (kem₁.ccaRealGame D n))
      (fun D n => ProbComp.eval (kem₁.ccaIdealGame id D n)) (IsOraclePPT encBool))
    (hPRF : PseudorandomFunctionOver inLen outLen (kdfLeft kdf))
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr1 : kem₁.Correct)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval ((hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame D n))
      (fun D n => ProbComp.eval ((hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen D n))
      (IsOraclePPT encBool) := by
  have houtLen := hPRF.outLen_polyTime
    (computableInPolyTime_inLen_of_ctxLenSpec hEff1 hEff2 hctx hctxLen)
  intro A hA
  have hB1 := hCCA₁ _ (isOraclePPT_hybridToLeftKEMCCA hEff1 hEff2 hkdf hctx houtLen true hA)
  have hB2 := hCCA₁ _ (isOraclePPT_hybridToLeftKEMCCA hEff1 hEff2 hkdf hctx houtLen false hA)
  have hD1 := hPRF.secure _ (isOraclePPT_hybridToLeftPRF hEff1 hEff2 hkdf hctx houtLen true hA)
  have hD2 := hPRF.secure _ (isOraclePPT_hybridToLeftPRF hEff1 hEff2 hkdf hctx houtLen false hA)
  negligible using
    advantage_hybridWordKEM_cca_le_left hWF1 hWF2 hCorr1 hctxLen hPRF.length_eq hDist A

/-! #### Exact Component-Swap Symmetry for the Classical-Secure Leg -/

private theorem swapHybrid_oracle_eq (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfRight kdf k q).length = outLen k.length)
    (n : ℕ) (pk1 sk1 ct1 pk2 sk2 ct2 : List Bool)
    (hpk1 : pk1.length = kem₁.pkLen n) (hpk2 : pk2.length = kem₂.pkLen n)
    (req : Unit × List Bool) :
    pure (if req.2 == encHybridCiphertext ⟨ct1, ct2⟩ then []
      else encSilentOption encBits
        (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
          (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
            (encHybridSecretKey ⟨sk1, sk2, pk1, pk2⟩) req.2
        else none)) =
    ((List.take (outLen n + 1) <$>
        (ProbOracleComp.query ((), swapHybridCTWord req.2) :
          FunctionOracleComp Unit (List Bool))).run
      fun q => pure (if q.2 == encHybridCiphertext ⟨ct2, ct1⟩ then []
        else encSilentOption encBits
          (if (hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)).ctSpace n q.2
          then (hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)).decaps n
            (encHybridSecretKey ⟨sk2, sk1, pk2, pk1⟩) q.2
          else none))) := by
  simp only [hybridWordKEM, Function.comp_apply, swapKDFInput, swapContextInput,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, Decoder.decode_enc]
  by_cases hcan : isCanonicalHybridCT req.2 = true
  · obtain ⟨c1, c2, hreq⟩ : ∃ c1 c2, req.2 = encHybridCiphertext ⟨c1, c2⟩ :=
      ⟨_, _, (beq_iff_eq.mp hcan).symm⟩
    rw [hreq]
    have hbeq : (encHybridCiphertext ⟨c1, c2⟩ == encHybridCiphertext ⟨ct1, ct2⟩) =
        (encHybridCiphertext ⟨c2, c1⟩ == encHybridCiphertext ⟨ct2, ct1⟩) := by
      simp only [beq_eq_beq, encHybridCiphertext.injective.eq_iff, HybridCiphertext.mk.injEq,
        and_comm]
    simp only [swapHybridCTWord_enc, Decoder.decode_enc, isCanonicalHybridCT_enc, Bool.true_and,
      hbeq, Bool.and_comm (kem₂.ctSpace n c2)]
    split_ifs with hhit hsp
    · simp only [List.take_nil]
    · obtain ⟨hsp1, hsp2⟩ := (Bool.and_eq_true _ _).mp hsp
      cases hd1 : kem₁.decaps n sk1 c1 with
      | none => cases kem₂.decaps n sk2 c2 <;> simp only [Option.elim_none, Option.elim_some,
          encSilentOption_none, List.take_nil]
      | some ss1 =>
        cases hd2 : kem₂.decaps n sk2 c2 with
        | none => simp only [Option.elim_none, Option.elim_some, encSilentOption_none,
            List.take_nil]
        | some ss2 =>
          have hq := query_length_of_ctxLenSpec hctxLen (hWF1.decaps_length _ _ _ _ hd1)
            (hWF1.ctSpace_length _ _ hsp1) (hWF2.ctSpace_length _ _ hsp2) hpk1 hpk2
          have hout := kdf_length_of_kdfLeft (kdf := kdf ∘ swapKDFInput) hkdfLen
            (hWF2.decaps_length _ _ _ _ hd2) (hWF1.decaps_length _ _ _ _ hd1) hq
          dsimp only [Function.comp_apply, swapKDFInput] at hout
          simp only [Option.elim_some, encSilentOption_some, encBits_apply,
            List.take_of_length_le (by simp only [List.length_cons, hout, le_rfl] :
              (true :: kdf ⟨ss1, ss2, ctx ⟨n, c1, c2, pk1, pk2⟩⟩).length ≤ outLen n + 1)]
    · simp only [encSilentOption_none, List.take_nil]
  · have hcanF : isCanonicalHybridCT req.2 = false := Bool.eq_false_iff.mpr hcan
    have hne (a b : List Bool) : (req.2 == encHybridCiphertext ⟨a, b⟩) = false :=
      beq_eq_false_iff_ne.mpr fun h => by
        simp only [h, isCanonicalHybridCT_enc, reduceCtorEq] at hcanF
    simp only [swapHybridCTWord, hcanF, Bool.false_eq_true, ↓reduceIte, hne,
      Bool.false_and, encSilentOption_none, List.take_nil]

private theorem eval_swapHybridAdversary (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfRight kdf k q).length = outLen k.length)
    (isReal : Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (if isReal then (hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame A n
      else (hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen A n) =
    ProbComp.eval (if isReal then
        (hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)).ccaRealGame
          (swapHybridAdversary outLen A) n
      else
        (hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)).ccaIdealGame
          outLen (swapHybridAdversary outLen A) n) := by
  rw [eval_kemCCAGame_eq_run, eval_kemCCAGame_eq_run, hybridWordKEM_keyGen_eq,
    hybridWordKEM_keyGen_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds k1 k2
  rw [hybridWordKEM_encaps_eq, hybridWordKEM_encaps_eq]
  simp only [Function.comp_apply, swapKDFInput, swapContextInput, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds e1 e2 kStar
  simp only [swapHybridAdversary, Decoder.decode_enc, ProbOracleComp.run_simulate]
  congr 2
  exact funext (swapHybrid_oracle_eq hWF1 hWF2 hctxLen hkdfLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2
    (hWF1.pk_length n k1 k1_mem) (hWF2.pk_length n k2 k2_mem))

/-- **Asymptotic uniform strict oracle-PPT post-challenge IND-CCA security (right/classical-secure
leg)** for `hybridWordKEM` (`Encryption.kemCCARealGame`, no pre-challenge decapsulation queries;
`#18317`), obtained directly by component-swap symmetry from `hybridWordKEM_indCCA_of_left`. -/
theorem hybridWordKEM_indCCA_of_right
    (hCCA₂ : Game.Indistinguishable
      (fun D n => ProbComp.eval (kem₂.ccaRealGame D n))
      (fun D n => ProbComp.eval (kem₂.ccaIdealGame id D n)) (IsOraclePPT encBool))
    (hPRFRight : PseudorandomFunctionOver inLen outLen (kdfRight kdf))
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr2 : kem₂.Correct)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hDistRight : CombinerDistinct kem₂ kem₁ (ctx ∘ swapContextInput)) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval ((hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame D n))
      (fun D n => ProbComp.eval ((hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen D n))
      (IsOraclePPT encBool) := by
  have houtLen := hPRFRight.outLen_polyTime
    (computableInPolyTime_inLen_of_ctxLenSpec hEff1 hEff2 hctx hctxLen)
  have hSwapSec := hybridWordKEM_indCCA_of_left (kem₁ := kem₂) (kem₂ := kem₁)
    (kdf := kdf ∘ swapKDFInput) (ctx := ctx ∘ swapContextInput)
    hCCA₂ hPRFRight hEff2 hEff1 hWF2 hWF1 hCorr2
    (hkdf.comp (by polytime [swapKDFInput]))
    (hctx.comp (by polytime [swapContextInput]))
    (fun c hc2 hc1 hp2 hp1 => hctxLen (swapContextInput c) hc1 hc2 hp1 hp2) hDistRight
  intro A hA
  refine (hSwapSec _ (isOraclePPT_swapHybridAdversary houtLen hA)).congr fun n => ?_
  dsimp only
  have hR := eval_swapHybridAdversary hWF1 hWF2 hctxLen hPRFRight.length_eq true A n
  have hI := eval_swapHybridAdversary hWF1 hWF2 hctxLen hPRFRight.length_eq false A n
  simp only [↓reduceIte, Bool.false_eq_true] at hR hI
  rw [hR, hI]

end FiveGameHops

/-- **Best-of-Both-Worlds Post-Challenge IND-CCA Security for QSF** (after
`draft-irtf-cfrg-hybrid-kems`, locator not verified; post-challenge-only IND-CCA via
`Encryption.kemCCARealGame`, with pre-challenge CCA2 and independent primary-source verification
tracked in `#18317`): `qsfWordKEM kemPQ kemTrad kdf label` is uniform strict oracle-PPT
post-challenge IND-CCA secure whenever **either** `kemPQ` is IND-CCA + correct with `kdfLeft kdf`
a PRF (even if `kemTrad` is completely broken), **or** `kemTrad` is IND-CCA + correct with
`kdfRight kdf` a PRF (even if `kemPQ` is completely broken). No binding assumption on either
component KEM is required. -/
theorem qsfWordKEM_bestOfBothWorlds_indCCA
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool} {label : ℕ → List Bool}
    {outLen : ℕ → ℕ}
    (hEff1 : kemPQ.Efficient) (hEff2 : kemTrad.Efficient)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hlabel : ComputableInPolyTime label encUnary encBits)
    (hBest :
      (Game.Indistinguishable
        (fun D n => ProbComp.eval (kemPQ.ccaRealGame D n))
        (fun D n => ProbComp.eval (kemPQ.ccaIdealGame id D n)) (IsOraclePPT encBool) ∧
        kemPQ.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemPQ.ctLen n + kemTrad.ctLen n + kemPQ.pkLen n + kemTrad.pkLen n +
            (label n).length + n) outLen (kdfLeft kdf)) ∨
      (Game.Indistinguishable
        (fun D n => ProbComp.eval (kemTrad.ccaRealGame D n))
        (fun D n => ProbComp.eval (kemTrad.ccaIdealGame id D n)) (IsOraclePPT encBool) ∧
        kemTrad.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemPQ.ctLen n + kemTrad.ctLen n + kemPQ.pkLen n + kemTrad.pkLen n +
            (label n).length + n) outLen (kdfRight kdf))) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval ((qsfWordKEM kemPQ kemTrad kdf label).ccaRealGame D n))
      (fun D n => ProbComp.eval ((qsfWordKEM kemPQ kemTrad kdf label).ccaIdealGame outLen D n))
      (IsOraclePPT encBool) := by
  have hctx : ComputableInPolyTime (qsfWordContext label) encContextInput encBits := by
    polytime [qsfWordContext]
  have hctxLen : ∀ c : ContextInput, c.ct₁.length = kemPQ.ctLen c.secParam →
      c.ct₂.length = kemTrad.ctLen c.secParam → c.pk₁.length = kemPQ.pkLen c.secParam →
      c.pk₂.length = kemTrad.pkLen c.secParam →
      (qsfWordContext label c).length + c.secParam =
        kemPQ.ctLen c.secParam + kemTrad.ctLen c.secParam + kemPQ.pkLen c.secParam +
          kemTrad.pkLen c.secParam + (label c.secParam).length + c.secParam :=
    fun c h1 h2 h3 h4 => by simp only [qsfWordContext, List.length_append, h1, h2, h3, h4]
  rcases hBest with ⟨hCCA, hCorr, hPRF⟩ | ⟨hCCA, hCorr, hPRF⟩
  · exact hybridWordKEM_indCCA_of_left hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_qsf_pq label hWF2)
  · exact hybridWordKEM_indCCA_of_right hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_qsf_trad label hWF1)

/-- **Intermediate step under unconditional PQ ciphertext-key binding** toward best-of-both-worlds
post-challenge IND-CCA security for X-Wing (a step after `draft-connolly-cfrg-xwing-kem`, locator
not verified — **not** the full cited X-Wing `C2PRI` theorem; tracking issue `#18317`, part of
`#18078`, tracks the remaining computational `C2PRI` collision-finding hop, pre-challenge CCA2
queries, and independent primary-source verification).

`xWingWordKEM kemPQ kemTrad kdf` is uniform strict oracle-PPT post-challenge IND-CCA secure
(`Encryption.kemCCARealGame`, no pre-challenge decapsulation phase) whenever **either** `kemPQ` is
IND-CCA + correct with `kdfLeft kdf` a PRF (even if `kemTrad` is broken), **or** `kemTrad` is
IND-CCA + correct with `kdfRight kdf` a PRF and `kemPQ` satisfies unconditional (support-wide /
perfect) honest-encapsulation ciphertext-key binding (`∀ ct ≠ enc.2, decaps ≠ some enc.1`), which
is strictly stronger than computational `C2PRI` and fails for ML-KEM and every compressing
implicit-rejection KEM (`|CT| > |K|`). -/
theorem xWingWordKEM_bestOfBothWorlds_indCCA_of_pqBindKCT
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kemPQ.Efficient) (hEff2 : kemTrad.Efficient)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hBest :
      (Game.Indistinguishable
        (fun D n => ProbComp.eval (kemPQ.ccaRealGame D n))
        (fun D n => ProbComp.eval (kemPQ.ccaIdealGame id D n)) (IsOraclePPT encBool) ∧
        kemPQ.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + 48 + n) outLen (kdfLeft kdf)) ∨
      (Game.Indistinguishable
        (fun D n => ProbComp.eval (kemTrad.ccaRealGame D n))
        (fun D n => ProbComp.eval (kemTrad.ccaIdealGame id D n)) (IsOraclePPT encBool) ∧
        kemTrad.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemTrad.ctLen n + kemTrad.pkLen n + 48 + n) outLen (kdfRight kdf) ∧
        (∀ n keys, keys ∈ (ProbComp.eval (kemPQ.keyGen n)).support →
          ∀ enc ∈ (ProbComp.eval (kemPQ.encaps n keys.1)).support,
          ∀ ct, kemPQ.ctSpace n ct = true → ct ≠ enc.2 → kemPQ.decaps n keys.2 ct ≠ some enc.1))) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval ((xWingWordKEM kemPQ kemTrad kdf).ccaRealGame D n))
      (fun D n => ProbComp.eval ((xWingWordKEM kemPQ kemTrad kdf).ccaIdealGame outLen D n))
      (IsOraclePPT encBool) := by
  have hctx : ComputableInPolyTime xWingWordContext encContextInput encBits := by
    polytime [xWingWordContext, xWingLabelBits]
  have hctxLen : ∀ c : ContextInput, c.ct₁.length = kemPQ.ctLen c.secParam →
      c.ct₂.length = kemTrad.ctLen c.secParam → c.pk₁.length = kemPQ.pkLen c.secParam →
      c.pk₂.length = kemTrad.pkLen c.secParam →
      (xWingWordContext c).length + c.secParam =
        kemTrad.ctLen c.secParam + kemTrad.pkLen c.secParam + 48 + c.secParam :=
    fun c _ h2 _ h4 => by
      simp only [xWingWordContext, List.length_append, h2, h4, length_xWingLabelBits]
  rcases hBest with ⟨hCCA, hCorr, hPRF⟩ | ⟨hCCA, hCorr, hPRF, hPQBind⟩
  · exact hybridWordKEM_indCCA_of_left hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_xWing_pq hWF2)
  · exact hybridWordKEM_indCCA_of_right hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_xWing_trad_of_pqBind hPQBind)

/-! ### Section 4: Word-Level Uniform Strict-PPT IND-CCA Refutation -/

/-- Wrap any `WordKEM` with a redundant leading tag bit ignored by decapsulation. -/
def addMalleableTagWord (E : WordKEM) : WordKEM where
  pkLen := E.pkLen
  ctLen n := E.ctLen n + 1
  ctSpace n w := match w with | [] => false | _ :: rest => E.ctSpace n rest
  keyGen := E.keyGen
  encaps n pk := (fun kc => (kc.1, false :: kc.2)) <$> E.encaps n pk
  decaps n sk w := match w with | [] => none | _ :: rest => E.decaps n sk rest

/-- Certified 1-query word-level IND-CCA attacker against a naive ciphertext-dropping hybrid
combiner (`ctx := fun _ => []`) when `kemTrad` carries a malleable leading tag bit. -/
def brokenCombinerWordAttack : OracleDistinguisher :=
  fun n input => do
    let (_, kChal, ctWord) := decKEMChallenge.decode input
    let ct := decHybridCiphertext.decode ctWord
    let reply ← List.take (n + 1) <$>
      ProbOracleComp.query ((), encHybridCiphertext ⟨ct.pq, true :: ct.trad.drop 1⟩)
    return ((Decoder.option Decoder.bits).decode reply).elim false (fun kReal => kReal == kChal)

/-- **Uniform strict oracle-PPT certificate** for `brokenCombinerWordAttack`. -/
theorem isOraclePPT_brokenCombinerWordAttack : IsOraclePPT encBool brokenCombinerWordAttack := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  ppt [brokenCombinerWordAttack]

private theorem naiveWord_malleable_attack_step {kemPQ kemTrad : WordKEM}
    {kdf : KDFInput → List Bool} (hCorr1 : kemPQ.Correct) (hCorr2 : kemTrad.Correct)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdfLen : ∀ s1 s2, s1.length = s2.length → (kdf ⟨s1, s2, []⟩).length = s1.length)
    (n : ℕ) {k1 k2 e1 e2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kemPQ.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kemTrad.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kemPQ.encaps n k1.1)).support)
    (he2 : e2 ∈ (ProbComp.eval (kemTrad.encaps n k2.1)).support) (kChal : List Bool) :
    (brokenCombinerWordAttack n (encKEMChallenge (encHybridPublicKey ⟨k1.1, k2.1⟩,
        (kChal, encHybridCiphertext ⟨e1.2, false :: e2.2⟩)))).run
      (fun req => pure (if req.2 == encHybridCiphertext ⟨e1.2, false :: e2.2⟩ then []
        else encSilentOption encBits
          (if (hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf (fun _ => [])).ctSpace n req.2
          then (hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf (fun _ => [])).decaps n
            (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) req.2
          else none))) =
      pure (kdf ⟨e1.1, e2.1, []⟩ == kChal) := by
  obtain ⟨hsp1, hdec1⟩ := hCorr1 n k1 hk1 e1 he1
  obtain ⟨hsp2, hdec2⟩ := hCorr2 n k2 hk2 e2 he2
  have hss1 := (hWF1.encaps_length n k1.1 e1 (hWF1.pk_length n k1 hk1) he1).1
  have hss2 := (hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 hk2) he2).1
  have hne : (encHybridCiphertext ⟨e1.2, true :: e2.2⟩ ==
      encHybridCiphertext ⟨e1.2, false :: e2.2⟩) = false := by
    rw [beq_eq_false_iff_ne]
    intro hEq
    have := congrArg (fun x => x.trad) (encHybridCiphertext.injective hEq)
    simp only [List.cons.injEq, reduceCtorEq, false_and] at this
  have hlen : (encSilentOption encBits (some (kdf ⟨e1.1, e2.1, []⟩))).length ≤ n + 1 := by
    simp only [encSilentOption_some, encBits_apply, List.length_cons,
      hkdfLen e1.1 e2.1 (hss1.trans hss2.symm), hss1, le_rfl]
  simp only [brokenCombinerWordAttack, hybridWordKEM, addMalleableTagWord, Decoder.decode_enc,
    List.drop_succ_cons, List.drop_zero, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, hne,
    Bool.false_eq_true, ↓reduceIte, isCanonicalHybridCT_enc, hsp1, hsp2, Bool.and_self, hdec1,
    hdec2, Option.elim_some, List.take_of_length_le hlen]

/-- **Exact word-level post-challenge IND-CCA advantage** of `brokenCombinerWordAttack` against the
naive ciphertext-dropping hybrid combiner with `addMalleableTagWord kemTrad`: `1 - (2 ^ n)⁻¹`. -/
theorem advantage_brokenCombinerWordAttack_eq
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool}
    (hCorr1 : kemPQ.Correct) (hCorr2 : kemTrad.Correct)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdfLen : ∀ s1 s2, s1.length = s2.length → (kdf ⟨s1, s2, []⟩).length = s1.length) (n : ℕ) :
    Game.advantage
      (ProbComp.eval ((hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf
        (fun _ => [])).ccaRealGame brokenCombinerWordAttack n))
      (ProbComp.eval ((hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf
        (fun _ => [])).ccaIdealGame id brokenCombinerWordAttack n)) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  let H := hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf (fun _ => [])
  have hKG : H.keyGen n = (do
      let pq ← kemPQ.keyGen n
      let trad ← kemTrad.keyGen n
      return (encHybridPublicKey ⟨pq.1, trad.1⟩,
        encHybridSecretKey ⟨pq.2, trad.2, pq.1, trad.1⟩)) := rfl
  have hEnc (pk1 pk2 : List Bool) : H.encaps n (encHybridPublicKey ⟨pk1, pk2⟩) = (do
      let pq ← kemPQ.encaps n pk1
      let trad ← kemTrad.encaps n pk2
      return (kdf ⟨pq.1, trad.1, []⟩, encHybridCiphertext ⟨pq.2, false :: trad.2⟩)) := by
    simp only [H, hybridWordKEM, addMalleableTagWord, Decoder.decode_enc, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def]
  have hReal : ProbComp.eval (H.ccaRealGame brokenCombinerWordAttack n) = PMF.pure true := by
    rw [eval_kemCCARealGame_eq_run, hKG]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k1 hk1 =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun k2 hk2 => ?_
    rw [hEnc]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun e1 he1 =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun e2 he2 => ?_
    rw [naiveWord_malleable_attack_step hCorr1 hCorr2 hWF1 hWF2 hkdfLen n hk1 hk2 he1 he2]
    simp only [beq_self_eq_true, ProbComp.eval_pure]
  let μ : PMF (BitString n) := ProbComp.eval (do
    let k1 ← kemPQ.keyGen n
    let k2 ← kemTrad.keyGen n
    let e1 ← kemPQ.encaps n k1.1
    let e2 ← kemTrad.encaps n k2.1
    return BitString.ofList n (kdf ⟨e1.1, e2.1, []⟩))
  have hIdeal : ProbComp.eval (H.ccaIdealGame id brokenCombinerWordAttack n) =
      μ.bind fun v => (PMF.uniformOfFintype (BitString n)).bind fun s =>
        (PMF.pure v).map fun s' => decide (s' = s) := by
    rw [eval_kemCCAIdealGame_eq_run, hKG]
    simp only [μ, id_eq, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun k1 hk1 =>
      PMF.bind_congr_on_support _ _ _ fun k2 hk2 => ?_
    rw [hEnc]
    simp only [pmf_norm, BitString.eval_sampleList, BitString.uniformList]
    refine PMF.bind_congr_on_support _ _ _ fun e1 he1 =>
      PMF.bind_congr_on_support _ _ _ fun e2 he2 =>
      PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    have hss1 := (hWF1.encaps_length n k1.1 e1 (hWF1.pk_length n k1 hk1) he1).1
    have hss2 := (hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 hk2) he2).1
    have hkLen : (kdf ⟨e1.1, e2.1, []⟩).length = n := by
      rw [hkdfLen e1.1 e2.1 (hss1.trans hss2.symm), hss1]
    have hdec : (kdf ⟨e1.1, e2.1, []⟩ == List.ofFn s) =
        decide (BitString.ofList n (kdf ⟨e1.1, e2.1, []⟩) = s) := by
      simp only [beq_eq_decide]
      exact decide_eq_decide.mpr
        ⟨fun h => by rw [h, BitString.ofList_ofFn],
         fun h => by rw [← h, BitString.ofFn_ofList hkLen]⟩
    rw [naiveWord_malleable_attack_step hCorr1 hCorr2 hWF1 hWF2 hkdfLen n hk1 hk2 he1 he2,
      ProbComp.eval_pure, hdec]
  rw [hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq,
    Game.succProbability_bind_uniformOfFintype_decide_eq]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- **Asymptotic uniform strict-PPT post-challenge IND-CCA refutation** of a naive
ciphertext-dropping hybrid combiner: even if `kemPQ` is IND-CCA secure, combining `kemPQ` with
`addMalleableTagWord kemTrad` without ciphertext binding fails post-challenge IND-CCA
(`brokenCombinerWordAttack` gets advantage `≥ 1 / 2` for all `n ≥ 1`). -/
theorem not_wordINDCCA_naiveCombiner
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool}
    (hCorr1 : kemPQ.Correct) (hCorr2 : kemTrad.Correct)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdfLen : ∀ s1 s2, s1.length = s2.length → (kdf ⟨s1, s2, []⟩).length = s1.length) :
    ¬ Game.Indistinguishable
      (fun D n => ProbComp.eval ((hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf
        (fun _ => [])).ccaRealGame D n))
      (fun D n => ProbComp.eval ((hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf
        (fun _ => [])).ccaIdealGame id D n))
      (IsOraclePPT encBool) := by
  intro hSec
  have hNeg := hSec brokenCombinerWordAttack isOraclePPT_brokenCombinerWordAttack
  have hAdv : ∀ n, 1 ≤ n → (1 / 2 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval ((hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf
        (fun _ => [])).ccaRealGame brokenCombinerWordAttack n))
      (ProbComp.eval ((hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf
        (fun _ => [])).ccaIdealGame id brokenCombinerWordAttack n)) := by
    intro n hn
    rw [advantage_brokenCombinerWordAttack_eq hCorr1 hCorr2 hWF1 hWF2 hkdfLen n]
    have h2 : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
    exact le_tsub_of_add_le_left
      ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) h2) (1 / 2)).trans_eq
        (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le hNeg (Filter.eventually_atTop.mpr ⟨1, hAdv⟩))

/-! ### Section 5: Word-Level Non-Vacuity Witness -/

section WordNonVacuity

private noncomputable def bitWordKEM : WordKEM where
  pkLen := id
  ctLen := id
  ctSpace n w := w.length == n
  keyGen n := do
    let pk ← BitString.sampleList n
    return (pk, pk)
  encaps n _ := do
    let k ← BitString.sampleList n
    return (k, k)
  decaps n _ ct := if ct.length == n then some ct else none

private example :
    bitWordKEM.Efficient ∧ bitWordKEM.WellFormed ∧ bitWordKEM.Correct ∧
      (∀ n, (bitWordKEM.toKEM n).Correct) ∧
      CombinerDistinct bitWordKEM bitWordKEM (xWingWordContext ∘ swapContextInput) ∧
      ¬ Game.Indistinguishable
        (fun D n => ProbComp.eval ((hybridWordKEM bitWordKEM (addMalleableTagWord bitWordKEM)
          (fun x => x.ss₁) (fun _ => [])).ccaRealGame D n))
        (fun D n => ProbComp.eval ((hybridWordKEM bitWordKEM (addMalleableTagWord bitWordKEM)
          (fun x => x.ss₁) (fun _ => [])).ccaIdealGame id D n))
        (IsOraclePPT encBool) := by
  have hCorr : bitWordKEM.Correct := by
    intro n _ _ kc hkc
    supp_cases hkc [bitWordKEM] with ⟨k, hk, rfl⟩
    have hlen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
    simp only [bitWordKEM, hlen, beq_self_eq_true, ↓reduceIte, and_self]
  have hWF : bitWordKEM.WellFormed := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n keys hkeys
      supp_cases hkeys [bitWordKEM] with ⟨pk, hpk, rfl⟩
      exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hpk)
    · intro n _ kc _ hkc
      supp_cases hkc [bitWordKEM] with ⟨k, hk, rfl⟩
      have hlen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
      exact ⟨hlen, hlen⟩
    · intro n ct hct
      simpa only [bitWordKEM, id_eq, beq_iff_eq] using hct
    · intro n _ ct k hd
      simp only [bitWordKEM] at hd
      split_ifs at hd with hlen
      exact (Option.some.inj hd).symm ▸ (beq_iff_eq.mp hlen)
  refine ⟨⟨by polytime [bitWordKEM], by polytime [bitWordKEM], by polytime [bitWordKEM],
    by ppt [bitWordKEM], by ppt [bitWordKEM], by polytime [bitWordKEM]⟩, hWF, hCorr,
    fun n => hCorr.toKEM n, combinerDistinct_xWing_trad_of_pqBind ?_,
    not_wordINDCCA_naiveCombiner hCorr hCorr hWF hWF (fun _ _ _ => rfl)⟩
  intro n _ _ enc henc ct _ hne hdec
  supp_cases henc [bitWordKEM] with ⟨k, _, rfl⟩
  simp only [bitWordKEM] at hdec
  split_ifs at hdec
  exact hne (Option.some.inj hdec)

end WordNonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
