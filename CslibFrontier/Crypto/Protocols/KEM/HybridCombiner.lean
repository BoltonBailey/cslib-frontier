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
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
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

## Model boundaries and related modules

* **Post-challenge-only IND-CCA**: word-level IND-CCA in this module uses
  `Encryption.kemCCARealGame` and `Encryption.kemCCAIdealGame`, which grant the adversary adaptive
  decapsulation queries only after receiving the challenge `(pk, key, ct*)` (no pre-challenge
  decapsulation phase). Full pre- and post-challenge `WordKEM.INDCCA2` security (including the
  computational `C2PRI` puncturing hop for CK and X-Wing) is formalized in
  `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CCA2`,
  `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.INDCCA2`, and
  `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CKINDCCA2` (closing the `#18317`
  post-challenge-only and unconditional-PQ-binding gaps).
* **`MAL-BIND-K-CT` (not `MAL-BIND-K-PK`)**: `qsfWordMalBindKGame` and
  `qsfWordKEM_malBindK_of_collisionResistant` formalize malicious-key ciphertext-key binding
  requiring `ct₁ ≠ ct₂` only (public-key binding `MAL-BIND-K-PK` / `LEAK-BIND` follow-ups are
  tracked in `#20918`).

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
  (`hybridWordKEM_indCCA_of_left`, `hybridWordKEM_indCCA_of_right`), and the best-of-both-worlds
  QSF theorem (`qsfWordKEM_bestOfBothWorlds_indCCA`). See
  `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CKINDCCA2` for
  `xWingWordKEM_bestOfBothWorlds_indCCA2` under computational `C2PRI`.
* **Asymptotic uniform strict-PPT IND-CCA refutation**: `brokenCombinerWordAttack`
  (`isOraclePPT_brokenCombinerWordAttack`) refutes post-challenge IND-CCA of ciphertext-dropping
  combiners with a malleable classical component (`not_wordINDCCA_naiveCombiner`).

## References

* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2 (locator not
  verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.4 (printed pp. 132-141, PDF pp. 148-157), Section 8.1
  (printed pp. 290-291, PDF pp. 306-307), and Section 12.11, Exercise 12.5 (printed pp. 513-514,
  PDF pp. 529-530; KEM 1CCA definition and part (a) on printed p. 513 / PDF p. 529).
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

/-- Polynomial-time certificate for `isCanonicalHybridCT`. -/
@[fun_prop, oracle_ppt]
theorem computableInPolyTime_isCanonicalHybridCT :
    ComputableInPolyTime isCanonicalHybridCT encBits encBool :=
  ComputableInPolyTime.beq
    (ComputableInPolyTime.encoding_comp decHybridCiphertext.computableInPolyTime)
    ComputableInPolyTime.id'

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
  realize_ppt [malBindKToCollisionFinder, extractQSFHashInput, qsfWordContext]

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
  simp only [qsfWordMalBindKGame, collisionGame, malBindKToCollisionFinder, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun hk _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun claim _ => ?_
  by_cases hwin : isMalBindKCollision
      ((qsfWordKEM kemPQ kemTrad (fun p => H hk (p.ss₁ ++ p.ss₂ ++ p.ctx)) label).toKEM n)
      claim = true
  · obtain ⟨hne, k, hd1, hd2⟩ := isMalBindKCollision_eq_true_iff.mp hwin
    have hdec {sk ct} (hd : ((qsfWordKEM kemPQ kemTrad
        (fun p => H hk (p.ss₁ ++ p.ss₂ ++ p.ctx)) label).toKEM n).decaps sk ct = some k) :
        isCanonicalHybridCT ct = true ∧
        kemPQ.ctSpace n (decHybridCiphertext.decode ct).pq = true ∧
        kemTrad.ctSpace n (decHybridCiphertext.decode ct).trad = true ∧
        ∃ s t, kemPQ.decaps n (decHybridSecretKey.decode sk).skPQ
            (decHybridCiphertext.decode ct).pq = some s ∧
          kemTrad.decaps n (decHybridSecretKey.decode sk).skTrad
            (decHybridCiphertext.decode ct).trad = some t ∧
          H hk (extractQSFHashInput kemPQ kemTrad label n sk ct) = k := by
      simp only [WordKEM.toKEM, hybridWordKEM, extractQSFHashInput] at hd ⊢
      split_ifs at hd with hsp
      cases h1 : kemPQ.decaps n (decHybridSecretKey.decode sk).skPQ
          (decHybridCiphertext.decode ct).pq <;>
        cases h2 : kemTrad.decaps n (decHybridSecretKey.decode sk).skTrad
          (decHybridCiphertext.decode ct).trad <;> simp_all
    obtain ⟨hcan1, hspP1, hspT1, s1, t1, hp1, ht1, hc1⟩ := hdec hd1
    obtain ⟨hcan2, hspP2, hspT2, s2, t2, hp2, ht2, hc2⟩ := hdec hd2
    have hcol : isCollision H (fun _ _ => true) n hk
        (extractQSFHashInput kemPQ kemTrad label n claim.sk₁ claim.ct₁)
        (extractQSFHashInput kemPQ kemTrad label n claim.sk₂ claim.ct₂) = true := by
      rw [isCollision_eq_true_iff]
      refine ⟨rfl, rfl, fun heq => hne ?_, hc1.trans hc2.symm⟩
      simp only [extractQSFHashInput, hp1, ht1, hp2, ht2, Option.elim_some, qsfWordContext,
        List.append_assoc] at heq
      obtain ⟨_, h1⟩ := List.append_inj heq
        ((hWF1.decaps_length _ _ _ _ hp1).trans (hWF1.decaps_length _ _ _ _ hp2).symm)
      obtain ⟨_, h2⟩ := List.append_inj h1
        ((hWF2.decaps_length _ _ _ _ ht1).trans (hWF2.decaps_length _ _ _ _ ht2).symm)
      obtain ⟨hctP, h3⟩ := List.append_inj h2
        ((hWF1.ctSpace_length _ _ hspP1).trans (hWF1.ctSpace_length _ _ hspP2).symm)
      obtain ⟨hctT, _⟩ := List.append_inj h3
        ((hWF2.ctSpace_length _ _ hspT1).trans (hWF2.ctSpace_length _ _ hspT2).symm)
      rw [← beq_iff_eq.mp hcan1, ← beq_iff_eq.mp hcan2, HybridCiphertext.ext hctP hctT]
    rw [hwin, hcol]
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
def swapKDFInput (p : KDFInput) : KDFInput :=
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

/-- **Uniform strict oracle-PPT certificate** for `hybridToLeftKEMCCA`. -/
theorem isOraclePPT_hybridToLeftKEMCCA {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) := by
  have _ := hEff1.ctSpace_poly
  have _ := hEff2.ctSpace_poly
  have _ := hEff2.keyGen_ppt
  have _ := hEff2.encaps_ppt
  have _ := hEff2.decaps_poly
  have _ := (Decoder.option Decoder.bits).computableInPolyTime
  unfold hybridToLeftKEMCCA
  realize_oracle_ppt [hybridLeftCCAHandler]

/-- **Uniform strict oracle-PPT certificate** for `hybridToLeftPRF`. -/
theorem isOraclePPT_hybridToLeftPRF {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen showReal A) := by
  have _ := hEff1.ctSpace_poly
  have _ := hEff1.keyGen_ppt
  have _ := hEff1.encaps_ppt
  have _ := hEff1.decaps_poly
  have _ := hEff2.ctSpace_poly
  have _ := hEff2.keyGen_ppt
  have _ := hEff2.encaps_ppt
  have _ := hEff2.decaps_poly
  unfold hybridToLeftPRF hybridToLeftPRFBody
  realize_oracle_ppt [hybridLeftPRFHandler]

/-- **Uniform strict oracle-PPT certificate** for `swapHybridAdversary`. -/
theorem isOraclePPT_swapHybridAdversary {outLen : ℕ → ℕ}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (swapHybridAdversary outLen A) := by
  realize_oracle_ppt [swapHybridAdversary, swapHybridCTWord]

/-! #### Exact Five-Game Hops and Random-Function Puncturing Involution -/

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
  have hfn (sk ct : List Bool) : (fun (q : Unit × List Bool) (state : Unit) =>
      ProbComp.eval (if (q.2 == ct) = true then pure ([], state)
        else pure (encSilentOption encBits
          (if E.ctSpace n q.2 = true then E.decaps n sk q.2 else none), state))) =
      fun q state => PMF.pure (if q.2 == ct then []
        else encSilentOption encBits (if E.ctSpace n q.2 then E.decaps n sk q.2 else none),
        state) := by
    funext q state
    split_ifs <;> rfl
  cases isReal <;>
    simp only [WordKEM.ccaRealGame, WordKEM.ccaIdealGame, kemCCARealGame, kemCCAIdealGame,
      kemIdealGameWith, kemRealGameWith, ↓reduceIte, Bool.false_eq_true, pure_bind,
      ProbComp.eval_bind]
  · peel_binds keys enc kStar
    simp only [kemCCAContinuation, cca2Phase2Oracle, encKEMChallenge, runWith_norm, pmf_norm, hfn,
      ProbOracleComp.runWith_pure_state, PMF.bind_map, Function.comp_def, PMF.bind_pure]
  · peel_binds keys enc
    simp only [kemCCAContinuation, cca2Phase2Oracle, encKEMChallenge, runWith_norm, pmf_norm, hfn,
      ProbOracleComp.runWith_pure_state, PMF.bind_map, Function.comp_def, PMF.bind_pure]

private theorem eval_hybridWordKEM_ccaGame_eq_run (kem₁ kem₂ : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (isReal : Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (if isReal then (hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame A n
      else (hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen A n) =
      ProbComp.eval (do
        let k1 ← kem₁.keyGen n
        let k2 ← kem₂.keyGen n
        let e1 ← kem₁.encaps n k1.1
        let e2 ← kem₂.encaps n k2.1
        (if isReal then pure (kdf ⟨e1.1, e2.1, ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩⟩)
          else BitString.sampleList (outLen n)) >>= fun kStar =>
          (A n (encKEMChallenge (encHybridPublicKey ⟨k1.1, k2.1⟩,
            (kStar, encHybridCiphertext ⟨e1.2, e2.2⟩)))).run fun req =>
            pure (if req.2 == encHybridCiphertext ⟨e1.2, e2.2⟩ then []
              else encSilentOption encBits
                (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
                  (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
                    (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) req.2
                else none))) := by
  rw [eval_kemCCAGame_eq_run]
  simp only [pmf_norm]
  conv_lhs =>
    arg 1
    simp only [hybridWordKEM]
  simp only [pmf_norm]
  peel_binds k1 k2
  conv_lhs =>
    arg 1
    simp only [hybridWordKEM, Decoder.decode_enc]
  simp only [pmf_norm]

section FiveGameHops

variable {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool}
variable {inLen outLen : ℕ → ℕ}

/-- Fixed-width context-length contract for a word-level hybrid combiner. -/
abbrev CtxLenSpec (kem₁ kem₂ : WordKEM) (ctx : ContextInput → List Bool)
    (inLen : ℕ → ℕ) : Prop :=
  ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
    c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
    c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam

/-- Compute the PRF query bit-length from `CtxLenSpec`. -/
theorem query_length_of_ctxLenSpec (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    {n : ℕ} {ss ct₁ ct₂ pk₁ pk₂ : List Bool}
    (hss : ss.length = n) (hct1 : ct₁.length = kem₁.ctLen n)
    (hct2 : ct₂.length = kem₂.ctLen n) (hpk1 : pk₁.length = kem₁.pkLen n)
    (hpk2 : pk₂.length = kem₂.pkLen n) :
    (ss ++ ctx ⟨n, ct₁, ct₂, pk₁, pk₂⟩).length = inLen n := by
  rw [List.length_append, hss, Nat.add_comm]
  exact hctxLen ⟨n, ct₁, ct₂, pk₁, pk₂⟩ hct1 hct2 hpk1 hpk2

/-- Challenge PRF query bit-length for honest keys and encapsulations. -/
theorem challenge_query_length (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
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

/-- Output length of `kdf` derived from the length contract of `kdfLeft kdf`. -/
theorem kdf_length_of_kdfLeft
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    {n : ℕ} {ss₁ ss₂ c : List Bool} (h1 : ss₁.length = n) (h2 : ss₂.length = n)
    (hq : (ss₂ ++ c).length = inLen n) :
    (kdf ⟨ss₁, ss₂, c⟩).length = outLen n := by
  rw [← kdfLeft_append kdf (h2.trans h1.symm)]
  simpa only [h1] using hkdfLen ss₁ _ (h1.symm ▸ hq)

/-- Unary polynomial-time computability of `inLen` from `CtxLenSpec`. -/
theorem computableInPolyTime_inLen_of_ctxLenSpec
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
  realize_ppt

/-- Unpack the four boolean flags when the hybrid decapsulation rejection guard is false. -/
theorem hybrid_valid_of_not_bad {b0 b1 b2 b3 : Bool}
    (h : ¬((b0 || !(b1 && b2 && b3)) = true)) :
    b0 = false ∧ b1 = true ∧ b2 = true ∧ b3 = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all

/-- Exact evaluation law for running `hybridLeftCCAHandler` against `kem₁`'s post-challenge
decapsulation oracle. -/
theorem run_hybridLeftCCAHandler (hWF1 : kem₁.WellFormed) (n : ℕ)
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
  split_ifs with hbad hpq <;> try rfl
  obtain ⟨_, _, hsp1, _⟩ := hybrid_valid_of_not_bad hbad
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

/-- On honest `kem₁` keys and encapsulation, running `hybridLeftCCAHandler` against `kem₁`'s
post-challenge decapsulation oracle matches the real hybrid post-challenge decapsulation oracle. -/
theorem run_hybridLeftCCAHandler_eq_real (hWF1 : kem₁.WellFormed) (hCorr1 : kem₁.Correct)
    {n : ℕ} {k1 e1 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (pk₂ sk₂ ct₂Star : List Bool) (req : Unit × List Bool) :
    (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n k1.1 e1.1 e1.2 pk₂ sk₂ ct₂Star req).run
        (fun q => pure (if q.2 == e1.2 then []
          else encSilentOption encBits
            (if kem₁.ctSpace n q.2 then kem₁.decaps n k1.2 q.2 else none))) =
      pure (if req.2 == encHybridCiphertext ⟨e1.2, ct₂Star⟩ then []
        else encSilentOption encBits
          (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
            (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
              (encHybridSecretKey ⟨k1.2, sk₂, k1.1, pk₂⟩) req.2
          else none)) := by
  rw [run_hybridLeftCCAHandler hWF1]
  simp only [hybridWordKEM, Decoder.decode_enc]
  by_cases hct : (req.2 == encHybridCiphertext ⟨e1.2, ct₂Star⟩) = true
  · simp only [hct, Bool.true_or, ↓reduceIte]
  by_cases hvalid : (isCanonicalHybridCT req.2 &&
      kem₁.ctSpace n (decHybridCiphertext.decode req.2).pq &&
      kem₂.ctSpace n (decHybridCiphertext.decode req.2).trad) = true
  · simp only [hct, hvalid, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hpq : ((decHybridCiphertext.decode req.2).pq == e1.2) = true
    · simp only [↓reduceIte, beq_iff_eq.mp hpq, beq_self_eq_true,
        (hCorr1 n k1 hk1 e1 he1).2, Option.elim_some]
      cases kem₂.decaps n sk₂ (decHybridCiphertext.decode req.2).trad <;>
        simp only [Option.elim_none, Option.elim_some, encSilentOption_none]
    · simp only [hpq, Bool.false_eq_true, ↓reduceIte]
  · simp only [hct, hvalid, Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      encSilentOption_none]

/-- Running `hybridLeftCCAHandler` with an `n`-bit challenge secret `ss₁` against `kem₁`'s oracle
matches `hybridLeftPRFHandler` against `prfOracle (kdfLeft kdf) (inLen n) ss₁`. -/
theorem run_hybridLeftCCAHandler_eq_prf (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    {n : ℕ} {k1 k2 e1 : List Bool × List Bool} {ss₁ : List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (hss₁Len : ss₁.length = n) (ct₂Star : List Bool) (req : Unit × List Bool) :
    (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n k1.1 ss₁ e1.2 k2.1 k2.2 ct₂Star req).run
        (fun q => pure (if q.2 == e1.2 then []
          else encSilentOption encBits
            (if kem₁.ctSpace n q.2 then kem₁.decaps n k1.2 q.2 else none))) =
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 ct₂Star req).run
        fun q => pure (prfOracle (kdfLeft kdf) (inLen n) ss₁ q.2) := by
  rw [run_hybridLeftCCAHandler hWF1]
  simp only [hybridLeftPRFHandler]
  split_ifs with hbad hpq <;> try rfl
  cases hdec2 : kem₂.decaps n k2.2 (decHybridCiphertext.decode req.2).trad with
  | none => rfl
  | some ss₂ =>
    obtain ⟨_, _, _, hsp2⟩ := hybrid_valid_of_not_bad hbad
    have hpk1 := hWF1.pk_length n k1 hk1
    have hss2Len := hWF2.decaps_length n k2.2 _ ss₂ hdec2
    have hqLen := query_length_of_ctxLenSpec hctxLen hss2Len
      (hWF1.encaps_length n k1.1 e1 hpk1 he1).2 (hWF2.ctSpace_length n _ hsp2)
      hpk1 (hWF2.pk_length n k2 hk2)
    have hout := kdf_length_of_kdfLeft hkdfLen hss₁Len hss2Len hqLen
    simp only [Option.elim_some, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, prfOracle, hqLen,
      ↓reduceIte, kdfLeft_append kdf (hss2Len.trans hss₁Len.symm), List.take_of_length_le hout.le]

/-- Under `CombinerDistinct`, updating a random function table at the challenge KDF input does not
change any reply of `hybridLeftPRFHandler`. -/
theorem run_hybridLeftPRFHandler_update_eq (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen) (hDist : CombinerDistinct kem₁ kem₂ ctx)
    {n : ℕ} {k1 k2 e1 e2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (he1 : e1 ∈ (ProbComp.eval (kem₁.encaps n k1.1)).support)
    (he2 : e2 ∈ (ProbComp.eval (kem₂.encaps n k2.1)).support)
    (table : BitString (inLen n) → BitString (outLen n)) (y : BitString (outLen n))
    (req : Unit × List Bool) :
    let xStar := BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)
    (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 req).run
        (fun q => pure (randomFunctionOracle (inLen n) (Function.update table xStar y) q.2)) =
      (hybridLeftPRFHandler kem₁ kem₂ kdf ctx outLen n k1.1 k1.2 e1.2 k2.1 k2.2 e2.2 req).run
        (fun q => pure (randomFunctionOracle (inLen n) table q.2)) := by
  dsimp only
  simp only [hybridLeftPRFHandler]
  split_ifs with hbad hpq <;> try rfl
  cases hdec2 : kem₂.decaps n k2.2 (decHybridCiphertext.decode req.2).trad <;> try rfl
  rename_i ss₂
  obtain ⟨hnotChal, hcan, _, hsp2⟩ := hybrid_valid_of_not_bad hbad
  have hct2Ne : (decHybridCiphertext.decode req.2).trad ≠ e2.2 := fun hEq =>
    (beq_eq_false_iff_ne.mp hnotChal) ((beq_iff_eq.mp hcan).symm.trans
      (congrArg encHybridCiphertext (HybridCiphertext.ext (beq_iff_eq.mp hpq) hEq)))
  have hpk1 := hWF1.pk_length n k1 hk1
  have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen hk1 hk2 he1 he2
  have hqLen := query_length_of_ctxLenSpec hctxLen (hWF2.decaps_length _ _ _ _ hdec2)
    (hWF1.encaps_length n k1.1 e1 hpk1 he1).2 (hWF2.ctSpace_length _ _ hsp2)
    hpk1 (hWF2.pk_length n k2 hk2)
  have hNeBit : BitString.ofList (inLen n)
      (ss₂ ++ ctx ⟨n, e1.2, (decHybridCiphertext.decode req.2).trad, k1.1, k2.1⟩) ≠
      BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩) :=
    fun hEq => hDist n k1 k2 hk1 hk2 e1 e2 he1 he2 _ ss₂ hsp2 hct2Ne hdec2 (by
      simpa only [BitString.ofFn_ofList hqLen, BitString.ofFn_ofList hqLenStar] using
        congrArg List.ofFn hEq)
  simp only [Option.elim_some, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, randomFunctionOracle,
    hqLen, ↓reduceIte, Function.update_of_ne hNeBit]

/-- Pointwise decapsulation-reply swap symmetry between `hybridWordKEM` and its component-swapped
twin, truncated to `outLen n + 1` bits. -/
theorem swap_hybrid_decaps_reply (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length →
      (kdfRight kdf k q).length = outLen k.length)
    {n : ℕ} {k1 k2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support) (w : List Bool) :
    let H := hybridWordKEM kem₁ kem₂ kdf ctx
    let H' := hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)
    List.take (outLen n + 1) (encSilentOption encBits
      (if H'.ctSpace n (swapHybridCTWord w) then
        H'.decaps n (encHybridSecretKey ⟨k2.2, k1.2, k2.1, k1.1⟩) (swapHybridCTWord w)
      else none)) =
    encSilentOption encBits
      (if H.ctSpace n w then
        H.decaps n (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) w
      else none) := by
  dsimp only
  by_cases hcan : isCanonicalHybridCT w = true
  · obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, w = encHybridCiphertext ⟨c1, c2⟩ :=
      ⟨_, _, (beq_iff_eq.mp hcan).symm⟩
    simp only [swapHybridCTWord_enc, hybridWordKEM, Decoder.decode_enc, isCanonicalHybridCT_enc,
      Bool.true_and, Function.comp_apply, swapKDFInput, swapContextInput,
      Bool.and_comm (kem₂.ctSpace n c2)]
    split_ifs with hsp
    · obtain ⟨hsp1, hsp2⟩ := (Bool.and_eq_true _ _).mp hsp
      cases hd1 : kem₁.decaps n k1.2 c1 <;> cases hd2 : kem₂.decaps n k2.2 c2 <;>
        simp only [Option.elim_none, Option.elim_some, encSilentOption_none, List.take_nil]
      rename_i ss1 ss2
      have hq := query_length_of_ctxLenSpec hctxLen (hWF1.decaps_length _ _ _ _ hd1)
        (hWF1.ctSpace_length _ _ hsp1) (hWF2.ctSpace_length _ _ hsp2)
        (hWF1.pk_length n k1 hk1) (hWF2.pk_length n k2 hk2)
      have hout : (kdf ⟨ss1, ss2, ctx ⟨n, c1, c2, k1.1, k2.1⟩⟩).length = outLen n := by
        simpa only [Function.comp_apply, swapKDFInput] using
          kdf_length_of_kdfLeft (kdf := kdf ∘ swapKDFInput) hkdfLen
            (hWF2.decaps_length _ _ _ _ hd2) (hWF1.decaps_length _ _ _ _ hd1) hq
      simp only [encSilentOption_some, encBits_apply,
        List.take_of_length_le (by simp only [List.length_cons, hout, le_rfl] :
          (true :: kdf ⟨ss1, ss2, ctx ⟨n, c1, c2, k1.1, k2.1⟩⟩).length ≤ outLen n + 1)]
    · simp only [encSilentOption_none, List.take_nil]
  · simp only [swapHybridCTWord, hybridWordKEM, Bool.eq_false_iff.mpr hcan, Bool.false_eq_true,
      ↓reduceIte, Bool.false_and, encSilentOption_none, List.take_nil]

private theorem swapHybridCTWord_beq_enc (a b w : List Bool) :
    (swapHybridCTWord w == encHybridCiphertext ⟨b, a⟩) =
      (w == encHybridCiphertext ⟨a, b⟩) := by
  by_cases hcan : isCanonicalHybridCT w = true
  · obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, w = encHybridCiphertext ⟨c1, c2⟩ :=
      ⟨_, _, (beq_iff_eq.mp hcan).symm⟩
    simp only [swapHybridCTWord_enc, beq_eq_beq, encHybridCiphertext.injective.eq_iff,
      HybridCiphertext.mk.injEq, and_comm]
  · have hne (x y : List Bool) : (w == encHybridCiphertext ⟨x, y⟩) = false :=
      beq_eq_false_iff_ne.mpr fun h => hcan (h ▸ isCanonicalHybridCT_enc _)
    simp only [swapHybridCTWord, Bool.eq_false_iff.mpr hcan, Bool.false_eq_true, ↓reduceIte, hne]

/-- Pointwise punctured Phase-2 decapsulation-reply swap symmetry between `hybridWordKEM` and its
component-swapped twin (returning `[]` on the swapped challenge ciphertext and truncating
non-challenge replies to `outLen n + 1` bits). -/
theorem swap_hybrid_phase2_reply (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length →
      (kdfRight kdf k q).length = outLen k.length)
    {n : ℕ} {k1 k2 : List Bool × List Bool}
    (hk1 : k1 ∈ (ProbComp.eval (kem₁.keyGen n)).support)
    (hk2 : k2 ∈ (ProbComp.eval (kem₂.keyGen n)).support)
    (ct₁Star ct₂Star w : List Bool) :
    let H := hybridWordKEM kem₁ kem₂ kdf ctx
    let H' := hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)
    List.take (outLen n + 1)
      (if (swapHybridCTWord w == encHybridCiphertext ⟨ct₂Star, ct₁Star⟩) = true then []
      else encSilentOption encBits
        (if H'.ctSpace n (swapHybridCTWord w) then
          H'.decaps n (encHybridSecretKey ⟨k2.2, k1.2, k2.1, k1.1⟩) (swapHybridCTWord w)
        else none)) =
    if (w == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩) = true then []
    else encSilentOption encBits
      (if H.ctSpace n w then
        H.decaps n (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) w
      else none) := by
  dsimp only
  rw [swapHybridCTWord_beq_enc]
  by_cases hhit : (w == encHybridCiphertext ⟨ct₁Star, ct₂Star⟩) = true
  · simp only [hhit, ↓reduceIte, List.take_nil]
  · simp only [hhit]
    exact swap_hybrid_decaps_reply hWF1 hWF2 hctxLen hkdfLen hk1 hk2 w

private theorem eval_kemCCARealGame_hybridToLeftKEMCCA (kem₂ : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (hWF1 : kem₁.WellFormed) (hCorr1 : kem₁.Correct) (showReal : Bool) (A : OracleDistinguisher)
    (n : ℕ) :
    ProbComp.eval (kem₁.ccaRealGame
      (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) n) =
      ProbComp.eval (if showReal then (hybridWordKEM kem₁ kem₂ kdf ctx).ccaRealGame A n
        else (hybridWordKEM kem₁ kem₂ kdf ctx).ccaIdealGame outLen A n) := by
  have hLeft := eval_kemCCAGame_eq_run kem₁ id true
    (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) n
  simp only [↓reduceIte, pure_bind] at hLeft
  rw [hLeft, eval_hybridWordKEM_ccaGame_eq_run]
  simp only [hybridToLeftKEMCCA, Decoder.decode_enc, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, pmf_norm]
  peel_binds k1 e1 k2 e2 kStar
  rw [ProbOracleComp.run_simulate]
  congr 2
  exact funext (run_hybridLeftCCAHandler_eq_real hWF1 hCorr1 k1_mem e1_mem k2.1 k2.2 e2.2)

private theorem eval_kemCCAIdealGame_hybridToLeftKEMCCA_eq_prfReal
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (showReal : Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (kem₁.ccaIdealGame id
      (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) n) =
      ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
        (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen showReal A) n) := by
  have hIdeal := eval_kemCCAGame_eq_run kem₁ id false
    (hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen showReal A) n
  simp only [Bool.false_eq_true, ↓reduceIte] at hIdeal
  rw [hIdeal]
  simp only [prfRealGame, hybridToLeftKEMCCA, hybridToLeftPRF, hybridToLeftPRFBody,
    Decoder.decode_enc, id_eq, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind]
  peel_binds k1 e1 ss₁ k2 e2
  have hss₁Len : ss₁.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ ss₁_mem)
  have hHandler := funext (run_hybridLeftCCAHandler_eq_prf (kdf := kdf) (outLen := outLen)
    hWF1 hWF2 hctxLen hkdfLen k1_mem k2_mem e1_mem hss₁Len e2.2)
  cases showReal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_simulate, ProbComp.eval_bind, hHandler]
  | true =>
    have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
    have hss2Star := (hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 k2_mem) e2_mem).1
    have hout := kdf_length_of_kdfLeft hkdfLen hss₁Len hss2Star hqLenStar
    simp only [↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_simulate, ProbComp.eval_pure, PMF.pure_bind,
      map_pure, pure_bind, prfOracle, hqLenStar, kdfLeft_append kdf (hss2Star.trans hss₁Len.symm),
      List.take_of_length_le hout.le, hHandler]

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
  let g (b : Bool) :=
    ProbComp.eval (prfIdealGame inLen outLen (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen b A) n)
  have h34 : g true = g false := by
    simp only [g, prfIdealGame, hybridToLeftPRF, hybridToLeftPRFBody, ↓reduceIte,
      Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
    pmf_hoist (ProbComp.eval (kem₁.keyGen n))
    pmf_hoist (ProbComp.eval (kem₂.keyGen n))
    peel_binds k2 k1
    pmf_hoist (ProbComp.eval (kem₁.encaps n k1.1))
    pmf_hoist (ProbComp.eval (kem₂.encaps n k2.1))
    peel_binds e2 e1
    have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
    let xStar := BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_uniform,
      BitString.eval_sampleList, BitString.uniformList, map_pure, pmf_norm, randomFunctionOracle,
      hqLenStar, ↓reduceIte, List.take_of_length_le (List.length_ofFn.le)]
    rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => xStar) (fun _ _ => rfl)]
    peel_binds table y
    rw [Function.update_self, ProbOracleComp.run_simulate, ProbOracleComp.run_simulate]
    congr 2
    exact funext (run_hybridLeftPRFHandler_update_eq (kdf := kdf) hWF1 hWF2 hctxLen hDist
      k1_mem k2_mem e1_mem e2_mem table y)
  let f := hybridToLeftKEMCCA kem₁ kem₂ kdf ctx outLen
  have h0 := eval_kemCCARealGame_hybridToLeftKEMCCA kem₂ kdf ctx outLen hWF1 hCorr1 true A n
  have h7 := eval_kemCCARealGame_hybridToLeftKEMCCA kem₂ kdf ctx outLen hWF1 hCorr1 false A n
  simp only [↓reduceIte, Bool.false_eq_true] at h0 h7
  have h12 := eval_kemCCAIdealGame_hybridToLeftKEMCCA_eq_prfReal hWF1 hWF2 hctxLen hkdfLen true A n
  have h65 := eval_kemCCAIdealGame_hybridToLeftKEMCCA_eq_prfReal hWF1 hWF2 hctxLen hkdfLen false A n
  dsimp only [g] at h34
  rw [← h0, ← h7, ← h12, ← h34, ← h65]
  game_trans [ProbComp.eval (kem₁.ccaIdealGame id (f true A) n),
    ProbComp.eval (prfIdealGame inLen outLen (hybridToLeftPRF kem₁ kem₂ kdf ctx outLen true A) n),
    ProbComp.eval (kem₁.ccaIdealGame id (f false A) n)] using [le_rfl, le_rfl, le_rfl, le_rfl]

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
    (hkdf.comp (by realize_ppt [swapKDFInput]))
    (hctx.comp (by realize_ppt [swapContextInput]))
    (fun c hc2 hc1 hp2 hp1 => hctxLen (swapContextInput c) hc1 hc2 hp1 hp2) hDistRight
  intro A hA
  refine (hSwapSec _ (isOraclePPT_swapHybridAdversary houtLen hA)).congr fun n => ?_
  let H := hybridWordKEM kem₁ kem₂ kdf ctx
  let H' := hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)
  have hSwap (isReal : Bool) :
      ProbComp.eval (if isReal then H.ccaRealGame A n else H.ccaIdealGame outLen A n) =
      ProbComp.eval (if isReal then H'.ccaRealGame (swapHybridAdversary outLen A) n
        else H'.ccaIdealGame outLen (swapHybridAdversary outLen A) n) := by
    rw [eval_hybridWordKEM_ccaGame_eq_run, eval_hybridWordKEM_ccaGame_eq_run]
    simp only [Function.comp_apply, swapKDFInput, swapContextInput, pmf_norm]
    peel_binds k1 k2 e1 e2 kStar
    simp only [swapHybridAdversary, Decoder.decode_enc, ProbOracleComp.run_simulate]
    congr 2
    funext req
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
    exact congrArg pure (by
      simpa only [Function.comp_def, swapKDFInput, swapContextInput] using
        (swap_hybrid_phase2_reply (kdf := kdf) hWF1 hWF2 hctxLen hPRFRight.length_eq
          k1_mem k2_mem e1.2 e2.2 req.2).symm)
  simpa only [↓reduceIte, Bool.false_eq_true] using
    congrArg₂ Game.advantage (hSwap true).symm (hSwap false).symm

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
    realize_ppt [qsfWordContext]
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
  have _ := (Decoder.option Decoder.bits).computableInPolyTime
  realize_oracle_ppt [brokenCombinerWordAttack]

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
  have hEval (isReal : Bool) :
      ProbComp.eval (if isReal then H.ccaRealGame brokenCombinerWordAttack n
        else H.ccaIdealGame id brokenCombinerWordAttack n) =
      ProbComp.eval (do
        let k1 ← kemPQ.keyGen n
        let k2 ← kemTrad.keyGen n
        let e1 ← kemPQ.encaps n k1.1
        let e2 ← kemTrad.encaps n k2.1
        (if isReal then pure (kdf ⟨e1.1, e2.1, []⟩) else BitString.sampleList n) >>= fun kChal =>
          return (kdf ⟨e1.1, e2.1, []⟩ == kChal)) := by
    rw [eval_hybridWordKEM_ccaGame_eq_run]
    simp only [addMalleableTagWord, id_eq, pmf_norm]
    peel_binds k1 k2 e1 e2 kChal
    obtain ⟨hsp1, hdec1⟩ := hCorr1 n k1 k1_mem e1 e1_mem
    obtain ⟨hsp2, hdec2⟩ := hCorr2 n k2 k2_mem e2 e2_mem
    have hss1 := (hWF1.encaps_length n k1.1 e1 (hWF1.pk_length n k1 k1_mem) e1_mem).1
    have hss2 := (hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 k2_mem) e2_mem).1
    have hne : (encHybridCiphertext ⟨e1.2, true :: e2.2⟩ ==
        encHybridCiphertext ⟨e1.2, false :: e2.2⟩) = false :=
      beq_eq_false_iff_ne.mpr fun hEq => by
        cases congrArg HybridCiphertext.trad (encHybridCiphertext.injective hEq)
    have hlen : (encSilentOption encBits (some (kdf ⟨e1.1, e2.1, []⟩))).length ≤ n + 1 := by
      simp only [encSilentOption_some, encBits_apply, List.length_cons,
        hkdfLen e1.1 e2.1 (hss1.trans hss2.symm), hss1, le_rfl]
    simp only [brokenCombinerWordAttack, hybridWordKEM, Decoder.decode_enc,
      List.drop_succ_cons, List.drop_zero, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, hne,
      Bool.false_eq_true, ↓reduceIte, isCanonicalHybridCT_enc, hsp1, hsp2, Bool.and_self, hdec1,
      hdec2, Option.elim_some, List.take_of_length_le hlen, ProbComp.eval_pure]
  have hReal : ProbComp.eval (H.ccaRealGame brokenCombinerWordAttack n) = PMF.pure true := by
    simpa only [↓reduceIte, beq_self_eq_true, pmf_norm, PMF.bind_const] using hEval true
  let μ : PMF (BitString n) := ProbComp.eval (do
    let k1 ← kemPQ.keyGen n
    let k2 ← kemTrad.keyGen n
    let e1 ← kemPQ.encaps n k1.1
    let e2 ← kemTrad.encaps n k2.1
    return BitString.ofList n (kdf ⟨e1.1, e2.1, []⟩))
  have hIdeal : ProbComp.eval (H.ccaIdealGame id brokenCombinerWordAttack n) =
      μ.bind fun v => (PMF.uniformOfFintype (BitString n)).bind fun s =>
        (PMF.pure v).map fun s' => decide (s' = s) := by
    rw [show ProbComp.eval (H.ccaIdealGame id brokenCombinerWordAttack n) = _ from by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hEval false]
    simp only [μ, BitString.eval_sampleList, BitString.uniformList, pmf_norm]
    peel_binds k1 k2 e1 e2 s
    have hss1 := (hWF1.encaps_length n k1.1 e1 (hWF1.pk_length n k1 k1_mem) e1_mem).1
    have hkLen := (hkdfLen e1.1 e2.1 (hss1.trans (hWF2.encaps_length n k2.1 e2
      (hWF2.pk_length n k2 k2_mem) e2_mem).1.symm)).trans hss1
    congr 1
    simp only [beq_eq_decide, decide_eq_decide]
    exact ⟨fun h => by rw [h, BitString.ofList_ofFn],
      fun h => by rw [← h, BitString.ofFn_ofList hkLen]⟩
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
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le (hSec _ isOraclePPT_brokenCombinerWordAttack)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩))
  dsimp only
  rw [advantage_brokenCombinerWordAttack_eq hCorr1 hCorr2 hWF1 hWF2 hkdfLen n]
  have h2 : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
  exact le_tsub_of_add_le_left
    ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) h2) (1 / 2)).trans_eq
      (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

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
      ¬ Game.Indistinguishable
        (fun D n => ProbComp.eval ((hybridWordKEM bitWordKEM (addMalleableTagWord bitWordKEM)
          (fun x => x.ss₁) (fun _ => [])).ccaRealGame D n))
        (fun D n => ProbComp.eval ((hybridWordKEM bitWordKEM (addMalleableTagWord bitWordKEM)
          (fun x => x.ss₁) (fun _ => [])).ccaIdealGame id D n))
        (IsOraclePPT encBool) := by
  have hlen {n k} (hk : k ∈ (ProbComp.eval (BitString.sampleList n)).support) : k.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
  have hCorr : bitWordKEM.Correct := fun n _ _ kc hkc => by
    supp_cases hkc [bitWordKEM] with ⟨k, hk, rfl⟩
    simp only [bitWordKEM, hlen hk, beq_self_eq_true, ↓reduceIte, and_self]
  have hWF : bitWordKEM.WellFormed :=
    ⟨fun _ _ h => by
       supp_cases h [bitWordKEM] with ⟨pk, hpk, rfl⟩
       exact hlen hpk,
     fun _ _ _ _ h => by
       supp_cases h [bitWordKEM] with ⟨k, hk, rfl⟩
       exact ⟨hlen hk, hlen hk⟩,
     fun _ _ h => by simpa only [bitWordKEM, id_eq, beq_iff_eq] using h,
     fun _ _ _ _ hd => by
       simp only [bitWordKEM] at hd
       split_ifs at hd with hl
       exact (Option.some.inj hd).symm ▸ (beq_iff_eq.mp hl)⟩
  exact ⟨⟨by realize_ppt [bitWordKEM], by realize_ppt [bitWordKEM], by realize_ppt [bitWordKEM],
      by realize_ppt [bitWordKEM], by realize_ppt [bitWordKEM], by realize_ppt [bitWordKEM]⟩,
    hWF, hCorr, fun n => hCorr.toKEM n,
    not_wordINDCCA_naiveCombiner hCorr hCorr hWF hWF (fun _ _ _ => rfl)⟩

end WordNonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
