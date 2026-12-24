/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Commitment
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.IntegrityAndCCA
public import CslibFrontier.Crypto.Computational.MAC.Scheme
public import CslibFrontier.Crypto.Computational.OneWay.Weak
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation
import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Computational.LubyRackoff
import CslibFrontier.Crypto.Computational.NaorReingold.PRF
import CslibFrontier.Crypto.Computational.OneWay.LiuPass
import CslibFrontier.Crypto.Computational.OneWay.MCSP
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Crypto.Computational.PRGToOneWay

/-!
# Uniform Minicrypt Equivalence and Complexity-Separation Atlas

This synthesis module unifies six characterizations of uniform Minicrypt into a single `List.TFAE`,
and wires every Minicrypt node—along with collision-resistant hashing and deterministic-setup
Decisional Diffie–Hellman—to the core symmetric/commitment primitive suite and the Kabanets–Cai
`MCSP ∉ BPP` complexity separation. The foundational fixed-width `PRF → PRG → OWF` reductions
(`prfTwoBlockPRG`, `prfTwoBlockReduction`, `PseudorandomFunction.exists_pseudorandomGenerator`,
`PseudorandomFunction.oneWay_prfTwoBlockPRG`, `PseudorandomFunction.exists_oneWay`) live in
`PseudorandomFunction.ToPRG`, `PseudorandomFunction.ToPRGConcrete`, and `OneWayToPRF`.

1. **Six-way Minicrypt equivalence (`tfae_minicrypt`)**: combines weak-to-strong OWF amplification
   (`exists_oneWay_iff_exists_weakOneWay` in `OneWay.Amplification`, [LiuPass2020], §2.1,
   Theorem 2.3, p. 8; historical attribution [Yao1982], [Goldreich2001]), uniform strong one-way
   functions (`OneWay`, [Goldreich1998Fragments], Definition 2.2.1, p. 29; [BonehShoup2023],
   §8.11.1, Definition 8.6, p. 336), OWF-to-PRG equivalence
   (`exists_oneWay_iff_exists_pseudorandomGenerator` in `PRGToOneWay`, [HILL1999],
   [Holenstein2006]), OWF-to-PRF equivalence (`OneWay.exists_pseudorandomFunction` and
   `PseudorandomFunction.exists_oneWay` in `OneWayToPRF`, [GGM1986], [BonehShoup2023], §4.4.4,
   Theorem 4.8, p. 138), one-time signature equivalence
   (`exists_oneWay_iff_exists_oneTimeSignature` in `OneWayToSignature`, [BonehShoup2023],
   Chapter 14, p. 583, and Section 14.1, pp. 584-585; historical attribution [Lamport1979]), and
   the Liu-Pass Kolmogorov-complexity characterization
   (`exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat` in `OneWay.LiuPass`,
   [LiuPass2020], §3, Theorem 3.1, p. 9) into one six-way `List.TFAE` over
   `minicryptCharacterizations`.
2. **Multi-hop Minicrypt primitives, complexity separation, and incoming bridges
   (`MinicryptPrimitives`, `minicrypt_consequences_of_mem`,
   `HashFamily.minicrypt_consequences`, `PrimeOrderGroupFamily.DDH.minicrypt_consequences`)**:
   any characterization in `minicryptCharacterizations` implies all six characterizations, the
   core symmetric/commitment primitives realized from uniform Minicrypt—a strong PRP
   (`PseudorandomFunction.strongPRP_lubyRackoff4Cipher`, four-round Luby–Rackoff; strongly secure
   block ciphers as in [BonehShoup2023], §4.1.3 and Exercise 4.9; primary [LubyRackoff1988]
   uninspected, four-round strong PRP source audit and registration tracked in `#6060`), an
   authenticated symmetric cipher (`PseudorandomFunction.authenticatedEncryption_prfEncryptThenMAC`,
   PRF Encrypt-then-MAC, [BonehShoup2023], §9.4.1, Theorem 9.2, pp. 367–368, which implies
   `INDCCA` via `SymmetricCipher.AuthenticatedEncryption.indcca`), a strongly unforgeable MAC
   (`PseudorandomFunction.sufCma_prfMAC`, [BonehShoup2023], §6.3, Theorem 6.2, pp. 223–224), and a
   statistically binding bit commitment scheme (`GenerableBitCommitmentScheme`,
   `OneWay.exists_generableBitCommitmentScheme`, after [Naor1991])—and the Kabanets–Cai separation
   `MCSP ∉ Complexity.BPP MCSP.encInstance` (`not_pseudorandomFunction_of_MCSP_mem_BPP`,
   [KabanetsCai2000]), which strictly implies `SAT ∉ BPP`, `NP ⊄ BPP`, and `P ≠ NP` via
   `MCSP.mem_NP`, `CookLevin.SAT_npComplete`, `Complexity.PolyTimeReducible.mem_BPP`, and
   `Complexity.P_subset_BPP`. Multi-hop bridges wire collision-resistant hash families
   (`HashFamily`, [KatzLindell2020], Exercise 8.4; covering `2n → n` `CompressionFamily` via
   `CompressionFamily.hashFamily_merkleDamgard`) and deterministic-setup Decisional Diffie–Hellman
   (`PrimeOrderGroupFamily.DDH`, [NaorReingold2004], §4.1, Construction 4.2 and Theorem 4.3,
   composed with `DDH.exists_pseudorandomGenerator` and [GGM1986]) directly into the same unified
   conclusion.

## Model and scope notes

* **Uniform bit-commitment hiding (`GenerableBitCommitmentScheme` vs. [Naor1991]):**
  `MinicryptPrimitives.exists_bitCommitment` provides `Nonempty GenerableBitCommitmentScheme`, whose
  hiding property `GenerableStatefulHiding` restricts to uniform deterministic polynomial-time
  auxiliary-input families (`aux : ℕ → List Bool`), strictly weaker than the arbitrary polynomially
  bounded auxiliary-input hiding (`StatefulHiding`, `BitCommitmentScheme`) of [Naor1991], §2,
  pp. 3–4 (matching `Commitment.lean`; full `BitCommitmentScheme` is obtained from nonuniform
  one-way functions via `NonuniformOneWay.exists_bitCommitmentScheme`).
* **Four-round Luby–Rackoff strong PRP source status (`#6060`):**
  `PseudorandomFunction.strongPRP_lubyRackoff4Cipher` follows the strongly secure block-cipher
  definition of [BonehShoup2023], §4.1.3 and Exercise 4.9; primary [LubyRackoff1988] has not been
  inspected locally, and source audit and registration for the four-round strong PRP theorem are
  tracked in `#6060` (matching `LubyRackoff.lean`).

## Main definitions

* `Cslib.Crypto.minicryptCharacterizations`: the list of six equivalent uniform Minicrypt
  characterizations unified in `tfae_minicrypt`.
* `Cslib.Crypto.MinicryptPrimitives`: bundled existence of a strong PRP, an authenticated
  symmetric cipher, a SUF-CMA MAC, and a statistically binding bit commitment scheme with uniform
  `GenerableStatefulHiding`.

## Main results

* `Cslib.Crypto.tfae_minicrypt`: six-way `List.TFAE` over `minicryptCharacterizations`.
* `Cslib.Crypto.minicrypt_consequences_of_mem`: any node in `minicryptCharacterizations` implies
  all six nodes, `MinicryptPrimitives`, and `MCSP ∉ Complexity.BPP MCSP.encInstance`.
* `Cslib.Crypto.HashFamily.minicrypt_consequences`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.minicrypt_consequences`: multi-hop bridges from
  collision-resistant hashing and deterministic-setup DDH into Minicrypt, `MinicryptPrimitives`,
  and `MCSP ∉ Complexity.BPP MCSP.encInstance`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], §4.1.3 and Exercise 4.9 (strongly secure block ciphers), §4.4.4
  (Theorem 4.8, p. 138), §6.3 (Theorem 6.2, pp. 223–224), §8.11.1 (Definition 8.6, p. 336),
  §9.4.1 (Theorem 9.2, pp. 367-368), Chapter 14 (Definition 14.1, p. 583), and Section 14.1
  (basic Lamport scheme `S_L` and Theorem 14.1, pp. 584-585).
* [O. Goldreich, *Foundations of Cryptography (Fragments of a Book – Version
  2.03)*][Goldreich1998Fragments], Definition 2.2.1 (strong one-way functions, p. 29).
* [O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*][Goldreich2001] (historical
  attribution; published 2001 volume not inspected locally—see [Goldreich1998Fragments] for the
  inspected draft and [LiuPass2020], Theorem 2.3 for weak-to-strong amplification).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3.
* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby,
  *A Pseudorandom Generator from Any One-Way Function*][HILL1999].
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions*][Holenstein2006], Sections 4–5.
* [V. Kabanets, J.-Y. Cai, *Circuit Minimization Problem*][KabanetsCai2000] (primary paper not
  inspected locally; theorem number unverified).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Exercise 8.4.
* [L. Lamport, *Constructing Digital Signatures from a One-Way Function*][Lamport1979] (historical
  attribution; primary technical report not inspected—see [BonehShoup2023], §14.1).
* [Y. Liu, R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020], full version
  `arXiv:2009.11514v1`, Section 2.1 (Definition 2.2, p. 7; Theorem 2.3, p. 8) and Section 3
  (Theorem 3.1, p. 9).
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988] (historical attribution; primary paper not inspected locally—see
  [BonehShoup2023], §4.1.3 and Exercise 4.9; four-round strong PRP source audit and registration
  tracked in `#6060`).
* [M. Naor, *Bit Commitment Using Pseudorandomness*][Naor1991], Section 2 (pp. 3–4) and Section 3
  (pp. 5–6) of the author's copy (see model-gap note above for `GenerableBitCommitmentScheme`).
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.1 (Construction 4.2 and Theorem 4.3).
* [A. C. Yao, *Theory and Application of Trapdoor Functions*][Yao1982] (historical attribution;
  primary paper not inspected locally—see [LiuPass2020], Theorem 2.3).
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-! ### Six-way equivalence of Impagliazzo's Minicrypt -/

/-- The six equivalent characterizations of uniform Minicrypt unified in `tfae_minicrypt`:
weak one-way functions, strong one-way functions, pseudorandom generators, pseudorandom
functions, one-time EUF-CMA digital signature schemes, and average-case mild hardness of
polynomial-time-bounded Kolmogorov complexity. -/
abbrev minicryptCharacterizations : List Prop :=
  [ ∃ f : List Bool → List Bool, WeakOneWay f,
    ∃ f : List Bool → List Bool, OneWay f,
    ∃ (g : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator g ℓ,
    ∃ F : List Bool → List Bool → List Bool, PseudorandomFunction F,
    ∃ S : SignatureScheme, S.OneTimeEUFCMA,
    ∃ p : Polynomial ℕ, ∃ hp : ∀ n, n + 1 ≤ p.eval n,
      Complexity.MildlyHardOnAverage fun x =>
        Kolmogorov.timeBoundedNat (fun n => p.eval n) x
          (Kolmogorov.timeBounded_ne_top (hp x.length)) ]

/-- **Six-way equivalence of uniform Minicrypt**: weak one-way functions ([LiuPass2020], §2.1,
Theorem 2.3; historical attribution [Yao1982], [Goldreich2001]), strong one-way functions
([Goldreich1998Fragments], Definition 2.2.1; [BonehShoup2023], §8.11.1, Definition 8.6),
pseudorandom generators ([HILL1999], [Holenstein2006]), length-preserving pseudorandom functions
([GGM1986], [BonehShoup2023], §4.4.4, Theorem 4.8), one-time EUF-CMA digital signature schemes
([BonehShoup2023], §14.1; historical attribution [Lamport1979]), and average-case mild hardness of
polynomial-time-bounded Kolmogorov complexity ([LiuPass2020], §3, Theorem 3.1) are mutually
equivalent. -/
theorem tfae_minicrypt : List.TFAE minicryptCharacterizations := by
  refine List.tfae_of_forall (b := ∃ f : List Bool → List Bool, OneWay f) fun P hP => ?_
  simp only [minicryptCharacterizations, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_oneWay_iff_exists_weakOneWay.symm
  · exact Iff.rfl
  · exact exists_oneWay_iff_exists_pseudorandomGenerator.symm
  · exact ⟨fun ⟨_, hF⟩ => hF.exists_oneWay, fun ⟨_, hf⟩ => hf.exists_pseudorandomFunction⟩
  · exact exists_oneWay_iff_exists_oneTimeSignature.symm
  · exact exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat.symm

/-! ### Multi-hop Minicrypt primitives, complexity separation, and incoming bridges -/

/-- Bundled core symmetric-key and commitment primitives realizable in uniform Minicrypt:
a strong pseudorandom permutation (`BlockCipher.StrongPRP`), an authenticated symmetric cipher
(`SymmetricCipher.AuthenticatedEncryption`, which also implies `INDCCA` via
`SymmetricCipher.AuthenticatedEncryption.indcca`), a strongly unforgeable message authentication
code (`MACScheme.SUFCMA`), and a statistically binding bit commitment scheme with uniform
poly-time-generable auxiliary-input hiding (`GenerableBitCommitmentScheme`, strictly weaker than
arbitrary polynomially bounded auxiliary-input hiding in [Naor1991]). -/
structure MinicryptPrimitives : Prop where
  /-- Existence of a strong pseudorandom permutation (four-round Luby–Rackoff). -/
  exists_strongPRP : ∃ E : BlockCipher, E.StrongPRP
  /-- Existence of an authenticated symmetric cipher (PRF Encrypt-then-MAC). -/
  exists_authenticatedCipher : ∃ E : SymmetricCipher, E.AuthenticatedEncryption
  /-- Existence of a strongly unforgeable MAC (`MACScheme.SUFCMA`). -/
  exists_sufCmaMAC : ∃ M : MACScheme, M.SUFCMA
  /-- Existence of a statistically binding bit commitment scheme with uniform
  `GenerableStatefulHiding` (strictly weaker than arbitrary auxiliary-input hiding in
  [Naor1991]). -/
  exists_bitCommitment : Nonempty GenerableBitCommitmentScheme

/-- **Unified multi-hop Minicrypt consequences**: any one of the six characterizations in
`minicryptCharacterizations` implies all six characterizations, the full `MinicryptPrimitives`
suite (four-round Luby–Rackoff strong PRP following [BonehShoup2023], §4.1.3 and Exercise 4.9,
with primary [LubyRackoff1988] uninspected and audit tracked in `#6060`; PRF Encrypt-then-MAC
authenticated encryption [BonehShoup2023], §9.4.1; `prfMAC` SUF-CMA MAC [BonehShoup2023], §6.3;
and Naor statistically binding bit commitments with uniform `GenerableStatefulHiding`, strictly
weaker than arbitrary auxiliary-input hiding in [Naor1991]), and Kabanets–Cai's complexity
separation `MCSP ∉ Complexity.BPP MCSP.encInstance` ([KabanetsCai2000], which strictly implies
`SAT ∉ BPP`, `NP ⊄ BPP`, and `P ≠ NP`). -/
theorem minicrypt_consequences_of_mem {P : Prop} (hP : P ∈ minicryptCharacterizations) (h : P) :
    (∀ Q ∈ minicryptCharacterizations, Q) ∧
      MinicryptPrimitives ∧
      MCSP ∉ Complexity.BPP MCSP.encInstance := by
  have hall : ∀ Q ∈ minicryptCharacterizations, Q := fun Q hQ => (tfae_minicrypt P hP Q hQ).mp h
  obtain ⟨f, hf⟩ : ∃ f : List Bool → List Bool, OneWay f := hall _ (by simp)
  obtain ⟨F, hF⟩ : ∃ F : List Bool → List Bool → List Bool, PseudorandomFunction F :=
    hall _ (by simp)
  refine ⟨hall,
    { exists_strongPRP := ⟨_, hF.strongPRP_lubyRackoff4Cipher⟩
      exists_authenticatedCipher := ⟨_, hF.authenticatedEncryption_prfEncryptThenMAC⟩
      exists_sufCmaMAC := ⟨_, hF.sufCma_prfMAC⟩
      exists_bitCommitment := hf.exists_generableBitCommitmentScheme },
    fun hM => not_pseudorandomFunction_of_MCSP_mem_BPP hM F hF⟩

/-- **Collision-resistant hash family bridge**: any uniform `HashFamily` ([KatzLindell2020],
Exercise 8.4; covering any `2n → n` `CompressionFamily` via
`CompressionFamily.hashFamily_merkleDamgard`) implies all six characterizations in
`minicryptCharacterizations`, the full `MinicryptPrimitives` suite, and
`MCSP ∉ Complexity.BPP MCSP.encInstance`. -/
theorem HashFamily.minicrypt_consequences
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (∀ Q ∈ minicryptCharacterizations, Q) ∧
      MinicryptPrimitives ∧
      MCSP ∉ Complexity.BPP MCSP.encInstance :=
  minicrypt_consequences_of_mem (by simp) hH.exists_oneWay

/-- **Decisional Diffie–Hellman bridge**: deterministic-setup `DDH` over any polynomial-time
`PrimeOrderGroupFamily` ([NaorReingold2004], §4.1, Construction 4.2 and Theorem 4.3) implies all
six characterizations in `minicryptCharacterizations`, the full `MinicryptPrimitives` suite, and
`MCSP ∉ Complexity.BPP MCSP.encInstance`. -/
theorem PrimeOrderGroupFamily.DDH.minicrypt_consequences
    {F : PrimeOrderGroupFamily} {desc : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (∀ Q ∈ minicryptCharacterizations, Q) ∧
      MinicryptPrimitives ∧
      MCSP ∉ Complexity.BPP MCSP.encInstance :=
  minicrypt_consequences_of_mem (by simp) (hDDH.exists_pseudorandomFunction hdesc)

end Cslib.Crypto
