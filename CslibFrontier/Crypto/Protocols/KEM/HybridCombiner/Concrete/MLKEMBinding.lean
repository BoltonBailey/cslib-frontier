/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CCA2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational `C2PRI` and `LEAK-BIND` Reductions for `MLKEMTransform`

This module formalizes word-level `MLKEMTransform` over any explicit-coin public-key encryption
family `P : FujisakiOkamoto.WordPKE`, a domain-separated collision-resistant hash family `H`
(modeling SHA3-256 `H`, SHA3-512 `G`, and SHAKE256 `J` via disjoint 2-bit domain prefixes), and a
deterministic coin-derivation function `deriveCoins`, and proves certified uniform strict-PPT
reductions from standard `CollisionResistant H` to:

1. **Ciphertext Second-Preimage Resistance (`WordKEM.C2PRI` and `WordKEM.C2PRIOracle`)**
   ([ConnollyBarnesGrubbs2026], Section 6.1.2): both for the standalone per-key-salted
   `mlkemSaltedWordKEM` (establishing the exact `WordKEM.C2PRI` and `WordKEM.C2PRIOracle`
   predicates of `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CCA2`) and for the shared-key
   `mlkemKeyedWordKEM` (`MLKEMKeyedC2PRI`), with exact zero-loss reductions and zero decryption-
   correctness assumption on `P` (accommodating ML-KEM's nonzero decryption-failure probability).
2. **Leaked-Key Ciphertext Binding (`LEAK-BIND-K-CT`)** ([ConnollyBarnesGrubbs2026], Section 6.1.4;
   Cremers–Dax–Medinger, CCS 2024): across both same-key and two-key ciphertext collisions
   (`MLKEMLeakBindClaim`), with an exact zero-loss collision reduction from `CollisionResistant H`.
3. **Leaked-Key Public-Key Binding (`LEAK-BIND-K-PK`)** ([ConnollyBarnesGrubbs2026], Section 6.1.4;
   Cremers–Dax–Medinger, CCS 2024): with an exact collision reduction plus the `(2 ^ n)⁻¹`
   collision probability of independent honest implicit-rejection seeds `z₀, z₁ ← {0,1}^n`. We
   also prove the shared-seed implicit-rejection collision lemma underlying the `MAL-BIND-K-PK`
   failure (`mlkemKeyedWordKEM_sharedSeed_reject_eq`): if two keys share the same rejection seed
   `z₀ = z₁`, any valid-length rejecting ciphertext produces the exact same `some (J(z₀, ct))`
   shared secret under both keys.

Every reduction (`mlkemSaltedC2PRIToCollisionFinder`, `mlkemKeyedC2PRIToCollisionFinder`,
`mlkemLeakBindKCTToCollisionFinder`, `mlkemLeakBindKPKToCollisionFinder`) carries a direct uniform
strict-PPT certificate proved via `realize_ppt`, and every newly defined game carries a checked
negative attack witness under a constant hash function.

## Model boundary

* `H`, `G`'s key output, and `J` are instantiated as domain-separated calls to a single keyed
  collision-resistant hash family `H : List Bool → List Bool → List Bool` with disjoint 2-bit
  prefixes (`mlkemTagH = [false, false]`, `mlkemTagG = [false, true]`,
  `mlkemTagJ = [true, false]`). In FIPS 202/203, `H = SHA3-256`, `G = SHA3-512`, and `J = SHAKE256`
  are distinguished by their `(suffix, rate)` pairs (`SHA3-256` and `SHA3-512` share suffix `01`
  with different rates/capacities, while `SHAKE256` uses suffix `1111`).
* `mlkemSaltedWordKEM` samples the hash key `hk ← {0,1}^n` inside `keyGen n` and stores it in `pk`
  and `dk`, giving a standalone `WordKEM` satisfying `WordKEM.C2PRI` and `WordKEM.C2PRIOracle` in
  the uniform PPT model; `mlkemKeyedWordKEM` fixes a public `hk` across all keys (required for
  two-key `LEAK-BIND-K-CT` and `LEAK-BIND-K-PK`), substituting an all-zero `n`-bit key in `encaps`
  and returning `none` in `decaps` when `hk.length ≠ n` so `WordKEM.WellFormed` holds uniformly
  for all `n`, while all keyed security games sample `hk ← {0,1}^n` of exact length `n`.
* Both constructions take the underlying PKE public-key bit-length schedule `pkLen : ℕ → ℕ`,
  enforce exact ciphertext length `ctSpace n ct := decide (ct.length = P.ctLen n)` and `n`-bit
  hash keys, and satisfy the full fixed-width `WordKEM.WellFormed` contract
  (`mlkemKeyedWordKEM_wellFormed`, `mlkemSaltedWordKEM_wellFormed`) whenever `P` is fixed-width
  (`keys.1.length = pkLen n`, `(P.encDet n pk m r).length = P.ctLen n`) and `H` is length-
  preserving (`(H k x).length = k.length`, matching `HashFamily.length_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemTagH`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemTagG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemTagJ`: disjoint 2-bit domain tags for
  `H`, `G`, and `J`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMWordDecapsKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMSaltedPK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMSaltedDK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemWordHashInput`: word-level
  `MLKEMTransform` decapsulation keys and hash-input extractor.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemKeyedWordKEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemSaltedWordKEM`: shared-key and
  salted word-level `MLKEMTransform` `WordKEM` constructions.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMKeyedC2PRIChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemKeyedC2PRIGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMKeyedC2PRI`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemSaltedC2PRIToCollisionFinder`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemKeyedC2PRIToCollisionFinder`:
  word-level `C2PRI` games and explicit collision-finder reductions.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMLeakBindChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMLeakBindClaim`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isMLKEMLeakBindKCTWin`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isMLKEMLeakBindKPKWin`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemLeakBindKCTGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemLeakBindKPKGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMLeakBindKCT`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMLeakBindKPK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemLeakBindKCTToCollisionFinder`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemLeakBindKPKToCollisionFinder`:
  `LEAK-BIND-K-CT` and `LEAK-BIND-K-PK` games and explicit collision-finder reductions.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemKeyedWordKEM_wellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemSaltedWordKEM_wellFormed`: fixed-width
  `WordKEM.WellFormed` certificates for fixed-width PKEs and length-preserving hashes.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemSaltedWordKEM_efficient`: uniform
  strict-PPT efficiency of `mlkemSaltedWordKEM`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isPPT_mlkemSaltedC2PRIToCollisionFinder`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.succProbability_c2priGame_mlkemSalted_le`,
  `mlkemSaltedWordKEM_c2pri_of_collisionResistant`,
  `mlkemSaltedWordKEM_c2priOracle_of_collisionResistant`: certified `WordKEM.C2PRI` and
  `WordKEM.C2PRIOracle` reductions for `mlkemSaltedWordKEM`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isPPT_mlkemKeyedC2PRIToCollisionFinder`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.succProbability_mlkemKeyedC2PRIGame_le`,
  `mlkemKeyedWordKEM_c2pri_of_collisionResistant`: certified shared-key `C2PRI` reduction for
  `mlkemKeyedWordKEM`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isPPT_mlkemLeakBindKCTToCollisionFinder`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.succProbability_mlkemLeakBindKCTGame_le`,
  `mlkemKeyedWordKEM_leakBindKCT_of_collisionResistant`: certified zero-loss `LEAK-BIND-K-CT`
  reduction from `CollisionResistant H`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isPPT_mlkemLeakBindKPKToCollisionFinder`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.succProbability_mlkemLeakBindKPKGame_le`,
  `mlkemKeyedWordKEM_leakBindKPK_of_collisionResistant`: certified `LEAK-BIND-K-PK` reduction from
  `CollisionResistant H` with `(2 ^ n)⁻¹` seed-collision term.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkemKeyedWordKEM_sharedSeed_reject_eq`:
  shared-seed implicit-rejection collision lemma underlying the `MAL-BIND-K-PK` failure (two keys
  sharing `z₀ = z₁` decapsulate any valid-length rejecting ciphertext to `some (J(z₀, ct))`).

## Negative witnesses

* `succProbability_c2priGame_mlkemSalted_constHash_eq_one`,
  `not_mlkemSaltedWordKEM_c2pri_constHash`,
  `succProbability_mlkemKeyedC2PRIGame_constHash_eq_one`, `not_mlkemKeyedC2PRI_constHash`,
  `succProbability_mlkemLeakBindKCTGame_constHash_eq_one`, `not_mlkemLeakBindKCT_constHash`,
  `succProbability_mlkemLeakBindKPKGame_constHash_eq_half`, `not_mlkemLeakBindKPK_constHash`:
  checked constant-hash refutations on a `WordKEM.WellFormed` fixed-width `oneBitPKWordPKE` witness.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], Section 6
  (Algorithms 16–18).
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 6.1.2
  (`#ciphertext-second-preimage-resistance-c2pri`) and 6.1.4 (`#security-notions`).
* C. Cremers, A. Dax, N. Medinger, *Keeping Up with the KEMs: Stronger Security Notions for KEMs
  and Automated Analysis of KEM-based Protocols* (ACM CCS 2024).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.KEM.HybridCombiner Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Domain-Separated Word-Level `MLKEMTransform` -/

/-- Domain-separation tag for public-key hashing `H(pk)`. -/
def mlkemTagH : List Bool := [false, false]

/-- Domain-separation tag for FO key derivation `G_K(m, H(pk))`. -/
def mlkemTagG : List Bool := [false, true]

/-- Domain-separation tag for implicit rejection `J(z, ct)`. -/
def mlkemTagJ : List Bool := [true, false]

/-- Word-level `MLKEMTransform` decapsulation key `(sk, pk, H(pk), z)`. -/
abbrev MLKEMWordDecapsKey : Type :=
  MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool)

/-- Framed encoding and total polynomial-time decoder for word-level `MLKEMTransform.DecapsKey`. -/
dec_structure encMLKEMWordDecapsKey decMLKEMWordDecapsKey :
    MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool) where
  sk : Decoder.bits, pk : Decoder.bits, pkHash : Decoder.bits, seed : Decoder.bits

/-- Salted word-level `MLKEMTransform` public key pairing per-key hash key `hk` with `pk`. -/
@[ext] structure MLKEMSaltedPK where
  /-- Per-key public hash key `hk`. -/
  hashKey : List Bool
  /-- Underlying PKE public key `pk`. -/
  pk : List Bool
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `MLKEMSaltedPK`. -/
dec_structure encMLKEMSaltedPK decMLKEMSaltedPK : MLKEMSaltedPK where
  hashKey : Decoder.bits, pk : Decoder.bits

/-- Salted word-level `MLKEMTransform` decapsulation key pairing `hk` with `MLKEMWordDecapsKey`. -/
@[ext] structure MLKEMSaltedDK where
  /-- Per-key public hash key `hk`. -/
  hashKey : List Bool
  /-- Underlying `MLKEMTransform` decapsulation key. -/
  dk : MLKEMWordDecapsKey
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `MLKEMSaltedDK`. -/
dec_structure encMLKEMSaltedDK decMLKEMSaltedDK : MLKEMSaltedDK where
  hashKey : Decoder.bits, dk : decMLKEMWordDecapsKey

/-- Exact domain-separated `H`-input computed by `MLKEMTransform` decapsulation on `(dk, ct)`:
returns `mlkemTagG ++ encProd (m, dk.pkHash)` when `P.dec` yields a valid `P.msgLen n`-bit message
whose re-encryption matches `ct`, and `mlkemTagJ ++ encProd (dk.seed, ct)` on implicit rejection.
-/
def mlkemWordHashInput (P : WordPKE)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (n : ℕ) (hk : List Bool) (dk : MLKEMWordDecapsKey) (ct : List Bool) : List Bool :=
  let rejectInput := mlkemTagJ ++ encProd encBits encBits (dk.seed, ct)
  (P.dec n dk.sk ct).elim rejectInput fun m =>
    if m.length == P.msgLen n && P.encDet n dk.pk m (deriveCoins n hk m dk.pkHash) == ct then
      mlkemTagG ++ encProd encBits encBits (m, dk.pkHash)
    else rejectInput

private theorem mlkemWordHashInput_cases (P : WordPKE)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (n : ℕ) (hk : List Bool) (dk : MLKEMWordDecapsKey) (ct : List Bool) :
    (∃ m, P.dec n dk.sk ct = some m ∧ m.length = P.msgLen n ∧
        P.encDet n dk.pk m (deriveCoins n hk m dk.pkHash) = ct ∧
        mlkemWordHashInput P deriveCoins n hk dk ct =
          mlkemTagG ++ encProd encBits encBits (m, dk.pkHash)) ∨
      mlkemWordHashInput P deriveCoins n hk dk ct =
        mlkemTagJ ++ encProd encBits encBits (dk.seed, ct) := by
  unfold mlkemWordHashInput
  cases hdec : P.dec n dk.sk ct with
  | none => exact Or.inr rfl
  | some m =>
    dsimp only [Option.elim_some]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact Or.inl ⟨m, rfl, hcond.1, hcond.2, rfl⟩
    · exact Or.inr rfl

private theorem mlkemTagG_append_ne_mlkemTagJ_append (a b : List Bool) :
    mlkemTagG ++ a ≠ mlkemTagJ ++ b := by
  intro h
  have h0 := congrArg (List.headD · false) h
  simp only [mlkemTagG, mlkemTagJ, List.cons_append, List.headD_cons, Bool.false_eq_true] at h0

private theorem mlkemWordHashInput_ne_of_enc_ne (P : WordPKE)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    {n : ℕ} {hk : List Bool} {dk : MLKEMWordDecapsKey} {m ct' : List Bool}
    (hne : ct' ≠ P.encDet n dk.pk m (deriveCoins n hk m dk.pkHash)) :
    mlkemTagG ++ encProd encBits encBits (m, dk.pkHash) ≠
      mlkemWordHashInput P deriveCoins n hk dk ct' := by
  rcases mlkemWordHashInput_cases P deriveCoins n hk dk ct' with
    ⟨m', -, -, henc', hEq⟩ | hEq
  · rw [hEq]
    intro htag
    have hpair := (encProd encBits encBits).injective (List.append_cancel_left htag)
    obtain ⟨rfl, _⟩ := Prod.mk.inj hpair
    exact hne henc'.symm
  · rw [hEq]
    exact mlkemTagG_append_ne_mlkemTagJ_append _ _

private theorem mlkemWordHashInput_eq_imp_same_ct_or_pkHash_eq (P : WordPKE)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    {n : ℕ} {hk : List Bool} {dk₀ dk₁ : MLKEMWordDecapsKey} {ct₀ ct₁ : List Bool}
    (hEq : mlkemWordHashInput P deriveCoins n hk dk₀ ct₀ =
      mlkemWordHashInput P deriveCoins n hk dk₁ ct₁) :
    (dk₀.pkHash = dk₁.pkHash ∧ (dk₀.pk = dk₁.pk → ct₀ = ct₁)) ∨
      (dk₀.seed = dk₁.seed ∧ ct₀ = ct₁) := by
  rcases mlkemWordHashInput_cases P deriveCoins n hk dk₀ ct₀ with
    ⟨m₀, -, -, henc₀, h0⟩ | h0 <;>
  rcases mlkemWordHashInput_cases P deriveCoins n hk dk₁ ct₁ with
    ⟨m₁, -, -, henc₁, h1⟩ | h1
  · rw [h0, h1] at hEq
    obtain ⟨rfl, hpkH⟩ := Prod.mk.inj ((encProd encBits encBits).injective
      (List.append_cancel_left hEq))
    exact Or.inl ⟨hpkH, fun hpk => by rw [← henc₀, ← henc₁, hpk, hpkH]⟩
  · rw [h0, h1] at hEq
    exact absurd hEq (mlkemTagG_append_ne_mlkemTagJ_append _ _)
  · rw [h0, h1] at hEq
    exact absurd hEq.symm (mlkemTagG_append_ne_mlkemTagJ_append _ _)
  · rw [h0, h1] at hEq
    exact Or.inr (Prod.mk.inj ((encProd encBits encBits).injective (List.append_cancel_left hEq)))

private theorem length_of_mem_support_sampleList {n : ℕ} {w : List Bool}
    (hw : w ∈ (ProbComp.eval (BitString.sampleList n)).support) : w.length = n := by
  rw [BitString.eval_sampleList] at hw
  exact BitString.length_of_mem_support_uniformList hw

private theorem length_encMLKEMSaltedPK (s : MLKEMSaltedPK) :
    (encMLKEMSaltedPK s).length = 2 * s.hashKey.length + 1 + s.pk.length := by
  simp only [encMLKEMSaltedPK_apply, encMLKEMSaltedPKFields, length_encProd, encBits_apply]

/-- Shared-key word-level `MLKEMTransform` `WordKEM` parameterized by a public hash key `hk`,
explicit-coin `WordPKE` `P`, public-key bit-length schedule `pkLen`, collision-resistant hash `H`,
and coin derivation `deriveCoins`. Enforces exact ciphertext bit-length `P.ctLen n` and `n`-bit
hash keys so fixed-width instantiations satisfy `WordKEM.WellFormed`. -/
noncomputable def mlkemKeyedWordKEM (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (hk : List Bool) : WordKEM where
  pkLen n := pkLen n
  ctLen n := P.ctLen n
  ctSpace n ct := decide (ct.length = P.ctLen n)
  keyGen n := do
    let keys ← P.keyGen n
    let z ← BitString.sampleList n
    return (keys.1, encMLKEMWordDecapsKey ⟨keys.2, keys.1, H hk (mlkemTagH ++ keys.1), z⟩)
  encaps n pk := do
    let m ← BitString.sampleList (P.msgLen n)
    let hk' := if hk.length = n then hk else List.replicate n false
    let hPk := H hk' (mlkemTagH ++ pk)
    let ss := H hk' (mlkemTagG ++ encProd encBits encBits (m, hPk))
    let ct := P.encDet n pk m (deriveCoins n hk' m hPk)
    return (ss, ct)
  decaps n dkWord ct :=
    if ct.length = P.ctLen n ∧ hk.length = n then
      some (H hk (mlkemWordHashInput P deriveCoins n hk (decMLKEMWordDecapsKey.decode dkWord) ct))
    else none

/-- Standalone per-key-salted word-level `MLKEMTransform` `WordKEM`: samples a fresh `n`-bit hash
key `hk` during `keyGen n` and stores it alongside `pk` and `dk`, matching the unparameterized
`WordKEM.C2PRI`, `WordKEM.C2PRIOracle`, and `WordKEM.WellFormed` interfaces. -/
noncomputable def mlkemSaltedWordKEM (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool) : WordKEM where
  pkLen n := (encMLKEMSaltedPK ⟨List.replicate n false, List.replicate (pkLen n) false⟩).length
  ctLen n := P.ctLen n
  ctSpace n ct := decide (ct.length = P.ctLen n)
  keyGen n := do
    let hk ← BitString.sampleList n
    let keys ← P.keyGen n
    let z ← BitString.sampleList n
    return (encMLKEMSaltedPK ⟨hk, keys.1⟩,
      encMLKEMSaltedDK ⟨hk, ⟨keys.2, keys.1, H hk (mlkemTagH ++ keys.1), z⟩⟩)
  encaps n pkWord := do
    let spk := decMLKEMSaltedPK.decode pkWord
    let m ← BitString.sampleList (P.msgLen n)
    let hk := if spk.hashKey.length = n then spk.hashKey else List.replicate n false
    let hPk := H hk (mlkemTagH ++ spk.pk)
    let ss := H hk (mlkemTagG ++ encProd encBits encBits (m, hPk))
    let ct := P.encDet n spk.pk m (deriveCoins n hk m hPk)
    return (ss, ct)
  decaps n dkWord ct :=
    let sdk := decMLKEMSaltedDK.decode dkWord
    if ct.length = P.ctLen n ∧ sdk.hashKey.length = n then
      some (H sdk.hashKey (mlkemWordHashInput P deriveCoins n sdk.hashKey sdk.dk ct))
    else none

private theorem mlkemEncaps_length_aux {P : WordPKE} {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool} {n : ℕ}
    {rawHK pk : List Bool} {kc : List Bool × List Bool}
    (hCTLen : ∀ m r, m.length = P.msgLen n → (P.encDet n pk m r).length = P.ctLen n)
    (hHLen : ∀ k x, (H k x).length = k.length)
    (hkc : kc ∈ (ProbComp.eval (do
      let m ← BitString.sampleList (P.msgLen n)
      let hk := if rawHK.length = n then rawHK else List.replicate n false
      let hPk := H hk (mlkemTagH ++ pk)
      let ss := H hk (mlkemTagG ++ encProd encBits encBits (m, hPk))
      let ct := P.encDet n pk m (deriveCoins n hk m hPk)
      return (ss, ct))).support) :
    kc.1.length = n ∧ kc.2.length = P.ctLen n := by
  supp_cases hkc with ⟨m, hm, rfl⟩
  refine ⟨?_, hCTLen m _ (length_of_mem_support_sampleList hm)⟩
  rw [hHLen]
  split_ifs with hlen
  · exact hlen
  · exact List.length_replicate

private theorem mlkemDecaps_length_aux {P : WordPKE} {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool} {n : ℕ}
    {hk ct k : List Bool} {dk : MLKEMWordDecapsKey}
    (hHLen : ∀ k x, (H k x).length = k.length)
    (hdec : (if ct.length = P.ctLen n ∧ hk.length = n then
      some (H hk (mlkemWordHashInput P deriveCoins n hk dk ct)) else none) = some k) :
    k.length = n := by
  split_ifs at hdec with hcond
  cases hdec
  rw [hHLen, hcond.2]

/-- **Fixed-width `WordKEM.WellFormed` certificate** for `mlkemKeyedWordKEM`: holds whenever
`P.keyGen n` produces `pkLen n`-bit public keys, `P.encDet n` produces `P.ctLen n`-bit ciphertexts
on `P.msgLen n`-bit messages, and `H` is length-preserving (`(H k x).length = k.length`). -/
theorem mlkemKeyedWordKEM_wellFormed {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool} {hk : List Bool}
    (hPKLen : ∀ n keys, keys ∈ (ProbComp.eval (P.keyGen n)).support → keys.1.length = pkLen n)
    (hCTLen : ∀ n pk m r, m.length = P.msgLen n → (P.encDet n pk m r).length = P.ctLen n)
    (hHLen : ∀ k x, (H k x).length = k.length) :
    (mlkemKeyedWordKEM P pkLen H deriveCoins hk).WellFormed where
  pk_length n keys hkeys := by
    supp_cases hkeys [mlkemKeyedWordKEM] with ⟨kp, hkp, z, -, rfl⟩
    exact hPKLen n kp hkp
  encaps_length n pk _ _ hkc := mlkemEncaps_length_aux (hCTLen n pk) hHLen hkc
  ctSpace_length _ _ hct := decide_eq_true_eq.mp hct
  decaps_length _ _ _ _ hkDec := mlkemDecaps_length_aux hHLen hkDec

/-- **Fixed-width `WordKEM.WellFormed` certificate** for `mlkemSaltedWordKEM`: holds whenever
`P.keyGen n` produces `pkLen n`-bit public keys, `P.encDet n` produces `P.ctLen n`-bit ciphertexts
on `P.msgLen n`-bit messages, and `H` is length-preserving (`(H k x).length = k.length`). -/
theorem mlkemSaltedWordKEM_wellFormed {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hPKLen : ∀ n keys, keys ∈ (ProbComp.eval (P.keyGen n)).support → keys.1.length = pkLen n)
    (hCTLen : ∀ n pk m r, m.length = P.msgLen n → (P.encDet n pk m r).length = P.ctLen n)
    (hHLen : ∀ k x, (H k x).length = k.length) :
    (mlkemSaltedWordKEM P pkLen H deriveCoins).WellFormed where
  pk_length n keys hkeys := by
    supp_cases hkeys [mlkemSaltedWordKEM] with ⟨hk, hhk, kp, hkp, z, -, rfl⟩
    simp only [mlkemSaltedWordKEM, length_encMLKEMSaltedPK, List.length_replicate,
      length_of_mem_support_sampleList hhk, hPKLen n kp hkp]
  encaps_length n _ _ _ hkc := mlkemEncaps_length_aux (hCTLen n _) hHLen hkc
  ctSpace_length _ _ hct := decide_eq_true_eq.mp hct
  decaps_length _ _ _ _ hkDec := mlkemDecaps_length_aux hHLen hkDec

private abbrev encWordHashInputCall :
    ℕ × List Bool × MLKEMWordDecapsKey × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encMLKEMWordDecapsKey encBits))

@[local fun_prop]
private theorem computableInPolyTime_mlkemWordHashInput {P : WordPKE}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hP : P.IsEfficient)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    ComputableInPolyTime
      (fun (n, hk, dk, ct) => mlkemWordHashInput P deriveCoins n hk dk ct)
      encWordHashInputCall encBits := by
  have ⟨_, _, _, _, _, _⟩ := hP
  realize_ppt [mlkemWordHashInput, mlkemTagG, mlkemTagJ]

/-- **Uniform strict-PPT efficiency certificate** for `mlkemSaltedWordKEM`. -/
theorem mlkemSaltedWordKEM_efficient {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hP : P.IsEfficient)
    (hPKLen : ComputableInPolyTime pkLen encUnary encUnary)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    (mlkemSaltedWordKEM P pkLen H deriveCoins).Efficient := by
  have ⟨_, _, _, _, _, _⟩ := hP
  have _ := computableInPolyTime_mlkemWordHashInput hP hCoins
  have hPKPoly : ComputableInPolyTime (mlkemSaltedWordKEM P pkLen H deriveCoins).pkLen
      encUnary encUnary := by
    have hEq : (mlkemSaltedWordKEM P pkLen H deriveCoins).pkLen = fun n => 2 * n + 1 + pkLen n := by
      funext n
      simp only [mlkemSaltedWordKEM, length_encMLKEMSaltedPK, List.length_replicate]
    rw [hEq]
    realize_ppt
  exact ⟨hPKPoly,
    by realize_ppt [mlkemSaltedWordKEM],
    by realize_ppt [mlkemSaltedWordKEM],
    by realize_ppt [mlkemSaltedWordKEM, mlkemTagH],
    by realize_ppt [mlkemSaltedWordKEM, mlkemTagH, mlkemTagG],
    by realize_ppt [mlkemSaltedWordKEM]⟩

/-! ### Section 2: Certified Computational `C2PRI` Reductions for `MLKEMTransform` -/

/-- Explicit collision-finder reduction turning any `C2PRI` adversary `A` against
`mlkemSaltedWordKEM` into a collision finder for `H`. -/
noncomputable def mlkemSaltedC2PRIToCollisionFinder (P : WordPKE)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : C2PRIChallenge → ProbComp (List Bool)) : CollisionFinder :=
  fun n hk => do
    let keys ← P.keyGen n
    let z ← BitString.sampleList n
    let hPk := H hk (mlkemTagH ++ keys.1)
    let dk : MLKEMWordDecapsKey := ⟨keys.2, keys.1, hPk, z⟩
    let pkWord := encMLKEMSaltedPK ⟨hk, keys.1⟩
    let dkWord := encMLKEMSaltedDK ⟨hk, dk⟩
    let m ← BitString.sampleList (P.msgLen n)
    let xStar := mlkemTagG ++ encProd encBits encBits (m, hPk)
    let ssStar := H hk xStar
    let ctStar := P.encDet n keys.1 m (deriveCoins n hk m hPk)
    let ct' ← A ⟨n, pkWord, dkWord, ctStar, ssStar⟩
    return (xStar, mlkemWordHashInput P deriveCoins n hk dk ct')

/-- **Uniform strict-PPT certificate** for `mlkemSaltedC2PRIToCollisionFinder`. -/
theorem isPPT_mlkemSaltedC2PRIToCollisionFinder {P : WordPKE}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits)
    {A : C2PRIChallenge → ProbComp (List Bool)}
    (hA : IsPPTOn encC2PRIChallenge encBits A) :
    IsPPT (encProd encBits encBits) (mlkemSaltedC2PRIToCollisionFinder P H deriveCoins A) := by
  have ⟨_, _, _, _, _, _⟩ := hP
  have _ := computableInPolyTime_mlkemWordHashInput hP hCoins
  realize_ppt [mlkemSaltedC2PRIToCollisionFinder, mlkemTagH, mlkemTagG]

private theorem mlkemC2PRI_bind_le (P : WordPKE) (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool) (n : ℕ)
    (Q₁ Q₂ : List Bool → (List Bool × List Bool) → List Bool → List Bool → PMF (List Bool))
    (W : List Bool → (List Bool × List Bool) → List Bool → List Bool → List Bool → Bool)
    (hQ : ∀ hk keys z m, hk.length = n → Q₁ hk keys z m = Q₂ hk keys z m)
    (hW : ∀ hk keys z m ct', hk.length = n →
      let hPk := H hk (mlkemTagH ++ keys.1)
      let dk : MLKEMWordDecapsKey := ⟨keys.2, keys.1, hPk, z⟩
      W hk keys z m ct' = true →
        ct' ≠ P.encDet n keys.1 m (deriveCoins n hk m hPk) ∧
        H hk (mlkemWordHashInput P deriveCoins n hk dk ct') =
          H hk (mlkemTagG ++ encProd encBits encBits (m, hPk))) :
    ((BitString.sampleList n).eval.bind fun hk =>
      (P.keyGen n).eval.bind fun keys =>
      (BitString.sampleList n).eval.bind fun z =>
      (BitString.sampleList (P.msgLen n)).eval.bind fun m =>
      (Q₁ hk keys z m).bind fun ct' => PMF.pure (W hk keys z m ct')) true ≤
    ((BitString.sampleList n).eval.bind fun hk =>
      (P.keyGen n).eval.bind fun keys =>
      (BitString.sampleList n).eval.bind fun z =>
      (BitString.sampleList (P.msgLen n)).eval.bind fun m =>
      (Q₂ hk keys z m).bind fun ct' =>
        let hPk := H hk (mlkemTagH ++ keys.1)
        let dk : MLKEMWordDecapsKey := ⟨keys.2, keys.1, hPk, z⟩
        PMF.pure (isCollision H (fun _ _ => true) n hk
          (mlkemTagG ++ encProd encBits encBits (m, hPk))
          (mlkemWordHashInput P deriveCoins n hk dk ct'))) true := by
  refine Probability.PMF.bind_apply_mono_on_support _ true fun hk hhk =>
    Probability.PMF.bind_apply_mono_on_support _ true fun keys _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun z _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun m _ => ?_
  have hlenHK : hk.length = n := length_of_mem_support_sampleList hhk
  rw [hQ hk keys z m hlenHK]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ct' _ => ?_
  cases hval : W hk keys z m ct' with
  | false => simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | true =>
    obtain ⟨hne, hEq⟩ := hW hk keys z m ct' hlenHK hval
    have hcol : isCollision H (fun _ _ => true) n hk
        (mlkemTagG ++ encProd encBits encBits (m, H hk (mlkemTagH ++ keys.1)))
        (mlkemWordHashInput P deriveCoins n hk
          ⟨keys.2, keys.1, H hk (mlkemTagH ++ keys.1), z⟩ ct') = true :=
      isCollision_eq_true_iff.mpr
        ⟨rfl, rfl, mlkemWordHashInput_ne_of_enc_ne P deriveCoins
          (dk := ⟨keys.2, keys.1, H hk (mlkemTagH ++ keys.1), z⟩) hne, hEq.symm⟩
    dsimp only
    rw [hcol]

/-- **Exact zero-loss concrete `C2PRI` bound** for `mlkemSaltedWordKEM`: every `C2PRI` win
directly yields a collision in `H`, with zero decryption-correctness assumption on `P`. -/
theorem succProbability_c2priGame_mlkemSalted_le (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : C2PRIChallenge → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (c2priGame (mlkemSaltedWordKEM P pkLen H deriveCoins) A n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (mlkemSaltedC2PRIToCollisionFinder P H deriveCoins A) n)) := by
  apply Game.succProbability_mono
  simp only [c2priGame, collisionGame, mlkemSaltedWordKEM, mlkemSaltedC2PRIToCollisionFinder,
    Decoder.decode_enc, pmf_norm]
  refine mlkemC2PRI_bind_le P H deriveCoins n _ _ _
    (fun hk _ _ _ hlen => by simp only [hlen, ↓reduceIte])
    fun hk keys z m ct' hlenHK hwin => ?_
  simp only [hlenHK, ↓reduceIte] at hwin
  obtain ⟨hne, hdec⟩ := isC2PRIWin_eq_true_iff.mp hwin
  simp only [WordKEM.toKEM, Decoder.decode_enc, decide_eq_true_eq] at hdec
  split_ifs at hdec with hlen
  exact ⟨hne, Option.some.inj hdec⟩

/-- **Asymptotic `WordKEM.C2PRI` security of `MLKEMTransform`** ([ConnollyBarnesGrubbs2026],
Section 6.1.2): under `CollisionResistant H`, `mlkemSaltedWordKEM` satisfies `WordKEM.C2PRI`. -/
theorem mlkemSaltedWordKEM_c2pri_of_collisionResistant {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    (mlkemSaltedWordKEM P pkLen H deriveCoins).C2PRI := fun A hA =>
  negligible_of_le
    (hCR.negligible _ (isPPT_mlkemSaltedC2PRIToCollisionFinder hP hH hCoins hA))
    (succProbability_c2priGame_mlkemSalted_le P pkLen H deriveCoins A)

/-- **Asymptotic `WordKEM.C2PRIOracle` security of `MLKEMTransform`**: follows immediately from
`mlkemSaltedWordKEM_c2pri_of_collisionResistant` and `WordKEM.C2PRI.toOracle`. -/
theorem mlkemSaltedWordKEM_c2priOracle_of_collisionResistant {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    (mlkemSaltedWordKEM P pkLen H deriveCoins).C2PRIOracle := by
  have h0 : (mlkemSaltedWordKEM P (fun _ => 0) H deriveCoins).C2PRIOracle :=
    (mlkemSaltedWordKEM_c2pri_of_collisionResistant (pkLen := fun _ => 0) hCR hP hH hCoins).toOracle
      (mlkemSaltedWordKEM_efficient (pkLen := fun _ => 0) hP (by realize_ppt) hH hCoins)
  exact h0

/-- Input challenge `(1^n, hk, pk, dk, ct*, ss*)` to a shared-key `C2PRI` adversary against
`mlkemKeyedWordKEM`. -/
structure MLKEMKeyedC2PRIChallenge where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Shared public hash key `hk`. -/
  hashKey : List Bool
  /-- Honestly generated encapsulation key `pk`. -/
  pk : List Bool
  /-- Matching decapsulation key `dk`. -/
  dk : List Bool
  /-- Honestly generated challenge ciphertext `ct*`. -/
  ct : List Bool
  /-- Honestly generated challenge shared secret `ss*`. -/
  ss : List Bool
  deriving DecidableEq

/-- Framed encoding of `MLKEMKeyedC2PRIChallenge`. -/
enc_structure encMLKEMKeyedC2PRIChallenge : MLKEMKeyedC2PRIChallenge where
  secParam : encUnary, hashKey : encBits, pk : encBits, dk : encBits, ct : encBits, ss : encBits

/-- Shared-key `C2PRI` game for `mlkemKeyedWordKEM`: sample `hk ← {0,1}^n` and run `c2priGame`
under `mlkemKeyedWordKEM P pkLen H deriveCoins hk`. -/
noncomputable def mlkemKeyedC2PRIGame (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMKeyedC2PRIChallenge → ProbComp (List Bool)) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  c2priGame (mlkemKeyedWordKEM P pkLen H deriveCoins hk)
    (fun chal => A ⟨chal.secParam, hk, chal.pk, chal.sk, chal.ct, chal.ss⟩) n

/-- Shared-key computational `C2PRI` security predicate for `mlkemKeyedWordKEM`. -/
def MLKEMKeyedC2PRI (P : WordPKE) (pkLen : ℕ → ℕ) (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool) : Prop :=
  ∀ A : MLKEMKeyedC2PRIChallenge → ProbComp (List Bool),
    IsPPTOn encMLKEMKeyedC2PRIChallenge encBits A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (mlkemKeyedC2PRIGame P pkLen H deriveCoins A n))

/-- Explicit collision-finder reduction from `mlkemKeyedC2PRIGame` to `CollisionResistant H`. -/
noncomputable def mlkemKeyedC2PRIToCollisionFinder (P : WordPKE)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMKeyedC2PRIChallenge → ProbComp (List Bool)) : CollisionFinder :=
  fun n hk => do
    let keys ← P.keyGen n
    let z ← BitString.sampleList n
    let hPk := H hk (mlkemTagH ++ keys.1)
    let dk : MLKEMWordDecapsKey := ⟨keys.2, keys.1, hPk, z⟩
    let dkWord := encMLKEMWordDecapsKey dk
    let m ← BitString.sampleList (P.msgLen n)
    let xStar := mlkemTagG ++ encProd encBits encBits (m, hPk)
    let ssStar := H hk xStar
    let ctStar := P.encDet n keys.1 m (deriveCoins n hk m hPk)
    let ct' ← A ⟨n, hk, keys.1, dkWord, ctStar, ssStar⟩
    return (xStar, mlkemWordHashInput P deriveCoins n hk dk ct')

/-- **Uniform strict-PPT certificate** for `mlkemKeyedC2PRIToCollisionFinder`. -/
theorem isPPT_mlkemKeyedC2PRIToCollisionFinder {P : WordPKE}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits)
    {A : MLKEMKeyedC2PRIChallenge → ProbComp (List Bool)}
    (hA : IsPPTOn encMLKEMKeyedC2PRIChallenge encBits A) :
    IsPPT (encProd encBits encBits) (mlkemKeyedC2PRIToCollisionFinder P H deriveCoins A) := by
  have ⟨_, _, _, _, _, _⟩ := hP
  have _ := computableInPolyTime_mlkemWordHashInput hP hCoins
  realize_ppt [mlkemKeyedC2PRIToCollisionFinder, mlkemTagH, mlkemTagG]

/-- **Exact zero-loss concrete shared-key `C2PRI` bound** for `mlkemKeyedWordKEM`. -/
theorem succProbability_mlkemKeyedC2PRIGame_le (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMKeyedC2PRIChallenge → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (ProbComp.eval (mlkemKeyedC2PRIGame P pkLen H deriveCoins A n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (mlkemKeyedC2PRIToCollisionFinder P H deriveCoins A) n)) := by
  apply Game.succProbability_mono
  simp only [mlkemKeyedC2PRIGame, c2priGame, collisionGame, mlkemKeyedWordKEM,
    mlkemKeyedC2PRIToCollisionFinder, pmf_norm]
  refine mlkemC2PRI_bind_le P H deriveCoins n _ _ _
    (fun hk _ _ _ hlen => by simp only [hlen, ↓reduceIte])
    fun hk keys z m ct' hlenHK hwin => ?_
  simp only [hlenHK, ↓reduceIte] at hwin
  obtain ⟨hne, hdec⟩ := isC2PRIWin_eq_true_iff.mp hwin
  simp only [WordKEM.toKEM, Decoder.decode_enc, decide_eq_true_eq] at hdec
  split_ifs at hdec with hlen
  exact ⟨hne, Option.some.inj hdec⟩

/-- **Asymptotic shared-key `C2PRI` security** for `mlkemKeyedWordKEM` from `CollisionResistant H`.
-/
theorem mlkemKeyedWordKEM_c2pri_of_collisionResistant {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    MLKEMKeyedC2PRI P pkLen H deriveCoins := fun A hA =>
  negligible_of_le
    (hCR.negligible _ (isPPT_mlkemKeyedC2PRIToCollisionFinder hP hH hCoins hA))
    (succProbability_mlkemKeyedC2PRIGame_le P pkLen H deriveCoins A)

/-! ### Section 3: Certified `LEAK-BIND-K-CT` and `LEAK-BIND-K-PK` Reductions -/

/-- Two-key leaked-key binding challenge `(1^n, hk, pk₀, dk₀, pk₁, dk₁)`
([ConnollyBarnesGrubbs2026], Section 6.1.4; Cremers–Dax–Medinger, CCS 2024). -/
structure MLKEMLeakBindChallenge where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Shared public hash key `hk`. -/
  hashKey : List Bool
  /-- First honest public key `pk₀`. -/
  pk₀ : List Bool
  /-- First honest decapsulation key `dk₀`. -/
  dk₀ : List Bool
  /-- Second honest public key `pk₁`. -/
  pk₁ : List Bool
  /-- Second honest decapsulation key `dk₁`. -/
  dk₁ : List Bool
  deriving DecidableEq

/-- Framed encoding of `MLKEMLeakBindChallenge`. -/
enc_structure encMLKEMLeakBindChallenge : MLKEMLeakBindChallenge where
  secParam : encUnary, hashKey : encBits, pk₀ : encBits, dk₀ : encBits, pk₁ : encBits,
  dk₁ : encBits

/-- Candidate claim for `LEAK-BIND-K-CT`: selects which leaked decapsulation key (`false` for
`dk₀`, `true` for `dk₁`) pairs with each candidate ciphertext `ct₀, ct₁`, covering both same-key
and two-key ciphertext collisions in one experiment. -/
structure MLKEMLeakBindClaim where
  /-- Select `dk₀` (`false`) or `dk₁` (`true`) for `ct₀`. -/
  useSecond₀ : Bool
  /-- First ciphertext candidate `ct₀`. -/
  ct₀ : List Bool
  /-- Select `dk₀` (`false`) or `dk₁` (`true`) for `ct₁`. -/
  useSecond₁ : Bool
  /-- Second ciphertext candidate `ct₁`. -/
  ct₁ : List Bool
  deriving DecidableEq

/-- Framed encoding and total polynomial-time decoder for `MLKEMLeakBindClaim`. -/
dec_structure encMLKEMLeakBindClaim decMLKEMLeakBindClaim : MLKEMLeakBindClaim where
  useSecond₀ : Decoder.bool, ct₀ : Decoder.bits, useSecond₁ : Decoder.bool, ct₁ : Decoder.bits

/-- Winning predicate for `LEAK-BIND-K-CT`: `ct₀ ≠ ct₁` and both decapsulate under their chosen
honest keys to the same shared secret `some ss` (delegating to `isMalBindKCollision`). -/
def isMLKEMLeakBindKCTWin (E : WordKEM) (n : ℕ) (dk₀ dk₁ : List Bool)
    (claim : MLKEMLeakBindClaim) : Bool :=
  isMalBindKCollision (E.toKEM n)
    ⟨if claim.useSecond₀ then dk₁ else dk₀, claim.ct₀,
     if claim.useSecond₁ then dk₁ else dk₀, claim.ct₁⟩

/-- Characterization of `isMLKEMLeakBindKCTWin = true`. -/
@[simp, scoped grind =] theorem isMLKEMLeakBindKCTWin_eq_true_iff {E : WordKEM} {n : ℕ}
    {dk₀ dk₁ : List Bool} {claim : MLKEMLeakBindClaim} :
    isMLKEMLeakBindKCTWin E n dk₀ dk₁ claim = true ↔
      claim.ct₀ ≠ claim.ct₁ ∧
        ∃ ss,
          (E.toKEM n).decaps (if claim.useSecond₀ then dk₁ else dk₀) claim.ct₀ = some ss ∧
          (E.toKEM n).decaps (if claim.useSecond₁ then dk₁ else dk₀) claim.ct₁ = some ss :=
  isMalBindKCollision_eq_true_iff

/-- Winning predicate for `LEAK-BIND-K-PK`: `pk₀ ≠ pk₁` and `(dk₀, ct₀)` and `(dk₁, ct₁)` both
decapsulate to the same shared secret `some ss`. -/
def isMLKEMLeakBindKPKWin (E : WordKEM) (n : ℕ) (pk₀ dk₀ pk₁ dk₁ ct₀ ct₁ : List Bool) : Bool :=
  decide (pk₀ ≠ pk₁) &&
    match (E.toKEM n).decaps dk₀ ct₀, (E.toKEM n).decaps dk₁ ct₁ with
    | some ss₀, some ss₁ => decide (ss₀ = ss₁)
    | _, _ => false

/-- Characterization of `isMLKEMLeakBindKPKWin = true`. -/
@[simp, scoped grind =] theorem isMLKEMLeakBindKPKWin_eq_true_iff {E : WordKEM} {n : ℕ}
    {pk₀ dk₀ pk₁ dk₁ ct₀ ct₁ : List Bool} :
    isMLKEMLeakBindKPKWin E n pk₀ dk₀ pk₁ dk₁ ct₀ ct₁ = true ↔
      pk₀ ≠ pk₁ ∧
        ∃ ss, (E.toKEM n).decaps dk₀ ct₀ = some ss ∧ (E.toKEM n).decaps dk₁ ct₁ = some ss := by
  simp only [isMLKEMLeakBindKPKWin, Bool.and_eq_true, decide_eq_true_eq]
  cases (E.toKEM n).decaps dk₀ ct₀ <;> cases (E.toKEM n).decaps dk₁ ct₁ <;> grind

/-- Shared-key `LEAK-BIND-K-CT` experiment for `mlkemKeyedWordKEM`
([ConnollyBarnesGrubbs2026], Section 6.1.4). -/
noncomputable def mlkemLeakBindKCTGame (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp MLKEMLeakBindClaim) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let E := mlkemKeyedWordKEM P pkLen H deriveCoins hk
  let kp₀ ← E.keyGen n
  let kp₁ ← E.keyGen n
  let claim ← A ⟨n, hk, kp₀.1, kp₀.2, kp₁.1, kp₁.2⟩
  return isMLKEMLeakBindKCTWin E n kp₀.2 kp₁.2 claim

/-- `LEAK-BIND-K-CT` security predicate for `mlkemKeyedWordKEM`. -/
def MLKEMLeakBindKCT (P : WordPKE) (pkLen : ℕ → ℕ) (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool) : Prop :=
  ∀ A : MLKEMLeakBindChallenge → ProbComp MLKEMLeakBindClaim,
    IsPPTOn encMLKEMLeakBindChallenge encMLKEMLeakBindClaim A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (mlkemLeakBindKCTGame P pkLen H deriveCoins A n))

/-- Shared-key `LEAK-BIND-K-PK` experiment for `mlkemKeyedWordKEM`
([ConnollyBarnesGrubbs2026], Section 6.1.4). -/
noncomputable def mlkemLeakBindKPKGame (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp (List Bool × List Bool)) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let E := mlkemKeyedWordKEM P pkLen H deriveCoins hk
  let kp₀ ← E.keyGen n
  let kp₁ ← E.keyGen n
  let cts ← A ⟨n, hk, kp₀.1, kp₀.2, kp₁.1, kp₁.2⟩
  return isMLKEMLeakBindKPKWin E n kp₀.1 kp₀.2 kp₁.1 kp₁.2 cts.1 cts.2

/-- `LEAK-BIND-K-PK` security predicate for `mlkemKeyedWordKEM`. -/
def MLKEMLeakBindKPK (P : WordPKE) (pkLen : ℕ → ℕ) (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool) : Prop :=
  ∀ A : MLKEMLeakBindChallenge → ProbComp (List Bool × List Bool),
    IsPPTOn encMLKEMLeakBindChallenge (encProd encBits encBits) A →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (mlkemLeakBindKPKGame P pkLen H deriveCoins A n))

/-- Extract the colliding pair of `H`-inputs from two honest decapsulation keys and ciphertexts:
returns `(x₀, x₁)` whenever their `G`/`J` hash inputs differ, and falls back to the public-key
hash collision `(mlkemTagH ++ dk₀.pk, mlkemTagH ++ dk₁.pk)` otherwise. -/
def mlkemExtractBindingCollision (P : WordPKE)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (n : ℕ) (hk : List Bool) (dk₀ dk₁ : MLKEMWordDecapsKey) (ct₀ ct₁ : List Bool) :
    List Bool × List Bool :=
  let x₀ := mlkemWordHashInput P deriveCoins n hk dk₀ ct₀
  let x₁ := mlkemWordHashInput P deriveCoins n hk dk₁ ct₁
  if x₀ != x₁ then (x₀, x₁) else (mlkemTagH ++ dk₀.pk, mlkemTagH ++ dk₁.pk)

/-- Explicit collision-finder reduction from `mlkemLeakBindKCTGame` to `CollisionResistant H`. -/
noncomputable def mlkemLeakBindKCTToCollisionFinder (P : WordPKE)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp MLKEMLeakBindClaim) : CollisionFinder :=
  fun n hk => do
    let k0 ← P.keyGen n
    let z0 ← BitString.sampleList n
    let dk0 : MLKEMWordDecapsKey := ⟨k0.2, k0.1, H hk (mlkemTagH ++ k0.1), z0⟩
    let k1 ← P.keyGen n
    let z1 ← BitString.sampleList n
    let dk1 : MLKEMWordDecapsKey := ⟨k1.2, k1.1, H hk (mlkemTagH ++ k1.1), z1⟩
    let claim ← A ⟨n, hk, k0.1, encMLKEMWordDecapsKey dk0, k1.1, encMLKEMWordDecapsKey dk1⟩
    let d0 := if claim.useSecond₀ then dk1 else dk0
    let d1 := if claim.useSecond₁ then dk1 else dk0
    return mlkemExtractBindingCollision P deriveCoins n hk d0 d1 claim.ct₀ claim.ct₁

/-- **Uniform strict-PPT certificate** for `mlkemLeakBindKCTToCollisionFinder`. -/
theorem isPPT_mlkemLeakBindKCTToCollisionFinder {P : WordPKE}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits)
    {A : MLKEMLeakBindChallenge → ProbComp MLKEMLeakBindClaim}
    (hA : IsPPTOn encMLKEMLeakBindChallenge encMLKEMLeakBindClaim A) :
    IsPPT (encProd encBits encBits) (mlkemLeakBindKCTToCollisionFinder P H deriveCoins A) := by
  have ⟨_, _, _, _, _, _⟩ := hP
  have _ := computableInPolyTime_mlkemWordHashInput hP hCoins
  realize_ppt [mlkemLeakBindKCTToCollisionFinder, mlkemExtractBindingCollision, mlkemTagH]

private theorem extractBindingCollision_of_ct_ne (P : WordPKE)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    {n : ℕ} {hk : List Bool} {dk₀ dk₁ : MLKEMWordDecapsKey} {ct₀ ct₁ : List Bool}
    (hh0 : dk₀.pkHash = H hk (mlkemTagH ++ dk₀.pk))
    (hh1 : dk₁.pkHash = H hk (mlkemTagH ++ dk₁.pk))
    (hne : ct₀ ≠ ct₁)
    (hEqH : H hk (mlkemWordHashInput P deriveCoins n hk dk₀ ct₀) =
      H hk (mlkemWordHashInput P deriveCoins n hk dk₁ ct₁)) :
    let pair := mlkemExtractBindingCollision P deriveCoins n hk dk₀ dk₁ ct₀ ct₁
    isCollision H (fun _ _ => true) n hk pair.1 pair.2 = true := by
  dsimp only [mlkemExtractBindingCollision]
  rw [isCollision_eq_true_iff]
  split_ifs with hneX
  · exact ⟨rfl, rfl, bne_iff_ne.mp hneX, hEqH⟩
  · have hEqX : mlkemWordHashInput P deriveCoins n hk dk₀ ct₀ =
        mlkemWordHashInput P deriveCoins n hk dk₁ ct₁ := by
      simpa only [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hneX
    rcases mlkemWordHashInput_eq_imp_same_ct_or_pkHash_eq P deriveCoins hEqX with
      ⟨hpkH, hSamePK⟩ | ⟨_, hctEq⟩
    · refine ⟨rfl, rfl, fun happ => hne (hSamePK (List.append_cancel_left happ)), ?_⟩
      rw [← hh0, ← hh1, hpkH]
    · exact absurd hctEq hne

/-- **Exact zero-loss concrete `LEAK-BIND-K-CT` bound** for `mlkemKeyedWordKEM`. -/
theorem succProbability_mlkemLeakBindKCTGame_le (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp MLKEMLeakBindClaim) (n : ℕ) :
    Game.succProbability (ProbComp.eval (mlkemLeakBindKCTGame P pkLen H deriveCoins A n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (mlkemLeakBindKCTToCollisionFinder P H deriveCoins A) n)) := by
  apply Game.succProbability_mono
  simp only [mlkemLeakBindKCTGame, collisionGame, mlkemKeyedWordKEM,
    mlkemLeakBindKCTToCollisionFinder, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun hk _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun k0 _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun z0 _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun k1 _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun z1 _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun claim _ => ?_
  set dk0 : MLKEMWordDecapsKey := ⟨k0.2, k0.1, H hk (mlkemTagH ++ k0.1), z0⟩
  set dk1 : MLKEMWordDecapsKey := ⟨k1.2, k1.1, H hk (mlkemTagH ++ k1.1), z1⟩
  by_cases hwin : isMLKEMLeakBindKCTWin (mlkemKeyedWordKEM P pkLen H deriveCoins hk) n
      (encMLKEMWordDecapsKey dk0) (encMLKEMWordDecapsKey dk1) claim = true
  · obtain ⟨hne, ss, hd0, hd1⟩ := isMLKEMLeakBindKCTWin_eq_true_iff.mp hwin
    have hdec {b : Bool} {ct : List Bool}
        (hd : ((mlkemKeyedWordKEM P pkLen H deriveCoins hk).toKEM n).decaps
          (if b then encMLKEMWordDecapsKey dk1 else encMLKEMWordDecapsKey dk0) ct = some ss) :
        H hk (mlkemWordHashInput P deriveCoins n hk (if b then dk1 else dk0) ct) = ss := by
      cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, WordKEM.toKEM, mlkemKeyedWordKEM,
          Decoder.decode_enc, decide_eq_true_eq] at hd
      · split_ifs at hd
        exact Option.some.inj hd
      · split_ifs at hd
        exact Option.some.inj hd
    have hhh (b : Bool) : (if b then dk1 else dk0).pkHash =
        H hk (mlkemTagH ++ (if b then dk1 else dk0).pk) := by cases b <;> rfl
    have hcol := extractBindingCollision_of_ct_ne P H deriveCoins (hhh claim.useSecond₀)
      (hhh claim.useSecond₁) hne ((hdec hd0).trans (hdec hd1).symm)
    change PMF.pure (isMLKEMLeakBindKCTWin (mlkemKeyedWordKEM P pkLen H deriveCoins hk) n
      (encMLKEMWordDecapsKey dk0) (encMLKEMWordDecapsKey dk1) claim) true ≤ _
    rw [hwin, hcol]
  · change PMF.pure (isMLKEMLeakBindKCTWin (mlkemKeyedWordKEM P pkLen H deriveCoins hk) n
      (encMLKEMWordDecapsKey dk0) (encMLKEMWordDecapsKey dk1) claim) true ≤ _
    rw [Bool.eq_false_iff.mpr hwin]
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- **Asymptotic `LEAK-BIND-K-CT` security of `MLKEMTransform`** ([ConnollyBarnesGrubbs2026],
Section 6.1.4): follows from `CollisionResistant H` with zero correctness assumption on `P`. -/
theorem mlkemKeyedWordKEM_leakBindKCT_of_collisionResistant {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    MLKEMLeakBindKCT P pkLen H deriveCoins := fun A hA =>
  negligible_of_le
    (hCR.negligible _ (isPPT_mlkemLeakBindKCTToCollisionFinder hP hH hCoins hA))
    (succProbability_mlkemLeakBindKCTGame_le P pkLen H deriveCoins A)

/-- Explicit collision-finder reduction from `mlkemLeakBindKPKGame` to `CollisionResistant H`. -/
noncomputable def mlkemLeakBindKPKToCollisionFinder (P : WordPKE)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp (List Bool × List Bool)) : CollisionFinder :=
  fun n hk => do
    let k0 ← P.keyGen n
    let z0 ← BitString.sampleList n
    let dk0 : MLKEMWordDecapsKey := ⟨k0.2, k0.1, H hk (mlkemTagH ++ k0.1), z0⟩
    let k1 ← P.keyGen n
    let z1 ← BitString.sampleList n
    let dk1 : MLKEMWordDecapsKey := ⟨k1.2, k1.1, H hk (mlkemTagH ++ k1.1), z1⟩
    let cts ← A ⟨n, hk, k0.1, encMLKEMWordDecapsKey dk0, k1.1, encMLKEMWordDecapsKey dk1⟩
    return mlkemExtractBindingCollision P deriveCoins n hk dk0 dk1 cts.1 cts.2

/-- **Uniform strict-PPT certificate** for `mlkemLeakBindKPKToCollisionFinder`. -/
theorem isPPT_mlkemLeakBindKPKToCollisionFinder {P : WordPKE}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits)
    {A : MLKEMLeakBindChallenge → ProbComp (List Bool × List Bool)}
    (hA : IsPPTOn encMLKEMLeakBindChallenge (encProd encBits encBits) A) :
    IsPPT (encProd encBits encBits) (mlkemLeakBindKPKToCollisionFinder P H deriveCoins A) := by
  have ⟨_, _, _, _, _, _⟩ := hP
  have _ := computableInPolyTime_mlkemWordHashInput hP hCoins
  realize_ppt [mlkemLeakBindKPKToCollisionFinder, mlkemExtractBindingCollision, mlkemTagH]

private theorem extractBindingCollision_of_pk_ne_and_seed_ne (P : WordPKE)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    {n : ℕ} {hk : List Bool} {dk₀ dk₁ : MLKEMWordDecapsKey} {ct₀ ct₁ : List Bool}
    (hh0 : dk₀.pkHash = H hk (mlkemTagH ++ dk₀.pk))
    (hh1 : dk₁.pkHash = H hk (mlkemTagH ++ dk₁.pk))
    (hnePK : dk₀.pk ≠ dk₁.pk) (hneSeed : dk₀.seed ≠ dk₁.seed)
    (hEqH : H hk (mlkemWordHashInput P deriveCoins n hk dk₀ ct₀) =
      H hk (mlkemWordHashInput P deriveCoins n hk dk₁ ct₁)) :
    let pair := mlkemExtractBindingCollision P deriveCoins n hk dk₀ dk₁ ct₀ ct₁
    isCollision H (fun _ _ => true) n hk pair.1 pair.2 = true := by
  dsimp only [mlkemExtractBindingCollision]
  rw [isCollision_eq_true_iff]
  split_ifs with hneX
  · exact ⟨rfl, rfl, bne_iff_ne.mp hneX, hEqH⟩
  · have hEqX : mlkemWordHashInput P deriveCoins n hk dk₀ ct₀ =
        mlkemWordHashInput P deriveCoins n hk dk₁ ct₁ := by
      simpa only [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hneX
    rcases mlkemWordHashInput_eq_imp_same_ct_or_pkHash_eq P deriveCoins hEqX with
      ⟨hpkH, _⟩ | ⟨hseedEq, _⟩
    · refine ⟨rfl, rfl, fun happ => hnePK (List.append_cancel_left happ), ?_⟩
      rw [← hh0, ← hh1, hpkH]
    · exact absurd hseedEq hneSeed

private theorem uniformList_decide_eq_apply_true {n : ℕ} {z0 : List Bool}
    (hz0 : z0.length = n) :
    ((BitString.uniformList n).bind fun z1 => PMF.pure (decide (z1 = z0))) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simp only [Probability.PMF.bind_pure_decide_eq_apply_true', BitString.uniformList_apply, hz0,
    ↓reduceIte]

private theorem leakBindKPK_inner_bound (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp (List Bool × List Bool))
    (n : ℕ) (hk : List Bool) (k0 k1 : List Bool × List Bool)
    {z0 : List Bool} (hz0Len : z0.length = n) :
    let dk0 : MLKEMWordDecapsKey := ⟨k0.2, k0.1, H hk (mlkemTagH ++ k0.1), z0⟩
    ((BitString.sampleList n).eval.bind fun z1 =>
      let dk1 : MLKEMWordDecapsKey := ⟨k1.2, k1.1, H hk (mlkemTagH ++ k1.1), z1⟩
      (A ⟨n, hk, k0.1, encMLKEMWordDecapsKey dk0, k1.1, encMLKEMWordDecapsKey dk1⟩).eval.bind
        fun cts => PMF.pure (isMLKEMLeakBindKPKWin
          (mlkemKeyedWordKEM P pkLen H deriveCoins hk) n k0.1
          (encMLKEMWordDecapsKey dk0) k1.1 (encMLKEMWordDecapsKey dk1) cts.1 cts.2)) true ≤
      ((BitString.sampleList n).eval.bind fun z1 =>
        let dk1 : MLKEMWordDecapsKey := ⟨k1.2, k1.1, H hk (mlkemTagH ++ k1.1), z1⟩
        (A ⟨n, hk, k0.1, encMLKEMWordDecapsKey dk0, k1.1, encMLKEMWordDecapsKey dk1⟩).eval.bind
          fun cts =>
            let pair := mlkemExtractBindingCollision P deriveCoins n hk dk0 dk1 cts.1 cts.2
            PMF.pure (isCollision H (fun _ _ => true) n hk pair.1 pair.2)) true +
        ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  dsimp only
  set dk0 : MLKEMWordDecapsKey := ⟨k0.2, k0.1, H hk (mlkemTagH ++ k0.1), z0⟩
  rw [← uniformList_decide_eq_apply_true hz0Len, ← BitString.eval_sampleList]
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun z1 _ => ?_
  by_cases hzeq : z1 = z0
  · subst hzeq
    simp only [decide_true, PMF.pure_apply, ↓reduceIte]
    exact (PMF.coe_le_one _ _).trans le_add_self
  · refine le_trans (Probability.PMF.bind_apply_mono_on_support _ true fun cts _ => ?_) le_self_add
    set dk1 : MLKEMWordDecapsKey := ⟨k1.2, k1.1, H hk (mlkemTagH ++ k1.1), z1⟩
    by_cases hwin : isMLKEMLeakBindKPKWin (mlkemKeyedWordKEM P pkLen H deriveCoins hk) n k0.1
        (encMLKEMWordDecapsKey dk0) k1.1 (encMLKEMWordDecapsKey dk1) cts.1 cts.2 = true
    · obtain ⟨hnePK, ss, hd0, hd1⟩ := isMLKEMLeakBindKPKWin_eq_true_iff.mp hwin
      simp only [WordKEM.toKEM, mlkemKeyedWordKEM, Decoder.decode_enc,
        decide_eq_true_eq] at hd0 hd1
      split_ifs at hd0; split_ifs at hd1
      have hcol := extractBindingCollision_of_pk_ne_and_seed_ne P H deriveCoins rfl rfl
        hnePK (Ne.symm hzeq) ((Option.some.inj hd0).trans (Option.some.inj hd1).symm)
      rw [hwin, hcol]
    · simp only [Bool.eq_false_iff.mpr hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        zero_le]

/-- **Exact concrete `LEAK-BIND-K-PK` bound** for `mlkemKeyedWordKEM`
([ConnollyBarnesGrubbs2026], Section 6.1.4): any win either yields a collision in `H` or hits the
independent implicit-rejection seed collision `z₀ = z₁` (probability `(2 ^ n)⁻¹`). -/
theorem succProbability_mlkemLeakBindKPKGame_le (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (A : MLKEMLeakBindChallenge → ProbComp (List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (ProbComp.eval (mlkemLeakBindKPKGame P pkLen H deriveCoins A n)) ≤
      Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
        (mlkemLeakBindKPKToCollisionFinder P H deriveCoins A) n)) + ((2 : ℝ≥0) ^ n)⁻¹ := by
  have hbound :
      ProbComp.eval (mlkemLeakBindKPKGame P pkLen H deriveCoins A n) true ≤
        ProbComp.eval (collisionGame H (fun _ _ => true)
          (mlkemLeakBindKPKToCollisionFinder P H deriveCoins A) n) true + ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    simp only [mlkemLeakBindKPKGame, collisionGame, mlkemKeyedWordKEM,
      mlkemLeakBindKPKToCollisionFinder, pmf_norm]
    refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun hk _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun k0 _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun z0 hz0 =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun k1 _ => ?_
    exact leakBindKPK_inner_bound P pkLen H deriveCoins A n hk k0 k1
      (length_of_mem_support_sampleList hz0)
  ennreal_to_nnreal [Game.succProbability] using hbound

/-- **Asymptotic `LEAK-BIND-K-PK` security of `MLKEMTransform`** ([ConnollyBarnesGrubbs2026],
Section 6.1.4; Cremers–Dax–Medinger, CCS 2024): under `CollisionResistant H`,
`mlkemKeyedWordKEM` satisfies `LEAK-BIND-K-PK`. -/
theorem mlkemKeyedWordKEM_leakBindKPK_of_collisionResistant {P : WordPKE} {pkLen : ℕ → ℕ}
    {H : List Bool → List Bool → List Bool}
    {deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool}
    (hCR : CollisionResistant H) (hP : P.IsEfficient)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hCoins : ComputableInPolyTime (fun (n, hk, m, hPk) => deriveCoins n hk m hPk)
      encEncDetInput encBits) :
    MLKEMLeakBindKPK P pkLen H deriveCoins := fun A hA => by
  have _ := hCR.negligible _ (isPPT_mlkemLeakBindKPKToCollisionFinder hP hH hCoins hA)
  have _ : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by
    simpa only [inv_pow] using negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
  negligible using succProbability_mlkemLeakBindKPKGame_le P pkLen H deriveCoins A

/-- **Shared-seed implicit-rejection collision lemma** underlying the `MAL-BIND-K-PK` failure
(Cremers–Dax–Medinger, CCS 2024): if two decapsulation keys share the same implicit-rejection seed
`dk₀.seed = dk₁.seed`, any valid-length ciphertext failing re-encryption under both keys
decapsulates under both keys to `some (H hk (mlkemTagJ ++ encProd encBits encBits (dk₀.seed, ct)))`
even when `dk₀.pk ≠ dk₁.pk` — demonstrating why honest independent seeds in `LEAK-BIND-K-PK` are
essential. -/
theorem mlkemKeyedWordKEM_sharedSeed_reject_eq (P : WordPKE) (pkLen : ℕ → ℕ)
    (H : List Bool → List Bool → List Bool)
    (deriveCoins : ℕ → List Bool → List Bool → List Bool → List Bool)
    (n : ℕ) (hk : List Bool) (dk₀ dk₁ : MLKEMWordDecapsKey) (ct : List Bool)
    (hct : ct.length = P.ctLen n) (hhk : hk.length = n) (hseed : dk₀.seed = dk₁.seed)
    (hrej0 : ∀ m, P.dec n dk₀.sk ct = some m → m.length = P.msgLen n →
      P.encDet n dk₀.pk m (deriveCoins n hk m dk₀.pkHash) ≠ ct)
    (hrej1 : ∀ m, P.dec n dk₁.sk ct = some m → m.length = P.msgLen n →
      P.encDet n dk₁.pk m (deriveCoins n hk m dk₁.pkHash) ≠ ct) :
    ((mlkemKeyedWordKEM P pkLen H deriveCoins hk).toKEM n).decaps
        (encMLKEMWordDecapsKey dk₀) ct =
      some (H hk (mlkemTagJ ++ encProd encBits encBits (dk₀.seed, ct))) ∧
    ((mlkemKeyedWordKEM P pkLen H deriveCoins hk).toKEM n).decaps
        (encMLKEMWordDecapsKey dk₁) ct =
      some (H hk (mlkemTagJ ++ encProd encBits encBits (dk₀.seed, ct))) := by
  have hrej : ∀ (dk : MLKEMWordDecapsKey),
      (∀ m, P.dec n dk.sk ct = some m → m.length = P.msgLen n →
        P.encDet n dk.pk m (deriveCoins n hk m dk.pkHash) ≠ ct) →
      mlkemWordHashInput P deriveCoins n hk dk ct =
        mlkemTagJ ++ encProd encBits encBits (dk.seed, ct) := by
    intro dk h
    rcases mlkemWordHashInput_cases P deriveCoins n hk dk ct with
      ⟨m, hdec, hlen, henc, _⟩ | hEq
    · exact absurd henc (h m hdec hlen)
    · exact hEq
  simp only [WordKEM.toKEM, mlkemKeyedWordKEM, Decoder.decode_enc, decide_eq_true_eq, hct, hhk,
    and_self, ↓reduceIte, hrej dk₀ hrej0, hrej dk₁ hrej1, hseed]

/-! ### Section 4: Checked Negative Attack Witnesses & `WordKEM.WellFormed` Checks -/

section NegativeWitnesses

/-- Length-preserving constant hash function (`(constWordHash hk x).length = hk.length`) used in
negative attack witnesses and concrete `WordKEM.WellFormed` checks. -/
def constWordHash (hk _ : List Bool) : List Bool := List.replicate hk.length false

/-- Constant coin-derivation function used in negative attack witnesses. -/
def constDeriveCoins (_ : ℕ) (_ _ _ : List Bool) : List Bool := []

/-- Minimal fixed-width 1-bit-public-key, 1-bit-ciphertext `WordPKE` witness
(`pk ∈ {[false], [true]}`, `ct = [false]`, `ctLen = 1`). -/
noncomputable def oneBitPKWordPKE : WordPKE where
  msgLen _ := 0
  coinLen _ := 0
  ctLen _ := 1
  keyGen _ := do
    let b ← ProbComp.uniform Bool
    return ([b], [])
  encDet _ _ _ _ := [false]
  dec _ _ _ := some []

/-- Constant-output `C2PRI` attacker against `mlkemSaltedWordKEM` under `constWordHash`. -/
def constHashC2PRIAttack (_ : C2PRIChallenge) : ProbComp (List Bool) :=
  pure [true]

/-- Constant-output shared-key `C2PRI` attacker against `mlkemKeyedWordKEM` under `constWordHash`.
-/
def constHashKeyedC2PRIAttack (_ : MLKEMKeyedC2PRIChallenge) : ProbComp (List Bool) :=
  pure [true]

/-- Constant-output `LEAK-BIND-K-CT` attacker under `constWordHash`. -/
def constHashLeakBindKCTAttack (_ : MLKEMLeakBindChallenge) :
    ProbComp MLKEMLeakBindClaim :=
  pure ⟨false, [false], false, [true]⟩

/-- Constant-output `LEAK-BIND-K-PK` attacker under `constWordHash`. -/
def constHashLeakBindKPKAttack (_ : MLKEMLeakBindChallenge) :
    ProbComp (List Bool × List Bool) :=
  pure ([false], [false])

private theorem isPPTOn_constHashC2PRIAttack :
    IsPPTOn encC2PRIChallenge encBits constHashC2PRIAttack := by
  realize_ppt [constHashC2PRIAttack]

private theorem isPPTOn_constHashKeyedC2PRIAttack :
    IsPPTOn encMLKEMKeyedC2PRIChallenge encBits constHashKeyedC2PRIAttack := by
  realize_ppt [constHashKeyedC2PRIAttack]

private theorem isPPTOn_constHashLeakBindKCTAttack :
    IsPPTOn encMLKEMLeakBindChallenge encMLKEMLeakBindClaim constHashLeakBindKCTAttack := by
  realize_ppt [constHashLeakBindKCTAttack]

private theorem isPPTOn_constHashLeakBindKPKAttack :
    IsPPTOn encMLKEMLeakBindChallenge (encProd encBits encBits) constHashLeakBindKPKAttack := by
  realize_ppt [constHashLeakBindKPKAttack]

private example (hk : List Bool) :
    (mlkemSaltedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins).WellFormed ∧
    (mlkemKeyedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins
      hk).WellFormed := by
  have hPK : ∀ n keys, keys ∈ (ProbComp.eval (oneBitPKWordPKE.keyGen n)).support →
      keys.1.length = 1 := by
    intro n keys hkeys
    supp_cases hkeys [oneBitPKWordPKE] with ⟨b, -, rfl⟩
    rfl
  exact ⟨mlkemSaltedWordKEM_wellFormed hPK (fun _ _ _ _ _ => rfl)
      (fun _ _ => List.length_replicate),
    mlkemKeyedWordKEM_wellFormed hPK (fun _ _ _ _ _ => rfl) (fun _ _ => List.length_replicate)⟩

/-- **Checked negative witness for `c2priGame` on `mlkemSaltedWordKEM` (probability `= 1`)**. -/
theorem succProbability_c2priGame_mlkemSalted_constHash_eq_one (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (c2priGame (mlkemSaltedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins)
        constHashC2PRIAttack n)) = 1 := by
  have hEval : ProbComp.eval (c2priGame
      (mlkemSaltedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins)
      constHashC2PRIAttack n) = PMF.pure true := by
    simp only [c2priGame, mlkemSaltedWordKEM, oneBitPKWordPKE, constWordHash, constDeriveCoins,
      constHashC2PRIAttack, Decoder.decode_enc, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    have hhkLen : hk.length = n := length_of_mem_support_sampleList hhk
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun z _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun m _ => ?_
    simp only [isC2PRIWin, WordKEM.toKEM, Decoder.decode_enc, hhkLen, ↓reduceIte,
      List.length_singleton, decide_true, Bool.true_and, ne_eq, List.cons.injEq,
      Bool.true_eq_false, and_true, not_false_eq_true, and_self, beq_self_eq_true]
  simp only [hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked refutation of `WordKEM.C2PRI`** for `mlkemSaltedWordKEM` under a constant hash. -/
theorem not_mlkemSaltedWordKEM_c2pri_constHash :
    ¬ (mlkemSaltedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins).C2PRI := by
  intro hSec
  have hneg := hSec constHashC2PRIAttack isPPTOn_constHashC2PRIAttack
  simp only [succProbability_c2priGame_mlkemSalted_constHash_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Checked negative witness for `mlkemKeyedC2PRIGame` (probability `= 1`)**. -/
theorem succProbability_mlkemKeyedC2PRIGame_constHash_eq_one (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (mlkemKeyedC2PRIGame oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins
        constHashKeyedC2PRIAttack n)) = 1 := by
  have hEval : ProbComp.eval (mlkemKeyedC2PRIGame oneBitPKWordPKE (fun _ => 1) constWordHash
      constDeriveCoins constHashKeyedC2PRIAttack n) = PMF.pure true := by
    simp only [mlkemKeyedC2PRIGame, c2priGame, mlkemKeyedWordKEM, oneBitPKWordPKE, constWordHash,
      constDeriveCoins, constHashKeyedC2PRIAttack, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    have hhkLen : hk.length = n := length_of_mem_support_sampleList hhk
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun z _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun m _ => ?_
    simp only [isC2PRIWin, WordKEM.toKEM, hhkLen, ↓reduceIte, List.length_singleton, decide_true,
      Bool.true_and, ne_eq, List.cons.injEq, Bool.true_eq_false, and_true, not_false_eq_true,
      beq_self_eq_true]
  simp only [hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked refutation of `MLKEMKeyedC2PRI`** under a constant hash. -/
theorem not_mlkemKeyedC2PRI_constHash :
    ¬ MLKEMKeyedC2PRI oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins := by
  intro hSec
  have hneg := hSec constHashKeyedC2PRIAttack isPPTOn_constHashKeyedC2PRIAttack
  simp only [succProbability_mlkemKeyedC2PRIGame_constHash_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Checked negative witness for `mlkemLeakBindKCTGame` (probability `= 1`)**. -/
theorem succProbability_mlkemLeakBindKCTGame_constHash_eq_one (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (mlkemLeakBindKCTGame oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins
        constHashLeakBindKCTAttack n)) = 1 := by
  have hEval : ProbComp.eval (mlkemLeakBindKCTGame oneBitPKWordPKE (fun _ => 1) constWordHash
      constDeriveCoins constHashLeakBindKCTAttack n) = PMF.pure true := by
    simp only [mlkemLeakBindKCTGame, mlkemKeyedWordKEM, oneBitPKWordPKE, constWordHash,
      constDeriveCoins, constHashLeakBindKCTAttack, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun hk hhk => ?_
    have hhkLen : hk.length = n := length_of_mem_support_sampleList hhk
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun b0 _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun z0 _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun b1 _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun z1 _ => ?_
    simp only [isMLKEMLeakBindKCTWin, isMalBindKCollision, WordKEM.toKEM, hhkLen,
      Bool.false_eq_true, ↓reduceIte, List.length_singleton, decide_true, Bool.true_and, ne_eq,
      List.cons.injEq, and_true, not_false_eq_true]
  simp only [hEval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Checked refutation of `MLKEMLeakBindKCT`** under a constant hash. -/
theorem not_mlkemLeakBindKCT_constHash :
    ¬ MLKEMLeakBindKCT oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins := by
  intro hSec
  have hneg := hSec constHashLeakBindKCTAttack isPPTOn_constHashLeakBindKCTAttack
  simp only [succProbability_mlkemLeakBindKCTGame_constHash_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- **Checked negative witness for `mlkemLeakBindKPKGame` (probability `= 1 / 2`)**. -/
theorem succProbability_mlkemLeakBindKPKGame_constHash_eq_half (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (mlkemLeakBindKPKGame oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins
        constHashLeakBindKPKAttack n)) = 1 / 2 := by
  have hEval : ProbComp.eval (mlkemLeakBindKPKGame oneBitPKWordPKE (fun _ => 1) constWordHash
      constDeriveCoins constHashLeakBindKPKAttack n) =
      (PMF.uniformOfFintype Bool).bind fun b0 =>
        (PMF.uniformOfFintype Bool).map fun b1 => decide (b0 ≠ b1) := by
    have hwin {hk : List Bool} (hhk : hk.length = n) (b0 b1 : Bool) (z0 z1 : List Bool) :
        isMLKEMLeakBindKPKWin
          (mlkemKeyedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins hk)
          n [b0] (encMLKEMWordDecapsKey ⟨[], [b0], List.replicate hk.length false, z0⟩) [b1]
          (encMLKEMWordDecapsKey ⟨[], [b1], List.replicate hk.length false, z1⟩) [false] [false] =
          decide (b0 ≠ b1) := by
      simp only [isMLKEMLeakBindKPKWin, WordKEM.toKEM, mlkemKeyedWordKEM, oneBitPKWordPKE,
        constWordHash, hhk, List.length_singleton, ↓reduceIte, decide_true, Bool.and_true,
        ne_eq, List.cons.injEq, and_true]
    have hkg (hk : List Bool) :
        ((mlkemKeyedWordKEM oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins hk).keyGen
          n).eval =
          (PMF.uniformOfFintype Bool).bind fun b =>
            (BitString.sampleList n).eval.bind fun z =>
              PMF.pure ([b],
                encMLKEMWordDecapsKey ⟨[], [b], List.replicate hk.length false, z⟩) := by
      simp only [mlkemKeyedWordKEM, oneBitPKWordPKE, constWordHash, pmf_norm, ProbComp.eval_uniform]
    have hcongr : ProbComp.eval (mlkemLeakBindKPKGame oneBitPKWordPKE (fun _ => 1) constWordHash
        constDeriveCoins constHashLeakBindKPKAttack n) =
        (BitString.sampleList n).eval.bind fun _ =>
          (PMF.uniformOfFintype Bool).bind fun b0 =>
            (PMF.uniformOfFintype Bool).map fun b1 => decide (b0 ≠ b1) := by
      simp only [mlkemLeakBindKPKGame, constHashLeakBindKPKAttack, pmf_norm]
      simp_rw [hkg, PMF.bind_bind, PMF.pure_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun hk hhk => ?_
      simp_rw [hwin (length_of_mem_support_sampleList hhk), PMF.bind_const]
      rfl
    rw [hcongr, PMF.bind_const]
  rw [hEval]
  have htrue : ((PMF.uniformOfFintype Bool).bind fun b0 =>
      (PMF.uniformOfFintype Bool).map fun b1 => decide (b0 ≠ b1)) true = (2 : ℝ≥0∞)⁻¹ := by
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool, ne_eq, not_true_eq_false, decide_false,
      Bool.true_eq_false, ↓reduceIte, decide_true, Bool.false_eq_true, not_false_eq_true,
      zero_add, add_zero]
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

/-- **Checked refutation of `MLKEMLeakBindKPK`** under a constant hash. -/
theorem not_mlkemLeakBindKPK_constHash :
    ¬ MLKEMLeakBindKPK oneBitPKWordPKE (fun _ => 1) constWordHash constDeriveCoins := by
  intro hSec
  have hneg := hSec constHashLeakBindKPKAttack isPPTOn_constHashLeakBindKPKAttack
  simp only [succProbability_mlkemLeakBindKPKGame_constHash_eq_half] at hneg
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hneg

end NegativeWitnesses

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
