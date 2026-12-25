/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# The Chaum–Pedersen verifier in polynomial time

The verifier of `PrimeOrderGroupFamily.chaumPedersenFamily` ([BonehShoup2023], Section 19.5.2,
Figure 19.7) as a deterministic polynomial-time word function: it checks `z • g = t₁ + c • v` and
`z • u = t₂ + c • w` with the family's word operations and compares the encodings.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenVerifyWordUnchecked`: canonical-input-only
  verifier on words, certifying `EfficientVerifier` for arbitrary `PrimeOrderGroupFamily` without
  requiring a group-membership predicate.
* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenVerifyWord`: membership-, framing-, and
  canonical-scalar-checked verifier on words over a `CanonicalElemMembership F` for untrusted
  inputs.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.verifierRealizedBy_chaumPedersenVerifyWordUnchecked`,
  `Cslib.Crypto.PrimeOrderGroupFamily.verifierRealizedBy_chaumPedersenVerifyWord`:
  both verifiers realize the verifier of `chaumPedersenFamily` (and `chaumPedersenProbFamily`) on
  canonical encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.chaumPedersenVerifyWord_eq_true_iff`: raw-word soundness and
  completeness equivalence characterizing `chaumPedersenVerifyWord` on arbitrary candidate words.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_chaumPedersenVerifyWordUnchecked`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_chaumPedersenVerifyWord`: uniform
  polynomial-time certificates for both verifiers.
* `Cslib.Crypto.PrimeOrderGroupFamily.efficientVerifier_chaumPedersen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.efficientVerifier_chaumPedersenProb`: both Chaum–Pedersen
  families have an efficient verifier.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.5.2.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols Protocols.SigmaProtocol

variable (F : PrimeOrderGroupFamily)

/-- Canonical-input-only Chaum–Pedersen verifier on words: on the index `(n, d)`, an encoded
statement `(u, v, w)`, an encoded commitment `(t₁, t₂)`, and binary `c` and `z`, compare the
encodings of `z • g` with `t₁ + c • v` and of `z • u` with `t₂ + c • w`.

**Scope:** Assumes `y`, `t`, `c`, and `z` are already canonical encodings produced by
`chaumPedersenEncoding`. Does not check group-element membership (`CanonicalElemMembership`),
canonical delimiter framing of `y` or `t`, or canonical scalar encodings (`ofBits c < F.order d`,
`(ofBits c).bits = c`, `ofBits z < F.order d`, `(ofBits z).bits = z`); adversarial non-canonical
words can forge acceptance even on canonically encoded false statements on valid
`PrimeOrderGroupFamily` instances. Use `chaumPedersenVerifyWord` with a
`CanonicalElemMembership F` for untrusted inputs. -/
@[expose] def chaumPedersenVerifyWordUnchecked
    (p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool) : Bool :=
  let ((_, d), y, t, c, z) := p
  decide (F.smul (d, ofBits z, F.encode d (F.generator d)) =
      F.add (d, undelimit t, F.smul (d, ofBits c, undelimit (dropDelimited y)))) &&
    decide (F.smul (d, ofBits z, undelimit y) =
      F.add (d, dropDelimited t, F.smul (d, ofBits c, dropDelimited (dropDelimited y))))

/-- Membership- and framing-checked Chaum–Pedersen verifier on words over a
`PrimeOrderGroupFamily` equipped with a canonical encoding membership predicate
`cm : CanonicalElemMembership F`.

Validates canonical `encProd` framing of the statement `y = (u, v, w)` and commitment
`t = (t₁, t₂)`, canonical group-element membership of `u, v, w, t₁, t₂` via `cm.isElem d`, and
canonical binary scalar encodings `ofBits c < F.order d`, `(ofBits c).bits = c`,
`ofBits z < F.order d`, `(ofBits z).bits = z`, and then evaluates
`chaumPedersenVerifyWordUnchecked`. -/
@[expose] def chaumPedersenVerifyWord (cm : CanonicalElemMembership F)
    (p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool) : Bool :=
  let ((_, d), y, t, c, z) := p
  let u := undelimit y
  let vw := dropDelimited y
  let v := undelimit vw
  let w := dropDelimited vw
  let t₁ := undelimit t
  let t₂ := dropDelimited t
  decide (encProd encBits (encProd encBits encBits) (u, v, w) = y) &&
    decide (encProd encBits encBits (t₁, t₂) = t) &&
    cm.isElem d u && cm.isElem d v && cm.isElem d w &&
    cm.isElem d t₁ && cm.isElem d t₂ &&
    decide (ofBits c < F.order d) && decide ((ofBits c).bits = c) &&
    decide (ofBits z < F.order d) && decide ((ofBits z).bits = z) &&
    F.chaumPedersenVerifyWordUnchecked p

/-- `chaumPedersenVerifyWordUnchecked` is computable in polynomial time. -/
theorem computableInPolyTime_chaumPedersenVerifyWordUnchecked :
    ComputableInPolyTime F.chaumPedersenVerifyWordUnchecked
      (encProd F.chaumPedersenEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) encBool := by
  unfold chaumPedersenVerifyWordUnchecked
  fun_prop

/-- `chaumPedersenVerifyWord` is computable in polynomial time on arbitrary (possibly malformed)
inputs. -/
theorem computableInPolyTime_chaumPedersenVerifyWord (cm : CanonicalElemMembership F) :
    ComputableInPolyTime (F.chaumPedersenVerifyWord cm)
      (encProd F.chaumPedersenEncoding.index
        (encProd encBits (encProd encBits (encProd encBits encBits)))) encBool := by
  let encIn := encProd F.chaumPedersenEncoding.index
    (encProd encBits (encProd encBits (encProd encBits encBits)))
  have horder := F.computableInPolyTime_order
  have hframeY : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        decide (encProd encBits (encProd encBits encBits)
          (undelimit p.2.1, undelimit (dropDelimited p.2.1),
            dropDelimited (dropDelimited p.2.1)) = p.2.1)) encIn encBool :=
    ((by fun_prop : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        (undelimit p.2.1, undelimit (dropDelimited p.2.1),
          dropDelimited (dropDelimited p.2.1)))
      encIn (encProd encBits (encProd encBits encBits))).encoding_comp).decide_eq' (by fun_prop)
  have hframeT : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        decide (encProd encBits encBits (undelimit p.2.2.1, dropDelimited p.2.2.1) = p.2.2.1))
      encIn encBool :=
    ((by fun_prop : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        (undelimit p.2.2.1, dropDelimited p.2.2.1))
      encIn (encProd encBits encBits)).encoding_comp).decide_eq' (by fun_prop)
  have hmem : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        cm.isElem p.1.2 (undelimit p.2.1) &&
          cm.isElem p.1.2 (undelimit (dropDelimited p.2.1)) &&
          cm.isElem p.1.2 (dropDelimited (dropDelimited p.2.1)) &&
          cm.isElem p.1.2 (undelimit p.2.2.1) &&
          cm.isElem p.1.2 (dropDelimited p.2.2.1)) encIn encBool := by
    fun_prop
  have hscalars : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × List Bool × List Bool × List Bool × List Bool =>
        decide (ofBits p.2.2.2.1 < F.order p.1.2) &&
          decide ((ofBits p.2.2.2.1).bits = p.2.2.2.1) &&
          decide (ofBits p.2.2.2.2 < F.order p.1.2) &&
          decide ((ofBits p.2.2.2.2).bits = p.2.2.2.2)) encIn encBool := by
    fun_prop
  exact (((hframeY.bool_and' hframeT).bool_and' hmem).bool_and'
    (hscalars.bool_and' F.computableInPolyTime_chaumPedersenVerifyWordUnchecked)).of_enc_eq
      fun p => by simp [chaumPedersenVerifyWord, Bool.and_assoc]

/-- On canonical encodings, `chaumPedersenVerifyWordUnchecked` is the verifier of
`chaumPedersenFamily`. -/
theorem verifierRealizedBy_chaumPedersenVerifyWordUnchecked :
    VerifierRealizedBy F.chaumPedersenFamily F.chaumPedersenEncoding
      F.chaumPedersenVerifyWordUnchecked := by
  rintro ⟨n, d⟩ ⟨u, v, w⟩ ⟨t₁, t₂⟩ c z
  rw [Bool.eq_iff_iff]
  change _ ↔ (F.chaumPedersenFamily (n, d)).Accepts (u, v, w) (t₁, t₂) c z
  rw [chaumPedersenFamily, chaumPedersen_accepts_iff]
  simp only [chaumPedersenVerifyWordUnchecked, chaumPedersenEncoding, undelimit_encProd,
    dropDelimited_encProd,
    encodeEmbedding, encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
    F.smul_encode, F.add_encode, Bool.and_eq_true, decide_eq_true_eq,
    (F.encode_injective d).eq_iff, ZMod.natCast_zmod_val, Function.Embedding.refl_apply]

/-- On canonical encodings, `chaumPedersenVerifyWord` is the verifier of `chaumPedersenFamily`. -/
theorem verifierRealizedBy_chaumPedersenVerifyWord (cm : CanonicalElemMembership F) :
    VerifierRealizedBy F.chaumPedersenFamily F.chaumPedersenEncoding
      (F.chaumPedersenVerifyWord cm) := by
  rintro ⟨n, d⟩ ⟨u, v, w⟩ ⟨t₁, t₂⟩ c z
  have hcheck := F.verifierRealizedBy_chaumPedersenVerifyWordUnchecked (n, d) (u, v, w) (t₁, t₂) c z
  have hy : encProd encBits (encProd encBits encBits) (F.encode d u, F.encode d v, F.encode d w) =
      F.chaumPedersenEncoding.statement (n, d) (u, v, w) := rfl
  have ht : encProd encBits encBits (F.encode d t₁, F.encode d t₂) =
      F.chaumPedersenEncoding.commitment (n, d) (t₁, t₂) := rfl
  dsimp only [chaumPedersenVerifyWord]
  rw [show undelimit (F.chaumPedersenEncoding.statement (n, d) (u, v, w)) = F.encode d u from
      undelimit_encProd _ _ _ _,
    show dropDelimited (F.chaumPedersenEncoding.statement (n, d) (u, v, w)) =
      encProd (F.encodeEmbedding d) (F.encodeEmbedding d) (v, w) from dropDelimited_encProd _ _ _ _,
    undelimit_encProd, dropDelimited_encProd,
    show undelimit (F.chaumPedersenEncoding.commitment (n, d) (t₁, t₂)) = F.encode d t₁ from
      undelimit_encProd _ _ _ _,
    show dropDelimited (F.chaumPedersenEncoding.commitment (n, d) (t₁, t₂)) = F.encode d t₂ from
      dropDelimited_encProd _ _ _ _]
  simp only [encodeEmbedding, Function.Embedding.coeFn_mk, hy, ht, cm.isElem_encode,
    chaumPedersenEncoding, encScalar, encNat_apply, ofBits_bits, ZMod.val_lt,
    decide_true, Bool.true_and, Bool.and_true]
  exact hcheck

/-- Raw-word soundness and completeness of `chaumPedersenVerifyWord`: on arbitrary candidate words
`(y, t, c, z)`, acceptance holds if and only if all four words are canonical `chaumPedersenEncoding`
encodings of a statement, commitment, challenge, and response accepted by `chaumPedersenFamily`. -/
theorem chaumPedersenVerifyWord_eq_true_iff (cm : CanonicalElemMembership F)
    (n : ℕ) (d : F.Desc) (y t c z : List Bool) :
    F.chaumPedersenVerifyWord cm ((n, d), y, t, c, z) = true ↔
      ∃ (u v w t₁ t₂ : F.Carrier d) (c' z' : ZMod (F.order d)),
        y = F.chaumPedersenEncoding.statement (n, d) (u, v, w) ∧
        t = F.chaumPedersenEncoding.commitment (n, d) (t₁, t₂) ∧
        c = F.chaumPedersenEncoding.challenge (n, d) c' ∧
        z = F.chaumPedersenEncoding.response (n, d) z' ∧
        (F.chaumPedersenFamily (n, d)).Accepts (u, v, w) (t₁, t₂) c' z' := by
  constructor
  · intro h
    simp only [chaumPedersenVerifyWord, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, ht⟩, hu⟩, hv⟩, hw⟩, ht₁⟩, ht₂⟩, hcLt⟩, hcBits⟩, hzLt⟩, hzBits⟩, hchk⟩ := h
    obtain ⟨u, hu'⟩ := (cm.isElem_iff d _).mp hu
    obtain ⟨v, hv'⟩ := (cm.isElem_iff d _).mp hv
    obtain ⟨w, hw'⟩ := (cm.isElem_iff d _).mp hw
    obtain ⟨t₁, ht₁'⟩ := (cm.isElem_iff d _).mp ht₁
    obtain ⟨t₂, ht₂'⟩ := (cm.isElem_iff d _).mp ht₂
    have hy' : y = F.chaumPedersenEncoding.statement (n, d) (u, v, w) := by
      rw [← hy, hu', hv', hw']; rfl
    have ht' : t = F.chaumPedersenEncoding.commitment (n, d) (t₁, t₂) := by
      rw [← ht, ht₁', ht₂']; rfl
    have hc' : c = F.chaumPedersenEncoding.challenge (n, d) (ofBits c : ZMod (F.order d)) := by
      change c = ((ofBits c : ZMod (F.order d)).val).bits
      rw [ZMod.val_natCast_of_lt hcLt, hcBits]
    have hz' : z = F.chaumPedersenEncoding.response (n, d) (ofBits z : ZMod (F.order d)) := by
      change z = ((ofBits z : ZMod (F.order d)).val).bits
      rw [ZMod.val_natCast_of_lt hzLt, hzBits]
    rw [hy', ht', hc', hz', F.verifierRealizedBy_chaumPedersenVerifyWordUnchecked] at hchk
    exact ⟨u, v, w, t₁, t₂, (ofBits c : ZMod (F.order d)), (ofBits z : ZMod (F.order d)),
      hy', ht', hc', hz', hchk⟩
  · rintro ⟨u, v, w, t₁, t₂, c', z', rfl, rfl, rfl, rfl, hacc⟩
    rw [F.verifierRealizedBy_chaumPedersenVerifyWord cm]
    exact hacc

/-- **The Chaum–Pedersen protocol has an efficient verifier.** -/
theorem efficientVerifier_chaumPedersen :
    EfficientVerifier F.chaumPedersenFamily F.chaumPedersenEncoding :=
  ⟨F.chaumPedersenVerifyWordUnchecked, F.computableInPolyTime_chaumPedersenVerifyWordUnchecked,
    F.verifierRealizedBy_chaumPedersenVerifyWordUnchecked⟩

/-- **The fair-coin Chaum–Pedersen protocol has an efficient verifier.** -/
theorem efficientVerifier_chaumPedersenProb :
    EfficientVerifier F.chaumPedersenProbFamily F.chaumPedersenEncoding :=
  F.efficientVerifier_chaumPedersen

end Cslib.Crypto.PrimeOrderGroupFamily
