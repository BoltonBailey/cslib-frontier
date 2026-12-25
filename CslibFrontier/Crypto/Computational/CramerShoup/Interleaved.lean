/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CramerShoup
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved

/-!
# Interleaved multi-challenge CCA security of Cramer–Shoup

Multiplicative Cramer–Shoup is secure in the fully adaptive interleaved-query multi-challenge CCA
game ([Boneh and Shoup, Section 12.1, Attack Game 12.1][BonehShoup2023]). The proof composes its
single-challenge 1CCA security, `DDH.indcca2On_cramerShoup` ([BonehShoup2023], Theorem 12.9), with
the generic hybrid reduction `Encryption.INDCCA2On.indcca2InterleavedOn` ([BonehShoup2023],
Theorem 12.1).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcca2InterleavedOn_cramerShoup`: Multiplicative
  Cramer–Shoup, with its hash key drawn at key generation, satisfies
  `Encryption.INDCCA2InterleavedOn` under DDH and collision resistance of the keyed hash on its
  well-formed inputs.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Theorem 12.1, printed
  pp. 467–469), Section 12.5 (Theorem 12.9, printed pp. 489–493) and Exercise 12.27 (printed
  pp. 521–522).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

/-- **Multiplicative Cramer–Shoup is CCA secure** ([BonehShoup2023], Exercise 12.27, printed
pp. 521–522, in the fully adaptive multi-challenge Attack Game 12.1, printed p. 467, proved by the
method of Theorem 12.9, printed pp. 489–493, and Theorem 12.1, printed p. 468) under DDH and
collision resistance of $H'$ on its well-formed inputs $\mathbb{G}^3 \times \mathcal{D}$, here with
$\mathcal{D} = \{[]\}$. Under the hypotheses of `DDH.indcca2On_cramerShoup`, the probabilistic
polynomial-time scheme
`(cramerShoupKeyGenProb d keyLen, cramerShoupEncryptProb H d, cramerShoupDecryptOpt H isElem d)`
satisfies the fully adaptive interleaved-query multi-challenge `Encryption.INDCCA2InterleavedOn`
notion with respect to `cramerShoupValid isElem d`. Key generation draws a uniform
`keyLen n`-bit hash key and publishes it in the public key, and the hash assumption is collision
resistance of `(p, x) ↦ (ofBits (H (p, x)) : ZMod (F.order p.1))` under the keyed setup drawing a
uniform `keyLen n`-bit key paired with `d n` on the words that `isCramerShoupHashInput false`
accepts. As in `DDH.indcca2On_cramerShoup`, the scheme is the library's hardened variant (nonzero
`a`, projected public keys, and `b`, `[]` on malformed or degenerate public keys, and non-identity
`v`, `w` and `skBits` checks in decryption); see "Hardened non-degenerate sampling and
non-identity validation" in `CslibFrontier.Crypto.Computational.CramerShoup`. -/
theorem DDH.indcca2InterleavedOn_cramerShoup
    {F : PrimeOrderGroupFamily}
    {H : (F.Desc × List Bool) × List Bool → List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {d : ℕ → F.Desc} {keyLen : ℕ → ℕ}
    (hH : ComputableInPolyTime H (encProd F.withKey.encDesc encBits) encBits)
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hCR : CollisionResistantForOn (encProd F.encDesc encBits)
      (fun n => (ProbComp.eval (BitString.sampleList (keyLen n))).map fun hk => (d n, hk))
      (fun (p : F.Desc × List Bool) x => (ofBits (H (p, x)) : ZMod (F.order p.1)))
      (fun _ p => F.isCramerShoupHashInput false isElem p.1))
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, m n ≤ F.order (d n))
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    INDCCA2InterleavedOn (F.cramerShoupValid isElem d) encBits encBits
      (F.cramerShoupKeyGenProb d keyLen) (F.cramerShoupEncryptProb H d)
      (F.cramerShoupDecryptOpt H isElem d) :=
  (hDDH.indcca2On_cramerShoup hH hisElem hd hkeyLen hmem hCR hm0 hm hinv).indcca2InterleavedOn
    (F.computableInPolyTime_cramerShoupValid hisElem hd)
    (F.isPPTOn_cramerShoupKeyGenProb hd hkeyLen)
    (F.isPPTOn_cramerShoupEncryptProb hH hd)
    (F.computableInPolyTime_cramerShoupDecryptOpt hH hisElem hd)

end Cslib.Crypto.PrimeOrderGroupFamily
