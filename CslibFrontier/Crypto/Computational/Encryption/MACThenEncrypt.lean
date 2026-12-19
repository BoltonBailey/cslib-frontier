/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# MAC-then-Encrypt Composition and Chosen-Ciphertext Counterexample

This module formalizes the generic **MAC-then-Encrypt** symmetric encryption construction
(`macThenEncrypt`), proves that it preserves `INDCPA` (`indcpa_macThenEncrypt`), and gives an
explicit counterexample showing that generic MAC-then-Encrypt does not achieve chosen-ciphertext
security (`INDCCA` or `OneTimeINDCCA`) or ciphertext integrity (`CiphertextIntegrity`), even when
the underlying cipher is `INDCPA`-secure and the MAC is `SUFCMA`-secure ([KatzLindell2020],
Section 5.2; [BonehShoup2023], Section 9.4.1).

1. **Generic MAC-then-Encrypt construction (`macThenEncrypt`) and `INDCPA` preservation**: given a
   symmetric cipher `E`, a MAC scheme `M` authenticating `n`-bit messages (`M.msgLen n = n`), and
   a polynomial-time length schedule `ptLen : ℕ → ℕ` such that every encoded `(msg, tag)` pair on
   an `n`-bit message has length `ptLen n`, `macThenEncrypt E M ptLen ...` generates keys at
   `(ptLen n, n)` and encrypts/decrypts the framed `(msg, tag)` pair under `E` at security
   parameter `ptLen n`, discharging decryption completeness directly from `E.decrypt_encrypt`.
   When `ptLen` is strictly monotone and `E` is `INDCPA`, `macThenEncrypt` is `INDCPA`
   (`indcpa_macThenEncrypt`).
2. **Malleable CPA-preserving cipher extension (`extendCipher`)**: appends `false` to every
   ciphertext on encryption and ignores the last bit (`ct.take (ct.length - 1)`) during
   decryption. We prove `extendCipher` preserves `INDCPA` (`INDCPA.extendCipher`) and
   `OneTimeINDCPA` (`OneTimeINDCPA.extendCipher`).
3. **Explicit CI/CCA attack and PRF instantiation (`macThenEncrypt_extendCipher_counterexample`,
   `prfMacThenEncryptExtend_counterexample`)**: replacing the trailing `false` bit of any ciphertext
   with `true` yields a distinct ciphertext with identical decryption under
   `macThenEncrypt E.extendCipher M ptLen ...`, breaking `OneTimeINDCCA` and `INDCCA` with exact
   advantage `1` for every `n ≥ 1` and `CiphertextIntegrity` with probability `1`. Combining with
   `indcpa_macThenEncrypt` and instantiating on `(prfCipher ...).extendCipher` + `prfMAC ...` gives
   a non-vacuous counterexample from any `PseudorandomFunction`.

## Main definitions

* `Cslib.Crypto.macThenEncrypt`: MAC-then-Encrypt symmetric cipher with plaintext-tag length
  schedule `ptLen`.
* `Cslib.Crypto.mteToCPAHandler`, `Cslib.Crypto.mteToCPAAdversary`: `INDCPA` reduction from
  `macThenEncrypt` at `n` to `E` at `ptLen n`.
* `Cslib.Crypto.SymmetricCipher.extendCipher`: trailing-bit malleable symmetric cipher extension.
* `Cslib.Crypto.SymmetricCipher.extendCPAAdversary`,
  `Cslib.Crypto.SymmetricCipher.extendOneTimeCPAAdversary`: CPA reductions to `E`.
* `Cslib.Crypto.macThenEncryptExtendCCAAdversary`: two-query CCA distinguisher against
  `macThenEncrypt E.extendCipher M ptLen ...`.
* `Cslib.Crypto.macThenEncryptExtendCIAdversary`: one-query CI adversary against
  `macThenEncrypt E.extendCipher M ptLen ...`.
* `Cslib.Crypto.prfMacThenEncryptExtend`: end-to-end PRF-backed counterexample cipher at
  `ptLen n = 3 * n + 1`.

## Main results

* `Cslib.Crypto.indcpa_macThenEncrypt`: `E.INDCPA` implies `INDCPA` for `macThenEncrypt` under a
  strictly monotone polynomial-time `ptLen`.
* `Cslib.Crypto.SymmetricCipher.INDCPA.extendCipher`,
  `Cslib.Crypto.SymmetricCipher.OneTimeINDCPA.extendCipher`: `extendCipher` preserves `INDCPA` and
  `OneTimeINDCPA`.
* `Cslib.Crypto.advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one`: the explicit CCA
  attacker achieves exact distinguishing advantage `1` against `macThenEncrypt E.extendCipher M`
  for all `n ≥ 1`.
* `Cslib.Crypto.not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.not_ciphertextIntegrity_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.not_oneTimeINDCCA_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.not_indcca_macThenEncrypt_extendCipher`: `macThenEncrypt E.extendCipher M` fails
  one-time/adaptive ciphertext integrity and CCA security.
* `Cslib.Crypto.macThenEncrypt_extendCipher_counterexample`,
  `Cslib.Crypto.PseudorandomFunction.prfMacThenEncryptExtend_counterexample`: joint separation
  theorems witnessing `E'.INDCPA`, `M.SUFCMA`, composed `INDCPA`, and all four negative bounds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 5.2 (MAC-then-Encrypt).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.4.1.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability ProbComp OracleComp BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- **MAC-then-Encrypt symmetric cipher**: signs `n`-bit messages under `km ← M.keyGen n` and
encrypts the framed pair `encProd encBits encBits (msg, tag)` under `ke ← E.keyGen (ptLen n)` at
security parameter `ptLen n`. Because `hpairLen` guarantees the framed `(msg, tag)` pair has length
`ptLen n`, decryption completeness follows directly from `E.decrypt_encrypt (ptLen n)`. Its
ciphertext space is `E`'s at parameter `ptLen n`. -/
@[expose]
noncomputable def macThenEncrypt (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n) : SymmetricCipher where
  keyGen n := do
    let ke ← E.keyGen (ptLen n)
    let km ← M.keyGen n
    return encProd encBits encBits (ke, km)
  encrypt n k msg := do
    let tag ← M.sign (dropDelimited k) msg
    E.encrypt (ptLen n) (undelimit k) (encProd encBits encBits (msg, tag))
  decrypt n k ct :=
    (E.decrypt (ptLen n) (undelimit k) ct).elim none fun p =>
      let msg := undelimit p
      let tag := dropDelimited p
      if (encProd encBits encBits (msg, tag) == p) && (msg.length == M.msgLen n) &&
          M.verify (dropDelimited k) msg tag then
        some msg
      else
        none
  ctSpace n := E.ctSpace (ptLen n)
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by
    rw [E.decrypt_eq_none_of_ctSpace_eq_false _ _ _ h]
    rfl
  keyGen_ppt := by
    have := E.keyGen_ppt
    have := M.keyGen_ppt
    realize_ppt
  encrypt_ppt := by
    have := E.encrypt_ppt
    have := M.sign_ppt
    realize_ppt
  decrypt_polyTime := by
    have := E.decrypt_polyTime
    have := M.msgLen_polyTime
    have := M.verify_polyTime
    have : ComputableInPolyTime
        (fun p : List Bool × List Bool => encProd encBits encBits p)
        (encProd encBits encBits) encBits := by realize_ppt
    realize_ppt
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    supp_cases hk with ⟨ke, hke, km, hkm, rfl⟩
    supp_cases hct [undelimit_encProd_encBits, dropDelimited_encProd_encBits] with
      ⟨tag, htag, hct2⟩
    have hdec : E.decrypt (ptLen n) ke ct = some (encProd encBits encBits (msg, tag)) :=
      E.decrypt_encrypt (ptLen n) ke hke (encProd encBits encBits (msg, tag))
        (hpairLen n km hkm msg hmsg tag htag) ct hct2
    have hmLen : msg.length = M.msgLen n := hmsg.trans (hmsgLen n).symm
    have hver : M.verify km msg tag = true := M.verify_sign n km hkm msg hmLen tag htag
    rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits, hdec]
    simp only [Option.elim_some]
    rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
    simp [hmLen, hver]

/-! ### IND-CPA Preservation for MAC-then-Encrypt -/

/-- Oracle handler used by `mteToCPAAdversary` to simulate the CPA oracle of `macThenEncrypt E M
ptLen` against `E`'s CPA oracle at parameter `ptLen n`. On valid `n`-bit message pairs
`(m0, m1)`, it signs both messages under `km` and forwards the pair of framed `(msg, tag)` pairs
to `E`'s CPA oracle, truncating the reply to `ctCap` bits. -/
@[expose]
noncomputable def mteToCPAHandler (M : MACScheme) (n ctCap : ℕ) (km : List Bool)
    (request : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let m0 := undelimit request.2
  let m1 := dropDelimited request.2
  if (m0.length == n) && (m1.length == n) then do
    let tag0 ← ProbOracleComp.sample (M.sign km m0)
    let tag1 ← ProbOracleComp.sample (M.sign km m1)
    let p0 := encProd encBits encBits (m0, tag0)
    let p1 := encProd encBits encBits (m1, tag1)
    List.take ctCap <$> ProbOracleComp.query ((), encProd encBits encBits (p0, p1))
  else
    pure []

/-- Reduction from `cpaGame` on `macThenEncrypt E M ptLen` (at security parameter `n`) to `cpaGame`
on `E` (at security parameter `m = ptLen n`): recovers `n := GeneratorReindex.parameter ptLen m`,
checks `ptLen n == m`, samples a MAC key `km ← M.keyGen n`, and interprets `adversary n []` via
`mteToCPAHandler`. -/
@[expose]
noncomputable def mteToCPAAdversary (M : MACScheme) (ptLen ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun m _ =>
    let n := GeneratorReindex.parameter ptLen m
    if ptLen n == m then do
      let km ← ProbOracleComp.sample (M.keyGen n)
      OracleComp.interpret
        (OracleComp.sumHandler (fun u => ProbOracleComp.sample (ProbComp.unifFin u))
          (mteToCPAHandler M n (ctBound m) km))
        (adversary n [])
    else
      pure false

/-- `mteToCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_mteToCPAAdversary (M : MACScheme) (ptLen ctBound : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hctBoundPoly : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (mteToCPAAdversary M ptLen ctBound adversary) := by
  have := M.keyGen_ppt
  have := M.sign_ppt
  have _ : ComputableInPolyTime (GeneratorReindex.parameter ptLen) encUnary encUnary :=
    GeneratorReindex.isPolyTime_parameter hptLenPoly .id'
  realize_oracle_ppt [mteToCPAAdversary, mteToCPAHandler]

/-- When `ptLen` is strictly monotone and `ctBound (ptLen n)` bounds all ciphertexts produced by
`E.encrypt (ptLen n)` on `ptLen n`-bit plaintexts under supported keys, `E.cpaGame` running
`mteToCPAAdversary` at security parameter `ptLen n` has the exact same output distribution as
`(macThenEncrypt E M ptLen ...).cpaGame` running `adversary` at `n`. -/
theorem eval_cpaGame_mteToCPAAdversary (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE (ptLen n) (ctBound (ptLen n))) :
    ProbComp.eval (E.cpaGame (mteToCPAAdversary M ptLen ctBound adversary) bit (ptLen n)) =
      ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adversary bit n) := by
  simp only [SymmetricCipher.cpaGame, symmetricCPAGameOn, mteToCPAAdversary,
    GeneratorReindex.parameter_apply_of_strictMono hmono n, beq_self_eq_true, ↓reduceIte,
    runWith_norm, pmf_norm]
  have hkeyGen : ProbComp.eval
      ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).keyGen n) =
      (ProbComp.eval (E.keyGen (ptLen n))).bind (fun ke =>
        (ProbComp.eval (M.keyGen n)).bind (fun km =>
          PMF.pure (encProd encBits encBits (ke, km)))) := by
    simp only [macThenEncrypt, pmf_norm]
  rw [hkeyGen]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ke hke => ?_
  refine PMF.bind_congr_on_support _ _ _ fun km hkm => ?_
  congr 2
  funext ⟨⟨⟩, req⟩
  simp only [mteToCPAHandler, symmetricCPAReplyOn]
  by_cases hcond : ((undelimit req).length == n && (dropDelimited req).length == n) = true
  · simp only [hcond, ↓reduceIte, runWith_norm, pmf_norm]
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hm0, hm1⟩
    dsimp only [macThenEncrypt]
    rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
    simp only [pmf_norm]
    have htagstep (tag0 : List Bool)
        (htag0 : tag0 ∈ (ProbComp.eval (M.sign km (undelimit req))).support)
        (tag1 : List Bool)
        (htag1 : tag1 ∈ (ProbComp.eval (M.sign km (dropDelimited req))).support) :
        ((undelimit (encProd encBits encBits
            (encProd encBits encBits (undelimit req, tag0),
             encProd encBits encBits (dropDelimited req, tag1)))).length == ptLen n &&
          (dropDelimited (encProd encBits encBits
            (encProd encBits encBits (undelimit req, tag0),
             encProd encBits encBits (dropDelimited req, tag1)))).length == ptLen n) = true := by
      rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits,
        hpairLen n km hkm (undelimit req) hm0 tag0 htag0,
        hpairLen n km hkm (dropDelimited req) hm1 tag1 htag1]
      simp
    cases bit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine PMF.bind_congr_on_support _ _ _ fun tag0 htag0 => ?_
      trans (ProbComp.eval (M.sign km (dropDelimited req))).bind fun _ =>
        ProbComp.eval (E.encrypt (ptLen n) ke (encProd encBits encBits (undelimit req, tag0)))
      · refine PMF.bind_congr_on_support _ _ _ fun tag1 htag1 => ?_
        rw [htagstep tag0 htag0 tag1 htag1]
        simp only [↓reduceIte, undelimit_encProd_encBits]
        refine (PMF.map_congr_on_support _ _ id fun ct hct => ?_).trans (PMF.map_id _)
        exact List.take_of_length_le
          (hctBound ke hke _ (hpairLen n km hkm _ hm0 tag0 htag0) ct hct)
      · exact PMF.bind_const _ _
    | true =>
      simp only [↓reduceIte]
      trans (ProbComp.eval (M.sign km (undelimit req))).bind fun _ =>
        (ProbComp.eval (M.sign km (dropDelimited req))).bind fun tag1 =>
          ProbComp.eval (E.encrypt (ptLen n) ke (encProd encBits encBits (dropDelimited req, tag1)))
      · refine PMF.bind_congr_on_support _ _ _ fun tag0 htag0 => ?_
        refine PMF.bind_congr_on_support _ _ _ fun tag1 htag1 => ?_
        rw [htagstep tag0 htag0 tag1 htag1]
        simp only [↓reduceIte, dropDelimited_encProd_encBits]
        refine (PMF.map_congr_on_support _ _ id fun ct hct => ?_).trans (PMF.map_id _)
        exact List.take_of_length_le
          (hctBound ke hke _ (hpairLen n km hkm _ hm1 tag1 htag1) ct hct)
      · exact PMF.bind_const _ _
  · have hcondF : ((undelimit req).length == n && (dropDelimited req).length == n) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- **IND-CPA security preserves under MAC-then-Encrypt**: when `ptLen` is strictly monotone and
computable in polynomial time, every encoded `(msg, tag)` pair on an `n`-bit message has length
`ptLen n`, and `E` is `INDCPA`-secure, then `macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen`
is `INDCPA`-secure. -/
theorem indcpa_macThenEncrypt (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (hcpa : E.INDCPA) :
    (macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).INDCPA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hred := hcpa (mteToCPAAdversary M ptLen ctBound adversary)
    (isOraclePPT_mteToCPAAdversary M ptLen ctBound hptLenPoly hctBoundPoly hadversary)
  have hcomp : Negligible (fun n => Game.advantage
      (ProbComp.eval (E.cpaGame (mteToCPAAdversary M ptLen ctBound adversary) false (ptLen n)))
      (ProbComp.eval (E.cpaGame (mteToCPAAdversary M ptLen ctBound adversary) true (ptLen n)))) :=
    hred.comp_polynomiallyLowerBounded (.mono_of_le .id hmono.id_le)
  refine hcomp.congr fun n => ?_
  dsimp only
  rw [eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound
      adversary false n (hctBound (ptLen n)),
    eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound
      adversary true n (hctBound (ptLen n))]

namespace SymmetricCipher

/-- Trailing-bit malleable extension of `E`: appends `false` to every ciphertext on encryption and
ignores the final bit (`ct.take (ct.length - 1)`) during decryption. Its ciphertext space is the
nonempty words whose prefix without the final bit lies in `E.ctSpace`. -/
@[expose]
noncomputable def extendCipher (E : SymmetricCipher) : SymmetricCipher where
  keyGen := E.keyGen
  encrypt n k msg := do
    let c ← E.encrypt n k msg
    return c ++ [false]
  decrypt n k ct :=
    if ct.length == 0 then none else E.decrypt n k (ct.take (ct.length - 1))
  ctSpace n ct := !(ct.length == 0) && E.ctSpace n (ct.take (ct.length - 1))
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by
    split_ifs with hlen
    · rfl
    · exact E.decrypt_eq_none_of_ctSpace_eq_false n k _ (by simpa [hlen] using h)
  keyGen_ppt := E.keyGen_ppt
  encrypt_ppt := by have := E.encrypt_ppt; realize_ppt
  decrypt_polyTime := by have := E.decrypt_polyTime; realize_ppt
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    supp_cases hct with ⟨c, hc, rfl⟩
    have hdec : E.decrypt n k c = some msg := E.decrypt_encrypt n k hk msg hmsg c hc
    have ht : (c ++ [false]).length = c.length + 1 := by simp
    have heq : (c ++ [false]).take ((c ++ [false]).length - 1) = c := by
      rw [ht, Nat.add_sub_cancel]
      exact List.take_left
    rw [heq]
    simp [ht, hdec]

/-- Oracle handler used by `extendCPAAdversary` to answer `E.extendCipher` CPA queries using
`E`'s CPA oracle, truncating each response to `ctBound` bits and appending `false`. -/
@[expose]
def extendCPAHandler (n ctBound : ℕ) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  let m0 := undelimit request.2
  let m1 := dropDelimited request.2
  if (m0.length == n) && (m1.length == n) then
    (· ++ [false]) <$> (List.take ctBound <$> ProbOracleComp.query ((), request.2))
  else
    pure []

/-- Reduction from `cpaGame` on `E.extendCipher` to `cpaGame` on `E`: appends `false` to every
valid ciphertext returned by `E`'s CPA oracle. -/
@[expose]
noncomputable def extendCPAAdversary (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => OracleComp.interpret
    (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
      (extendCPAHandler n (ctBound n)))
    (adversary n [])

/-- `extendCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_extendCPAAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (extendCPAAdversary ctBound adversary) := by
  realize_oracle_ppt [extendCPAAdversary, extendCPAHandler]

/-- When `ctBound n` bounds `E` ciphertexts on `n`-bit plaintexts, `E.cpaGame` running
`extendCPAAdversary ctBound adversary` has the exact same distribution as `E.extendCipher.cpaGame`
running `adversary`. -/
theorem eval_cpaGame_extendCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaGame (extendCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.extendCipher.cpaGame adversary bit n) := by
  simp only [cpaGame, symmetricCPAGameOn, extendCPAAdversary, runWith_norm, pmf_norm]
  apply PMF.bind_congr_on_support
  intro k hk
  congr 2
  funext ⟨⟨⟩, req⟩
  simp only [extendCPAHandler, symmetricCPAReplyOn]
  by_cases hcond : ((undelimit req).length == n && (dropDelimited req).length == n) = true
  · simp only [hcond, ↓reduceIte, extendCipher, runWith_norm, pmf_norm]
    rw [← PMF.bind_pure_comp]
    apply PMF.bind_congr_on_support
    intro c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hmbLen : (if bit then dropDelimited req else undelimit req).length = n := by
      cases bit <;> simp [hcond]
    simp only [Function.comp_apply, List.take_of_length_le (hctBound k hk _ hmbLen c hc)]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- Appending and ignoring a constant trailing bit preserves `INDCPA`. -/
theorem INDCPA.extendCipher {E : SymmetricCipher} (h : E.INDCPA) :
    E.extendCipher.INDCPA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hneg := h (extendCPAAdversary ctBound adversary)
    (isOraclePPT_extendCPAAdversary hctBoundPoly hadversary)
  refine hneg.congr fun n => ?_
  dsimp only
  rw [eval_cpaGame_extendCPAAdversary E ctBound adversary false n (hctBound n),
    eval_cpaGame_extendCPAAdversary E ctBound adversary true n (hctBound n)]

/-- Stateful oracle handler used by `extendOneTimeCPAAdversary` to answer at most one
`E.extendCipher` CPA query using `E`'s one-time CPA oracle. -/
@[expose]
noncomputable def extendOneTimeCPAHandler (n ctBound : ℕ) (request : Unit × List Bool) :
    StateT Bool (FunctionOracleComp Unit) (List Bool) :=
  fun alreadyQueried =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if !alreadyQueried && (m0.length == n) && (m1.length == n) then
      (fun ct => (ct ++ [false], true)) <$>
        (List.take ctBound <$> ProbOracleComp.query ((), request.2))
    else
      pure ([], alreadyQueried)

/-- Reduction from `cpaOneTimeGame` on `E.extendCipher` to `cpaOneTimeGame` on `E`. -/
@[expose]
noncomputable def extendOneTimeCPAAdversary (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (extendOneTimeCPAHandler n (ctBound n)))
      (adversary n [])).run false
    return out.1

/-- `extendOneTimeCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_extendOneTimeCPAAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (extendOneTimeCPAAdversary ctBound adversary) := by
  unfold extendOneTimeCPAAdversary extendOneTimeCPAHandler
  simpa only [Bool.and_assoc] using isOraclePPT_oneTimeFilter
    (accept := fun n req => (undelimit req).length == n && (dropDelimited req).length == n)
    (post := (· ++ [false])) (by fun_prop) hctBound (by fun_prop) hadversary

/-- Equivalence between `E.cpaOneTimeGame` running `extendOneTimeCPAAdversary` and
`E.extendCipher.cpaOneTimeGame` running `adversary`. -/
theorem eval_cpaOneTimeGame_extendOneTimeCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaOneTimeGame (extendOneTimeCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.extendCipher.cpaOneTimeGame adversary bit n) := by
  simp only [cpaOneTimeGame, extendOneTimeCPAAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure]
  apply PMF.bind_congr_on_support
  intro k hk
  simp only [ProbOracleComp.eval_run_interpret_eq_runWith]
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
  rw [ProbOracleComp.runWith_run_interpret_map (extendOneTimeCPAHandler n (ctBound n))
    (fun q s => ProbComp.eval (E.oneTimeCPAEncryptionOracle n k bit q s))
    (fun request alreadyQueried =>
      ProbComp.eval ((SymmetricCipher.extendCipher E).oneTimeCPAEncryptionOracle
        n k bit request alreadyQueried))
    (fun alreadyQueried => alreadyQueried) (fun alreadyQueried => alreadyQueried)
    (fun request alreadyQueried => by
      change (ProbComp.eval ((SymmetricCipher.extendCipher E).oneTimeCPAEncryptionOracle
          n k bit request alreadyQueried)).map (fun x => (x.1, x.2, x.2)) =
        (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (E.oneTimeCPAEncryptionOracle n k bit q s))
            (extendOneTimeCPAHandler n (ctBound n) request alreadyQueried) alreadyQueried).map
          (fun result => (result.1.1, result.1.2, result.2))
      simp only [oneTimeCPAEncryptionOracle, extendOneTimeCPAHandler, extendCipher]
      by_cases hcond : (!alreadyQueried && ((undelimit request.2).length == n) &&
          ((dropDelimited request.2).length == n)) = true
      · simp only [hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, Functor.map_map,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq,
          PMF.bind_bind, PMF.pure_bind]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hmbLen :
            (if bit then dropDelimited request.2 else undelimit request.2).length = n := by
          cases bit <;> simp [hcond]
        apply PMF.bind_congr_on_support
        intro c hc
        rw [List.take_of_length_le (hctBound k hk _ hmbLen c hc)]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
          ProbOracleComp.runWith_pure, PMF.pure_map])
    (adversary n []) false]
  simp only [PMF.bind_map, Function.comp_def]

/-- Appending and ignoring a constant trailing bit preserves `OneTimeINDCPA`. -/
theorem OneTimeINDCPA.extendCipher {E : SymmetricCipher} (h : E.OneTimeINDCPA) :
    E.extendCipher.OneTimeINDCPA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hneg := h (extendOneTimeCPAAdversary ctBound adversary)
    (isOraclePPT_extendOneTimeCPAAdversary hctBoundPoly hadversary)
  refine hneg.congr fun n => ?_
  dsimp only
  rw [eval_cpaOneTimeGame_extendOneTimeCPAAdversary E ctBound adversary false n (hctBound n),
    eval_cpaOneTimeGame_extendOneTimeCPAAdversary E ctBound adversary true n (hctBound n)]

end SymmetricCipher

/-! ### Explicit CI and CCA Attacks on `macThenEncrypt E.extendCipher M ptLen ...` -/

private theorem append_true_ne_append_false (c : List Bool) : c ++ [true] ≠ c ++ [false] := by
  intro h
  have hlast := congrArg List.getLast? h
  simp at hlast

private theorem decrypt_macThenEncrypt_extendCipher_append_true
    (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (n : ℕ) {ke km msg tag c : List Bool}
    (hke : ke ∈ (ProbComp.eval (E.keyGen (ptLen n))).support)
    (hkm : km ∈ (ProbComp.eval (M.keyGen n)).support)
    (hmsg : msg.length = n)
    (htag : tag ∈ (ProbComp.eval (M.sign km msg)).support)
    (hc : c ∈ (ProbComp.eval (E.encrypt (ptLen n) ke
      (encProd encBits encBits (msg, tag)))).support) :
    (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).decrypt n
      (encProd encBits encBits (ke, km)) (c ++ [true]) = some msg := by
  have hdecE : E.decrypt (ptLen n) ke c = some (encProd encBits encBits (msg, tag)) :=
    E.decrypt_encrypt (ptLen n) ke hke _ (hpairLen n km hkm msg hmsg tag htag) c hc
  have ht : (c ++ [true]).length = c.length + 1 := by simp
  have heq : (c ++ [true]).take ((c ++ [true]).length - 1) = c := by
    rw [ht, Nat.add_sub_cancel]
    exact List.take_left
  have hdecExt : E.extendCipher.decrypt (ptLen n) ke (c ++ [true]) =
      some (encProd encBits encBits (msg, tag)) := by
    simp [SymmetricCipher.extendCipher, ht, hdecE]
  have hmLen : msg.length = M.msgLen n := hmsg.trans (hmsgLen n).symm
  have hver : M.verify km msg tag = true := M.verify_sign n km hkm msg hmLen tag htag
  simp only [macThenEncrypt]
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits, hdecExt]
  simp only [Option.elim_some]
  rw [undelimit_encProd_encBits, dropDelimited_encProd_encBits]
  simp [hmLen, hver]

private theorem malleate_macThenEncrypt_extendCipher_ciphertext
    (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (n : ℕ) {k msg ct : List Bool}
    (hk : k ∈ (ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).keyGen n)).support)
    (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).encrypt n k msg)).support) :
    (ct.take (ct.length - 1) ++ [true]) ≠ ct ∧
    (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).decrypt n
      k (ct.take (ct.length - 1) ++ [true]) = some msg := by
  supp_cases hk [macThenEncrypt, SymmetricCipher.extendCipher] with ⟨ke, hke, km, hkm, rfl⟩
  supp_cases hct [macThenEncrypt, SymmetricCipher.extendCipher,
    dropDelimited_encProd_encBits, undelimit_encProd_encBits] with ⟨tag, htag, c, hc, rfl⟩
  have ht : (c ++ [false]).length = c.length + 1 := by simp
  have htake : (c ++ [false]).take ((c ++ [false]).length - 1) = c := by
    rw [ht, Nat.add_sub_cancel]
    exact List.take_left
  refine ⟨?_, ?_⟩
  · rw [htake]
    exact append_true_ne_append_false c
  · rw [htake]
    exact decrypt_macThenEncrypt_extendCipher_append_true E M ptLen hptLenPoly hmsgLen hpairLen n
      hke hkm hmsg htag hc

/-- Replacing the last bit of a word by `true`, on the second component, is polynomial-time. -/
private theorem computableInPolyTime_flipLastBit :
    ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (p.2.length - 1) ++ [true])
      (encProd encUnary encBits) encBits := by
  polytime

/-- One-query ciphertext-integrity adversary against `macThenEncrypt E.extendCipher M ptLen ...`:
encrypts `0^n` and flips the trailing `false` bit of the ciphertext to `true`. -/
@[expose]
def macThenEncryptExtendCIAdversary (ctBound : ℕ → ℕ) : CIAdversary :=
  SymmetricCipher.maulCIAdversary (fun _ ct => ct.take (ct.length - 1) ++ [true]) false ctBound

/-- `macThenEncryptExtendCIAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_macThenEncryptExtendCIAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPT encBits (macThenEncryptExtendCIAdversary ctBound) :=
  SymmetricCipher.isOraclePPT_maulCIAdversary computableInPolyTime_flipLastBit false hctBound

/-- `macThenEncryptExtendCIAdversary` succeeds with probability `1` in `ciOneTimeGame` against
`macThenEncrypt E.extendCipher M ptLen ...`. -/
theorem eval_ciOneTimeGame_macThenEncrypt_extendCipher (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).ciOneTimeGame
      (macThenEncryptExtendCIAdversary ctBound) n) = PMF.pure true :=
  SymmetricCipher.eval_ciOneTimeGame_maulCIAdversary _ false ctBound n hctBound fun _ hk _ hct =>
    (malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly hmsgLen hpairLen n hk
      List.length_replicate hct).imp_right fun h => by rw [h]; rfl

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `OneTimeCiphertextIntegrity` for every
cipher `E` and MAC `M` satisfying `hmsgLen` and `hpairLen`. -/
theorem not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher (E : SymmetricCipher)
    (M : MACScheme) (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n) :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).OneTimeCiphertextIntegrity :=
  SymmetricCipher.not_oneTimeCiphertextIntegrity_of_maul _
    (maul := fun _ ct => ct.take (ct.length - 1) ++ [true]) computableInPolyTime_flipLastBit false 0
    fun n _ _ hk _ hct =>
      (malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly hmsgLen hpairLen n hk
        List.length_replicate hct).imp_right fun h => by rw [h]; rfl

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `CiphertextIntegrity` for every cipher `E`
and MAC `M` satisfying `hmsgLen` and `hpairLen`. -/
theorem not_ciphertextIntegrity_macThenEncrypt_extendCipher (E : SymmetricCipher)
    (M : MACScheme) (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n) :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).CiphertextIntegrity :=
  fun hci => not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher E M ptLen hptLenPoly
    hmsgLen hpairLen hci.oneTimeCiphertextIntegrity

/-- Two-query chosen-ciphertext distinguisher against `macThenEncrypt E.extendCipher M ptLen ...`:
queries the challenge encryption oracle on `(0^n, 1^n)`, flips the trailing `false` bit of the
returned ciphertext `ct` to `true`, queries the decryption oracle on the distinct ciphertext `ct'`,
and outputs `true` iff the plaintext equals `1^n`. -/
@[expose]
def macThenEncryptExtendCCAAdversary (ctBound : ℕ → ℕ) : CCAAdversary :=
  SymmetricCipher.maulCCAAdversary (fun _ ct => ct.take (ct.length - 1) ++ [true]) true ctBound

/-- `macThenEncryptExtendCCAAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_macThenEncryptExtendCCAAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPT encBool (macThenEncryptExtendCCAAdversary ctBound) :=
  SymmetricCipher.isOraclePPT_maulCCAAdversary computableInPolyTime_flipLastBit true hctBound

/-- In `ccaOneTimeGame` against `macThenEncrypt E.extendCipher M ptLen ...`,
`macThenEncryptExtendCCAAdversary` outputs `bit` with probability `1` whenever `bit = true` or
`1 ≤ n`. -/
theorem eval_ccaOneTimeGame_macThenEncrypt_extendCipher (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) (bit : Bool) {n : ℕ} (hn : bit = true ∨ 1 ≤ n)
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).ccaOneTimeGame
      (macThenEncryptExtendCCAAdversary ctBound) bit n) = PMF.pure bit :=
  SymmetricCipher.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure _ true bit ctBound hn hctBound
    fun _ hk _ hct => malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly hmsgLen
      hpairLen n hk List.length_replicate hct

/-- `macThenEncryptExtendCCAAdversary` achieves exact one-time CCA advantage `1` against
`macThenEncrypt E.extendCipher M ptLen ...` for every `n ≥ 1`. -/
theorem advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one (E : SymmetricCipher)
    (M : MACScheme) (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (ctBound : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n)) :
    Game.advantage
      (ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).ccaOneTimeGame
        (macThenEncryptExtendCCAAdversary ctBound) false n))
      (ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).ccaOneTimeGame
        (macThenEncryptExtendCCAAdversary ctBound) true n)) = 1 := by
  rw [eval_ccaOneTimeGame_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen
      ctBound false (Or.inr hn) hctBound,
    eval_ccaOneTimeGame_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen
      ctBound true (Or.inl rfl) hctBound]
  simp [Game.advantage, Game.succProbability]

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `OneTimeINDCCA` for every cipher `E` and
MAC `M` satisfying `hmsgLen` and `hpairLen`. -/
theorem not_oneTimeINDCCA_macThenEncrypt_extendCipher (E : SymmetricCipher)
    (M : MACScheme) (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n) :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).OneTimeINDCCA :=
  SymmetricCipher.not_oneTimeINDCCA_of_maul _
    (maul := fun _ ct => ct.take (ct.length - 1) ++ [true]) computableInPolyTime_flipLastBit true 0
    fun n _ _ _ hk _ hct => malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly
      hmsgLen hpairLen n hk List.length_replicate hct

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `INDCCA` for every cipher `E` and MAC `M`
satisfying `hmsgLen` and `hpairLen`. -/
theorem not_indcca_macThenEncrypt_extendCipher (E : SymmetricCipher)
    (M : MACScheme) (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n) :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).INDCCA :=
  fun hcca => not_oneTimeINDCCA_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen
    hcca.oneTimeINDCCA

/-! ### Combined Separation Theorem and PRF Instantiation -/

/-- **Generic MAC-then-Encrypt CCA/CI counterexample theorem**: given any `INDCPA`-secure cipher
`E`, any `SUFCMA`-secure MAC `M` on `n`-bit messages, and a strictly monotone polynomial-time
plaintext-tag length schedule `ptLen`, the trailing-bit malleable extension `E.extendCipher` remains
`INDCPA`, `macThenEncrypt E.extendCipher M ptLen ...` remains `INDCPA`, yet fails
`OneTimeCiphertextIntegrity`, `CiphertextIntegrity`, `OneTimeINDCCA`, and `INDCCA`. -/
theorem macThenEncrypt_extendCipher_counterexample (E : SymmetricCipher) (M : MACScheme)
    (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
    (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = ptLen n)
    (hcpa : E.INDCPA) (hsuf : M.SUFCMA) :
    E.extendCipher.INDCPA ∧ M.SUFCMA ∧
      (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).INDCPA ∧
      ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
          hpairLen).OneTimeCiphertextIntegrity ∧
      ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
          hpairLen).CiphertextIntegrity ∧
      ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).OneTimeINDCCA ∧
      ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).INDCCA :=
  ⟨hcpa.extendCipher, hsuf,
    indcpa_macThenEncrypt E.extendCipher M ptLen hptLenPoly hmono hmsgLen hpairLen
      hcpa.extendCipher,
    not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen
      hpairLen,
    not_ciphertextIntegrity_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen,
    not_oneTimeINDCCA_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen,
    not_indcca_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen⟩

/-- On an `n`-bit message under a supported key, every encoded `(msg, tag)` pair produced by
`prfMAC family hpoly` has exact length `3 * n + 1`. -/
theorem prfMAC_pair_length
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    ∀ n km, km ∈ (ProbComp.eval ((prfMAC family hpoly).keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval ((prfMAC family hpoly).sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = 3 * n + 1 := by
  intro n km hkm msg hmsg tag htag
  dsimp only [prfMAC, prfMACOver, id] at hkm htag
  rw [BitString.eval_sampleList] at hkm
  have hkmLen : km.length = n := BitString.length_of_mem_support_uniformList hkm
  supp_cases htag
  have htagLen : (prfOracle family km.length km msg).length = n := by
    simp only [prfOracle, hmsg, hkmLen, ↓reduceIte]
    rw [hlen km msg (by rw [hmsg, hkmLen]), hkmLen]
  enc_len [hmsg, htagLen]

/-- Concrete MAC-then-Encrypt counterexample cipher instantiated on
`(prfCipher family).extendCipher` and `prfMAC family` with plaintext-tag length schedule
`ptLen n := 3 * n + 1`. -/
@[expose]
noncomputable def prfMacThenEncryptExtend
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    SymmetricCipher :=
  macThenEncrypt (prfCipher family hpoly hlen).extendCipher (prfMAC family hpoly)
    (fun n => 3 * n + 1) (by fun_prop) (fun _ => rfl) (prfMAC_pair_length family hpoly hlen)

/-- **Non-vacuous end-to-end MAC-then-Encrypt counterexample from any `PseudorandomFunction`**:
for every uniform `PseudorandomFunction family`, `(prfCipher ...).extendCipher` is `INDCPA`,
`prfMAC ...` is `SUFCMA`, `prfMacThenEncryptExtend` is `INDCPA`, and `prfMacThenEncryptExtend`
fails `OneTimeCiphertextIntegrity`, `CiphertextIntegrity`, `OneTimeINDCCA`, and `INDCCA`. -/
theorem PseudorandomFunction.prfMacThenEncryptExtend_counterexample
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfCipher family hprf.polyTime hprf.length_eq).extendCipher.INDCPA ∧
      (prfMAC family hprf.polyTime).SUFCMA ∧
      (prfMacThenEncryptExtend family hprf.polyTime hprf.length_eq).INDCPA ∧
      ¬ (prfMacThenEncryptExtend family hprf.polyTime hprf.length_eq).OneTimeCiphertextIntegrity ∧
      ¬ (prfMacThenEncryptExtend family hprf.polyTime hprf.length_eq).CiphertextIntegrity ∧
      ¬ (prfMacThenEncryptExtend family hprf.polyTime hprf.length_eq).OneTimeINDCCA ∧
      ¬ (prfMacThenEncryptExtend family hprf.polyTime hprf.length_eq).INDCCA :=
  macThenEncrypt_extendCipher_counterexample
    (prfCipher family hprf.polyTime hprf.length_eq)
    (prfMAC family hprf.polyTime)
    (fun n => 3 * n + 1) (by fun_prop) (fun _ _ h => by dsimp only; omega) (fun _ => rfl)
    (prfMAC_pair_length family hprf.polyTime hprf.length_eq)
    hprf.indcpa_prfCipher hprf.sufCma_prfMAC

/-- **`mteToCPAAdversary` preserves query budgets (`q → q`):** simulating an `n`-bit-message CPA
adversary against `macThenEncrypt E M ptLen` at `m` makes at most `q` oracle queries whenever
`ptLen (GeneratorReindex.parameter ptLen m) = m` implies
`adv (GeneratorReindex.parameter ptLen m) []` makes at most `q` queries. -/
theorem isQueryBounded_mteToCPAAdversary (M : MACScheme) (ptLen ctBound : ℕ → ℕ)
    (adv : OracleDistinguisher) (q m : ℕ) (x : List Bool)
    (hq : ptLen (GeneratorReindex.parameter ptLen m) = m →
      ProbOracleComp.IsQueryBounded (adv (GeneratorReindex.parameter ptLen m) []) q) :
    ProbOracleComp.IsQueryBounded (mteToCPAAdversary M ptLen ctBound adv m x) q := by
  unfold mteToCPAAdversary
  dsimp only
  split_ifs with hmatch
  · refine ProbOracleComp.isCostBounded_sample_bind fun km => ?_
    rw [← OracleComp.substitute_eq_interpret]
    refine (hq (beq_iff_eq.mp hmatch)).simulate fun req => ?_
    dsimp only [mteToCPAHandler]
    split_ifs
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact OracleComp.IsCostBounded.pure _ 1
  · exact OracleComp.IsCostBounded.pure _ q

/-- `macThenEncryptExtendCIAdversary` issues at most `1` encryption-oracle query. -/
theorem isQueryBounded_macThenEncryptExtendCIAdversary
    (ctBound : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    ProbOracleComp.IsQueryBounded (macThenEncryptExtendCIAdversary ctBound n x) 1 :=
  SymmetricCipher.isQueryBounded_maulCIAdversary _ false ctBound n x

/-- `macThenEncryptExtendCCAAdversary` issues at most `2` oracle queries (`1` challenge encryption
and `1` decryption). -/
theorem isQueryBounded_macThenEncryptExtendCCAAdversary
    (ctBound : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    ProbOracleComp.IsQueryBounded (macThenEncryptExtendCCAAdversary ctBound n x) 2 :=
  SymmetricCipher.isQueryBounded_maulCCAAdversary _ true ctBound n x

end Cslib.Crypto
