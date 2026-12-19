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
import CslibFrontier.Crypto.Computational.Encryption.Init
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

Generic **MAC-then-Encrypt** (`macThenEncrypt`), `INDCPA` preservation (`indcpa_macThenEncrypt`),
and an explicit counterexample (`extendCipher`, `macThenEncrypt_extendCipher_counterexample`,
`prfMacThenEncryptExtend_counterexample`) showing that generic MAC-then-Encrypt fails `INDCCA`,
`OneTimeINDCCA`, and `CiphertextIntegrity` even when `E` is `INDCPA` and `M` is `SUFCMA`
([KatzLindell2020], Section 5.2; [BonehShoup2023], Section 9.4.1).

## Main definitions

* `Cslib.Crypto.macThenEncrypt`, `Cslib.Crypto.mteToCPAHandler`, `Cslib.Crypto.mteToCPAAdversary`:
  MAC-then-Encrypt cipher and `INDCPA` reduction.
* `Cslib.Crypto.SymmetricCipher.extendCipher`, `Cslib.Crypto.SymmetricCipher.extendCPAAdversary`,
  `Cslib.Crypto.SymmetricCipher.extendOneTimeCPAAdversary`: trailing-bit malleable extension and
  CPA reductions.
* `Cslib.Crypto.macThenEncryptExtendCCAAdversary`, `Cslib.Crypto.macThenEncryptExtendCIAdversary`,
  `Cslib.Crypto.prfMacThenEncryptExtend`: CCA/CI attackers and PRF-backed counterexample cipher.

## Main results

* `Cslib.Crypto.indcpa_macThenEncrypt`, `Cslib.Crypto.SymmetricCipher.INDCPA.extendCipher`,
  `Cslib.Crypto.SymmetricCipher.OneTimeINDCPA.extendCipher`: `INDCPA` preservation.
* `Cslib.Crypto.advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one`,
  `Cslib.Crypto.not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.not_ciphertextIntegrity_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.not_oneTimeINDCCA_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.not_indcca_macThenEncrypt_extendCipher`,
  `Cslib.Crypto.macThenEncrypt_extendCipher_counterexample`,
  `Cslib.Crypto.PseudorandomFunction.prfMacThenEncryptExtend_counterexample`: CCA/CI attacks and
  joint separations.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020], §5.2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §9.4.1.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability ProbComp OracleComp BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

attribute [local enc_simps] undelimit_encProd_encBits dropDelimited_encProd_encBits

private theorem take_append_singleton_sub_one (c : List Bool) (b : Bool) :
    (c ++ [b]).take ((c ++ [b]).length - 1) = c := by
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact List.take_left

/-- **MAC-then-Encrypt symmetric cipher**: signs `n`-bit messages under `km ← M.keyGen n` and
encrypts `encProd encBits encBits (msg, tag)` under `ke ← E.keyGen (ptLen n)` at security parameter
`ptLen n`. -/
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
      else none
  ctSpace n := E.ctSpace (ptLen n)
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by
    rw [E.decrypt_eq_none_of_ctSpace_eq_false _ _ _ h]
    rfl
  keyGen_ppt := by realize_ppt
  encrypt_ppt := by realize_ppt
  decrypt_polyTime := by
    have : ComputableInPolyTime
        (fun p : List Bool × List Bool => encProd encBits encBits p)
        (encProd encBits encBits) encBits := by realize_ppt
    realize_ppt
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    supp_cases hk with ⟨ke, hke, km, hkm, rfl⟩
    supp_cases hct [enc_simps] with ⟨tag, htag, hct2⟩
    have hdec : E.decrypt (ptLen n) ke ct = some (encProd encBits encBits (msg, tag)) :=
      E.decrypt_encrypt (ptLen n) ke hke _ (hpairLen n km hkm msg hmsg tag htag) ct hct2
    have hmLen : msg.length = M.msgLen n := hmsg.trans (hmsgLen n).symm
    have hver : M.verify km msg tag = true := M.verify_sign n km hkm msg hmLen tag htag
    simp [enc_simps, hdec, hmLen, hver]

/-! ### IND-CPA Preservation for MAC-then-Encrypt -/

/-- Oracle handler simulating the CPA oracle of `macThenEncrypt E M ptLen` against `E` at
`ptLen n`. -/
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
  else pure []

/-- Reduction from `cpaGame` on `macThenEncrypt E M ptLen` at `n` to `E.cpaGame` at `ptLen n`. -/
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
    else pure false

/-- `mteToCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_mteToCPAAdversary (M : MACScheme) (ptLen ctBound : ℕ → ℕ)
    (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
    (hctBoundPoly : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (mteToCPAAdversary M ptLen ctBound adversary) := by
  have _ : ComputableInPolyTime (GeneratorReindex.parameter ptLen) encUnary encUnary :=
    GeneratorReindex.isPolyTime_parameter hptLenPoly .id'
  realize_oracle_ppt [mteToCPAAdversary, mteToCPAHandler]

section MacThenEncryptCPA

variable (E : SymmetricCipher) (M : MACScheme)
  (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
  (hmono : StrictMono ptLen) (hmsgLen : ∀ n, M.msgLen n = n)
  (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
    ∀ msg, msg.length = n →
    ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
      (encProd encBits encBits (msg, tag)).length = ptLen n)
include hmono

/-- `E.cpaGame` running `mteToCPAAdversary` at `ptLen n` matches
`(macThenEncrypt E M ptLen ...).cpaGame` at `n`. -/
theorem eval_cpaGame_mteToCPAAdversary
    (ctBound : ℕ → ℕ) (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE (ptLen n) (ctBound (ptLen n))) :
    ProbComp.eval (E.cpaGame (mteToCPAAdversary M ptLen ctBound adversary) bit (ptLen n)) =
      ProbComp.eval
        ((macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).cpaGame adversary bit n) := by
  simp only [SymmetricCipher.cpaGame, symmetricCPAGameOn, mteToCPAAdversary, macThenEncrypt,
    GeneratorReindex.parameter_apply_of_strictMono hmono n, beq_self_eq_true, ↓reduceIte,
    runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ke hke =>
    PMF.bind_congr_on_support _ _ _ fun km hkm => ?_
  congr 2
  funext ⟨⟨⟩, req⟩
  simp only [mteToCPAHandler, symmetricCPAReplyOn]
  by_cases hcond : ((undelimit req).length == n && (dropDelimited req).length == n) = true
  · simp only [hcond, ↓reduceIte, runWith_norm, pmf_norm, enc_simps]
    obtain ⟨hm0, hm1⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
    have hstep (tag0 tag1 : List Bool)
        (htag0 : tag0 ∈ (ProbComp.eval (M.sign km (undelimit req))).support)
        (htag1 : tag1 ∈ (ProbComp.eval (M.sign km (dropDelimited req))).support) :
        (ProbComp.eval (symmetricCPAReplyOn (fun n m0 m1 => m0.length == n && m1.length == n)
            E.encrypt (ptLen n) ke bit ((), encProd encBits encBits
              (encProd encBits encBits (undelimit req, tag0),
               encProd encBits encBits (dropDelimited req, tag1))))).map
            (List.take (ctBound (ptLen n))) =
          ProbComp.eval (E.encrypt (ptLen n) ke (if bit then
            encProd encBits encBits (dropDelimited req, tag1)
            else encProd encBits encBits (undelimit req, tag0))) := by
      simp only [symmetricCPAReplyOn, enc_simps,
        hpairLen n km hkm (undelimit req) hm0 tag0 htag0,
        hpairLen n km hkm (dropDelimited req) hm1 tag1 htag1, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
      refine (PMF.map_congr_on_support _ _ id fun ct hct => List.take_of_length_le ?_).trans
        (PMF.map_id _)
      cases bit
      · exact hctBound ke hke _ (hpairLen n km hkm _ hm0 tag0 htag0) ct hct
      · exact hctBound ke hke _ (hpairLen n km hkm _ hm1 tag1 htag1) ct hct
    cases bit
    · exact PMF.bind_congr_on_support _ _ _ fun tag0 htag0 =>
        (PMF.bind_congr_on_support _ _ _ fun tag1 htag1 => by
          simpa only [symmetricCPAReplyOn, enc_simps, Bool.false_eq_true, ↓reduceIte] using
            hstep tag0 tag1 htag0 htag1).trans (PMF.bind_const _ _)
    · exact (PMF.bind_congr_on_support _ _ _ fun tag0 htag0 =>
        PMF.bind_congr_on_support _ _ _ fun tag1 htag1 => by
          simpa only [symmetricCPAReplyOn, enc_simps, ↓reduceIte] using
            hstep tag0 tag1 htag0 htag1).trans (PMF.bind_const _ _)
  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- **IND-CPA security preserves under MAC-then-Encrypt** for strictly monotone polytime `ptLen`. -/
theorem indcpa_macThenEncrypt (hcpa : E.INDCPA) :
    (macThenEncrypt E M ptLen hptLenPoly hmsgLen hpairLen).INDCPA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hred := hcpa (mteToCPAAdversary M ptLen ctBound adversary)
    (isOraclePPT_mteToCPAAdversary M ptLen ctBound hptLenPoly hctBoundPoly hadversary)
  refine (hred.comp_polynomiallyLowerBounded (.mono_of_le .id hmono.id_le)).congr fun n => ?_
  dsimp only
  rw [eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound
      adversary false n (hctBound (ptLen n)),
    eval_cpaGame_mteToCPAAdversary E M ptLen hptLenPoly hmono hmsgLen hpairLen ctBound
      adversary true n (hctBound (ptLen n))]

end MacThenEncryptCPA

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
  encrypt_ppt := by realize_ppt
  decrypt_polyTime := by realize_ppt
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    supp_cases hct with ⟨c, hc, rfl⟩
    simp [E.decrypt_encrypt n k hk msg hmsg c hc]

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

/-- `E.cpaGame` on `extendCPAAdversary` matches `E.extendCipher.cpaGame`. -/
theorem eval_cpaGame_extendCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaGame (extendCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.extendCipher.cpaGame adversary bit n) := by
  simp only [cpaGame, symmetricCPAGameOn, extendCPAAdversary, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  congr 2
  funext ⟨⟨⟩, req⟩
  simp only [extendCPAHandler, symmetricCPAReplyOn]
  by_cases hcond : ((undelimit req).length == n && (dropDelimited req).length == n) = true
  · simp only [hcond, ↓reduceIte, extendCipher, runWith_norm, pmf_norm]
    rw [← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hmbLen : (if bit then dropDelimited req else undelimit req).length = n := by
      cases bit <;> simp [hcond]
    simp only [Function.comp_apply, List.take_of_length_le (hctBound k hk _ hmbLen c hc)]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- Appending and ignoring a constant trailing bit preserves `INDCPA`. -/
theorem INDCPA.extendCipher {E : SymmetricCipher} (h : E.INDCPA) :
    E.extendCipher.INDCPA := fun adversary hadversary => by
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  refine (h (extendCPAAdversary ctBound adversary)
    (isOraclePPT_extendCPAAdversary hctBoundPoly hadversary)).congr fun n => ?_
  simp only [eval_cpaGame_extendCPAAdversary E ctBound adversary _ n (hctBound n)]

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

/-- `E.cpaOneTimeGame` on `extendOneTimeCPAAdversary` matches `E.extendCipher.cpaOneTimeGame`. -/
theorem eval_cpaOneTimeGame_extendOneTimeCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaOneTimeGame (extendOneTimeCPAAdversary ctBound adversary) bit n) =
      ProbComp.eval (E.extendCipher.cpaOneTimeGame adversary bit n) := by
  simp only [cpaOneTimeGame, extendOneTimeCPAAdversary,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_pure, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [ProbOracleComp.runWith_run_interpret_map (extendOneTimeCPAHandler n (ctBound n))
    (fun q s => ProbComp.eval (E.oneTimeCPAEncryptionOracle n k bit q s))
    (fun q s => ProbComp.eval (E.extendCipher.oneTimeCPAEncryptionOracle n k bit q s))
    (fun s => s) (fun s => s) (fun request alreadyQueried => by
      simp only [oneTimeCPAEncryptionOracle, extendOneTimeCPAHandler, extendCipher, StateT.run]
      by_cases hcond : (!alreadyQueried && ((undelimit request.2).length == n) &&
          ((dropDelimited request.2).length == n)) = true
      · simp only [hcond, ↓reduceIte, Functor.map_map, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, Prod.map_apply, id_eq, pmf_norm]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hmbLen :
            (if bit then dropDelimited request.2 else undelimit request.2).length = n := by
          cases bit <;> simp [hcond]
        exact PMF.bind_congr_on_support _ _ _ fun c hc => by
          rw [List.take_of_length_le (hctBound k hk _ hmbLen c hc)]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm])
    (adversary n []) false]
  simp only [PMF.bind_map, Function.comp_def]

/-- Appending and ignoring a constant trailing bit preserves `OneTimeINDCPA`. -/
theorem OneTimeINDCPA.extendCipher {E : SymmetricCipher} (h : E.OneTimeINDCPA) :
    E.extendCipher.OneTimeINDCPA := fun adversary hadversary => by
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  refine (h (extendOneTimeCPAAdversary ctBound adversary)
    (isOraclePPT_extendOneTimeCPAAdversary hctBoundPoly hadversary)).congr fun n => ?_
  simp only [eval_cpaOneTimeGame_extendOneTimeCPAAdversary E ctBound adversary _ n (hctBound n)]

end SymmetricCipher

/-! ### Explicit CI and CCA Attacks on `macThenEncrypt E.extendCipher M ptLen ...` -/

private theorem append_true_ne_append_false (c : List Bool) : c ++ [true] ≠ c ++ [false] := by
  intro h
  have hlast := congrArg List.getLast? h
  simp at hlast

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

/-- Two-query chosen-ciphertext distinguisher against `macThenEncrypt E.extendCipher M ptLen ...`:
queries `(0^n, 1^n)`, flips the trailing `false` bit to `true`, decrypts, and checks `1^n`. -/
@[expose]
def macThenEncryptExtendCCAAdversary (ctBound : ℕ → ℕ) : CCAAdversary :=
  SymmetricCipher.maulCCAAdversary (fun _ ct => ct.take (ct.length - 1) ++ [true]) true ctBound

/-- `macThenEncryptExtendCCAAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_macThenEncryptExtendCCAAdversary {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPT encBool (macThenEncryptExtendCCAAdversary ctBound) :=
  SymmetricCipher.isOraclePPT_maulCCAAdversary computableInPolyTime_flipLastBit true hctBound

section MacThenEncryptExtend

variable (E : SymmetricCipher) (M : MACScheme)
  (ptLen : ℕ → ℕ) (hptLenPoly : ComputableInPolyTime ptLen encUnary encUnary)
  (hmsgLen : ∀ n, M.msgLen n = n)
  (hpairLen : ∀ n km, km ∈ (ProbComp.eval (M.keyGen n)).support →
    ∀ msg, msg.length = n →
    ∀ tag ∈ (ProbComp.eval (M.sign km msg)).support,
      (encProd encBits encBits (msg, tag)).length = ptLen n)

private theorem malleate_macThenEncrypt_extendCipher_ciphertext (n : ℕ) {k msg ct : List Bool}
    (hk : k ∈ (ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).keyGen n)).support)
    (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).encrypt n k msg)).support) :
    (ct.take (ct.length - 1) ++ [true]) ≠ ct ∧
    (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).decrypt n
      k (ct.take (ct.length - 1) ++ [true]) = some msg := by
  supp_cases hk [macThenEncrypt, SymmetricCipher.extendCipher] with ⟨ke, hke, km, hkm, rfl⟩
  supp_cases hct [macThenEncrypt, SymmetricCipher.extendCipher, enc_simps] with
    ⟨tag, htag, c, hc, rfl⟩
  have hdecE := E.decrypt_encrypt (ptLen n) ke hke _ (hpairLen n km hkm msg hmsg tag htag) c hc
  have hmLen : msg.length = M.msgLen n := hmsg.trans (hmsgLen n).symm
  have hver : M.verify km msg tag = true := M.verify_sign n km hkm msg hmLen tag htag
  refine ⟨by
      rw [take_append_singleton_sub_one]
      exact append_true_ne_append_false c, ?_⟩
  simp [macThenEncrypt, SymmetricCipher.extendCipher, enc_simps, hdecE, hmLen, hver]

/-- `macThenEncryptExtendCIAdversary` succeeds with probability `1` in `ciOneTimeGame`. -/
theorem eval_ciOneTimeGame_macThenEncrypt_extendCipher (ctBound : ℕ → ℕ) (n : ℕ)
    (hctBound : (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
      hpairLen).CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval ((macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).ciOneTimeGame
      (macThenEncryptExtendCIAdversary ctBound) n) = PMF.pure true :=
  SymmetricCipher.eval_ciOneTimeGame_maulCIAdversary _ false ctBound n hctBound fun _ hk _ hct =>
    (malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly hmsgLen hpairLen n hk
      List.length_replicate hct).imp_right fun h => by simp [h]

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `OneTimeCiphertextIntegrity`. -/
theorem not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen
        hpairLen).OneTimeCiphertextIntegrity :=
  SymmetricCipher.not_oneTimeCiphertextIntegrity_of_maul _
    (maul := fun _ ct => ct.take (ct.length - 1) ++ [true]) computableInPolyTime_flipLastBit false 0
    fun n _ _ hk _ hct =>
      (malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly hmsgLen hpairLen n hk
        List.length_replicate hct).imp_right fun h => by simp [h]

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `CiphertextIntegrity`. -/
theorem not_ciphertextIntegrity_macThenEncrypt_extendCipher :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).CiphertextIntegrity :=
  fun hci => not_oneTimeCiphertextIntegrity_macThenEncrypt_extendCipher E M ptLen hptLenPoly
    hmsgLen hpairLen hci.oneTimeCiphertextIntegrity

/-- `macThenEncryptExtendCCAAdversary` outputs `bit` with probability `1` when `bit = true` or
`1 ≤ n`. -/
theorem eval_ccaOneTimeGame_macThenEncrypt_extendCipher (ctBound : ℕ → ℕ) (bit : Bool) {n : ℕ}
    (hn : bit = true ∨ 1 ≤ n)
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
theorem advantage_ccaOneTimeGame_macThenEncrypt_extendCipher_eq_one (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n)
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

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `OneTimeINDCCA`. -/
theorem not_oneTimeINDCCA_macThenEncrypt_extendCipher :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).OneTimeINDCCA :=
  SymmetricCipher.not_oneTimeINDCCA_of_maul _
    (maul := fun _ ct => ct.take (ct.length - 1) ++ [true]) computableInPolyTime_flipLastBit true 0
    fun n _ _ _ hk _ hct => malleate_macThenEncrypt_extendCipher_ciphertext E M ptLen hptLenPoly
      hmsgLen hpairLen n hk List.length_replicate hct

/-- `macThenEncrypt E.extendCipher M ptLen ...` fails `INDCCA`. -/
theorem not_indcca_macThenEncrypt_extendCipher :
    ¬ (macThenEncrypt E.extendCipher M ptLen hptLenPoly hmsgLen hpairLen).INDCCA :=
  fun hcca => not_oneTimeINDCCA_macThenEncrypt_extendCipher E M ptLen hptLenPoly hmsgLen hpairLen
    hcca.oneTimeINDCCA

end MacThenEncryptExtend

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

section PrfMTE

variable (family : List Bool → List Bool → List Bool)
  (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
    (encProd encBits encBits) encBits)
  (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
include hlen

/-- Every encoded `(msg, tag)` pair produced by `prfMAC family hpoly` has length `3 * n + 1`. -/
theorem prfMAC_pair_length :
    ∀ n km, km ∈ (ProbComp.eval ((prfMAC family hpoly).keyGen n)).support →
      ∀ msg, msg.length = n →
      ∀ tag ∈ (ProbComp.eval ((prfMAC family hpoly).sign km msg)).support,
        (encProd encBits encBits (msg, tag)).length = 3 * n + 1 := by
  intro n km hkm msg hmsg tag htag
  dsimp only [prfMAC, prfMACOver, id] at hkm htag
  rw [BitString.eval_sampleList] at hkm
  have hkmLen := BitString.length_of_mem_support_uniformList hkm
  supp_cases htag
  have htagLen : (prfOracle family km.length km msg).length = n := by
    simp only [prfOracle, hmsg, hkmLen, ↓reduceIte]
    rw [hlen km msg (by rw [hmsg, hkmLen]), hkmLen]
  enc_len [hmsg, htagLen]

/-- Concrete MAC-then-Encrypt counterexample cipher on `(prfCipher family).extendCipher` and
`prfMAC family` with `ptLen n := 3 * n + 1`. -/
@[expose]
noncomputable def prfMacThenEncryptExtend : SymmetricCipher :=
  macThenEncrypt (prfCipher family hpoly hlen).extendCipher (prfMAC family hpoly)
    (fun n => 3 * n + 1) (by fun_prop) (fun _ => rfl) (prfMAC_pair_length family hpoly hlen)

end PrfMTE

/-- **Non-vacuous end-to-end MAC-then-Encrypt counterexample from any `PseudorandomFunction`**. -/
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
    (fun n => 3 * n + 1) (by fun_prop) (fun _ _ h => by
      dsimp only
      omega) (fun _ => rfl)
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
