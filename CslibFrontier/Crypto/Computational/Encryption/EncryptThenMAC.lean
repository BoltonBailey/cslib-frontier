/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Computational.MAC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Computational.Encryption.Init
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Lens
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Encrypt-then-MAC Authenticated Encryption and PRF-Based Instantiation

Formalizes the generic **Encrypt-then-MAC** composition (`encryptThenMAC`, [BonehShoup2023],
Section 9.4.1, Theorem 9.2, pp. 367–368) together with a concrete randomized PRF-based symmetric
cipher (`prfCipher`, [BonehShoup2023], Section 5.4.1, Example 5.2 and Theorem 5.2, pp. 183–189)
witnessing joint non-vacuity (`prfEncryptThenMAC`). Plaintexts have length `n` and `E`'s ciphertexts
have length `M.msgLen n` (matching reindexed `prfMAC`); `advantage_cpaGame_prfCipher_le` uses two
fixed-bit PRF distinguishers with a `2 * Q^2 / 2^n` union-bound collision term.

## Main definitions

* `Cslib.Crypto.encryptThenMAC`: generic Encrypt-then-MAC symmetric cipher (`Section 9.4.1`).
* `Cslib.Crypto.etmToMACHandler`, `Cslib.Crypto.etmToMACForger`,
  `Cslib.Crypto.etmToOneTimeMACHandler`, `Cslib.Crypto.etmToOneTimeMACForger`: multi-query and
  one-time CI-to-SUF-CMA reductions.
* `Cslib.Crypto.etmToCPAHandler`, `Cslib.Crypto.etmToCPAAdversary`,
  `Cslib.Crypto.etmToOneTimeCPAHandler`, `Cslib.Crypto.etmToOneTimeCPAAdversary`: multi-query and
  one-time IND-CPA reductions.
* `Cslib.Crypto.prfCipher`, `Cslib.Crypto.cpaToPrfHandler`, `Cslib.Crypto.cpaToPrfDistinguisher`,
  `Cslib.Crypto.prfEncryptThenMAC`: randomized PRF cipher, CPA-to-PRF reduction, and end-to-end
  Encrypt-then-MAC instantiation.

## Main results

* `Cslib.Crypto.succProbability_ciGame_encryptThenMAC_eq`,
  `Cslib.Crypto.succProbability_ciOneTimeGame_encryptThenMAC_eq`,
  `Cslib.Crypto.advantage_cpaGame_encryptThenMAC_eq`,
  `Cslib.Crypto.advantage_cpaOneTimeGame_encryptThenMAC_eq`: exact quantitative CI and CPA
  equalities (`Theorem 9.2`).
* `Cslib.Crypto.authenticatedEncryption_encryptThenMAC`, `Cslib.Crypto.indcca_encryptThenMAC`,
  `Cslib.Crypto.oneTimeAuthenticatedEncryption_encryptThenMAC`,
  `Cslib.Crypto.oneTimeINDCCA_encryptThenMAC`: asymptotic AE and IND-CCA security.
* `Cslib.Crypto.advantage_cpaGame_prfCipher_le`,
  `Cslib.Crypto.PseudorandomFunction.indcpa_prfCipher`,
  `Cslib.Crypto.PseudorandomFunction.authenticatedEncryption_prfEncryptThenMAC`,
  `Cslib.Crypto.PseudorandomFunction.indcca_prfEncryptThenMAC`: `prfCipher` security (`Theorem 5.2`)
  and non-vacuous end-to-end AE/IND-CCA security of `prfEncryptThenMAC`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 5.4.1 (pp. 183–189) and Section 9.4.1 (pp. 367–368).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

attribute [local enc_simps] undelimit_encProd_encBits dropDelimited_encProd_encBits

/-! ### Generic Encrypt-then-MAC Construction and Security (Boneh–Shoup Section 9.4.1) -/

/-- **Encrypt-then-MAC symmetric cipher** ([BonehShoup2023], Section 9.4.1, printed p. 367):
generates independent keys `(ke, km)`, encrypts `c ← E.encrypt n ke msg` and tags
`tag ← M.sign km c` as `encProd encBits encBits (c, tag)`, and verifies canonical framing, length,
and `M.verify` before decrypting with `E`. -/
noncomputable def encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) : SymmetricCipher where
  keyGen n := do
    let ke ← E.keyGen n
    let km ← M.keyGen n
    return encProd encBits encBits (ke, km)
  encrypt n k msg := do
    let c ← E.encrypt n (undelimit k) msg
    let tag ← M.sign (dropDelimited k) c
    return encProd encBits encBits (c, tag)
  decrypt n k ct :=
    if (encProd encBits encBits (undelimit ct, dropDelimited ct) == ct) &&
        ((undelimit ct).length == M.msgLen n) &&
        M.verify (dropDelimited k) (undelimit ct) (dropDelimited ct) then
      E.decrypt n (undelimit k) (undelimit ct)
    else none
  ctSpace n ct :=
    (encProd encBits encBits (undelimit ct, dropDelimited ct) == ct) &&
      ((undelimit ct).length == M.msgLen n) && E.ctSpace n (undelimit ct)
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by
    split_ifs with hcond
    · simp only [Bool.and_eq_true] at hcond
      exact E.decrypt_eq_none_of_ctSpace_eq_false n _ _
        (by simpa only [hcond.1.1, hcond.1.2, Bool.true_and] using h)
    · rfl
  keyGen_ppt := by realize_ppt
  encrypt_ppt := by realize_ppt
  decrypt_polyTime := by
    have : ComputableInPolyTime
        (fun ct : List Bool => encProd encBits encBits (undelimit ct, dropDelimited ct))
        encBits encBits := by realize_ppt
    realize_ppt
  decrypt_encrypt := fun n k hk msg hmsg ct hct => by
    supp_cases hk with ⟨ke, hke, km, hkm, rfl⟩
    supp_cases hct [enc_simps] with ⟨c, hc, tag, htag, rfl⟩
    have hcLen := hctLen n ke hke msg hmsg c hc
    simp [enc_simps, hcLen, M.verify_sign n km hkm c hcLen tag htag,
      E.decrypt_encrypt n ke hke msg hmsg c hc]

@[local enc_simps]
private theorem encryptThenMAC_keyGen (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (n : ℕ) :
    (encryptThenMAC E M hctLen).keyGen n =
      (do
        let ke ← E.keyGen n
        let km ← M.keyGen n
        return encProd encBits encBits (ke, km)) := rfl

/-! #### Shared Oracle-Simulation, PPT, and Query-Bound Helpers -/

private structure ETMCallerParam where
  secParam : ℕ
  aux : List Bool

private enc_structure encETMCallerParam : ETMCallerParam where
  secParam : encUnary, aux : encBits

private structure ETMCaller where
  param : ETMCallerParam
  key : List Bool

private enc_structure encETMCaller : ETMCaller where
  param : encETMCallerParam, key : encBits

private structure ETMReq where
  tag : Unit
  msg : List Bool

private enc_structure encETMReq : ETMReq where
  tag : (encFinEnum Unit), msg : encBits

private structure ETMHandlerIn (S : Type) where
  caller : ETMCaller
  req : ETMReq
  state : S

private enc_structure encETMHandlerIn (S : Type) (encS : S ↪ List Bool) : ETMHandlerIn S where
  caller : encETMCaller, req : encETMReq, state : encS

private structure ETMPostIn (α S : Type) where
  caller : ETMCaller
  out : α
  state : S

private enc_structure encETMPostIn (α : Type) (S : Type) (encA : α ↪ List Bool)
    (encS : S ↪ List Bool) : ETMPostIn α S where
  caller : encETMCaller, out : encA, state : encS

private theorem isOraclePPT_etmSampleRunMap {S α β : Type}
    {encAdv : α ↪ List Bool} {encOut : β ↪ List Bool} (encS : S ↪ List Bool) (init : S)
    (hS : ∀ s : S, (encS s).length ≤ 1)
    (keyGen : ℕ → ProbComp (List Bool)) (hkeyGen : IsPPTOn encUnary encBits keyGen)
    (handler : ℕ → List Bool → Unit × List Bool → StateT S (FunctionOracleComp Unit) (List Bool))
    (hhandler : IsOraclePPTOn (encETMHandlerIn S encS) (encProd encBits encS)
      (fun p => handler p.caller.param.secParam p.caller.key (p.req.tag, p.req.msg) p.state))
    (resources : ℕ → List Bool → List Bool → ℕ)
    (hres : ComputableInPolyTime (fun (((n, _), key), query) => resources n key query)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary)
    (hbound : ∀ n key req s result,
      result ∈ OracleComp.support (handler n key req s) →
      result.1.length ≤ resources n key req.2 ∧ 1 ≤ resources n key req.2)
    (post : ℕ → List Bool → α × S → β)
    (hpost : ComputableInPolyTime
      (fun p : ETMPostIn α S => post p.caller.param.secParam p.caller.key (p.out, p.state))
      (encETMPostIn α S encAdv encS) encOut)
    {adversary : (n : ℕ) → List Bool → FunctionOracleComp Unit α}
    (hadversary : IsOraclePPT encAdv adversary) :
    IsOraclePPT encOut (fun n _ => do
      let k ← ProbOracleComp.sample (keyGen n)
      post n k <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (handler n k))
        (adversary n [])).run init) := by
  have hhandlerRaw := hhandler.preprocess
    (input := encProd (encProd (encProd encUnary encBits) encBits)
      (encProd (encProd (encFinEnum Unit) encBits) encS))
    (prepare := fun (((n, aux), key), ((tag, msg), st)) => ⟨⟨⟨n, aux⟩, key⟩, ⟨tag, msg⟩, st⟩)
    (by realize_ppt)
  have hrun : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) encBits) (encProd encAdv encS)
      (fun ((n, _), key) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler n key))
          (adversary n [])).run init) := by
    refine hadversary.run_interpret_preprocess_open
      (input := encProd (encProd encUnary encBits) encBits) (operationEncoding := encFinEnum Unit)
      (prepare := fun ((n, _), _) => (n, ([] : List Bool))) (initial := fun _ => init)
      (resources := fun ((n, _), key) query => resources n key query)
      (by realize_ppt) hhandlerRaw (ComputableInPolyTime.const init) (fun _ _ => True)
      (fun _ => trivial) hres ?_
    rintro ⟨⟨n, _⟩, key⟩ req s _ result hresult
    obtain ⟨hrep, hpos⟩ := hbound n key req s result hresult
    exact ⟨trivial, hrep, (hS result.2).trans (by lia)⟩
  have hpostRaw : ComputableInPolyTime (fun (((n, _), key), out, st) => post n key (out, st))
      (encProd (encProd (encProd encUnary encBits) encBits) (encProd encAdv encS)) encOut :=
    hpost.comp (g := fun (((n, aux), key), (out, st)) => ⟨⟨⟨n, aux⟩, key⟩, out, st⟩)
      (by realize_ppt)
  realize_ppt

private theorem isQueryBounded_sample_run_interpret {S α β : Type}
    (keyGen : ProbComp (List Bool))
    (handler : List Bool → Unit × List Bool → StateT S (FunctionOracleComp Unit) (List Bool))
    (hhandler : ∀ k req s, (handler k req s).IsQueryBounded 1)
    (post : List Bool → α × S → β) {program : FunctionOracleComp Unit α} {Q : ℕ}
    (hq : program.IsQueryBounded Q) (init : S) :
    (do
      let k ← ProbOracleComp.sample keyGen
      post k <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (handler k))
        program).run init).IsQueryBounded Q := by
  simpa only [Nat.zero_add, OracleComp.isCostBounded_map_iff] using
    (ProbOracleComp.IsQueryBounded.sample keyGen).bind fun k => by
      simp only [OracleComp.isCostBounded_map_iff]
      refine OracleComp.IsCostBounded.run_interpret (fun q s => ?_) hq init
      cases q with
      | inl m =>
        change ((·, s) <$> ProbOracleComp.sample (ProbComp.unifFin m)).IsQueryBounded 0
        simp only [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.sample _
      | inr req => exact hhandler k req s

/-! #### Ciphertext-Integrity to SUF-CMA Reduction for Theorem 9.2 -/

private noncomputable def etmMACHandlerOn {S : Type} (allow : S → Bool) (next : S → S)
    (E : SymmetricCipher) (n tagBound : ℕ) (ke : List Bool) (request : Unit × List Bool) :
    StateT S (FunctionOracleComp Unit) (List Bool) :=
  fun s =>
    if allow s && (request.2.length == n) then do
      let c ← ProbOracleComp.sample (E.encrypt n ke request.2)
      (fun tag => (encProd encBits encBits (c, tag), next s)) <$>
        (List.take tagBound <$> ProbOracleComp.query ((), c))
    else pure ([], s)

/-- Open stateful handler simulating `ciEncryptionOracle` of `encryptThenMAC E M` inside
`M.sufCmaGame` ([BonehShoup2023], Section 9.4.1, Theorem 9.2, Part 1). -/
noncomputable def etmToMACHandler (E : SymmetricCipher) (n tagBound : ℕ) (ke : List Bool)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) :=
  fun _ =>
    if request.2.length == n then do
      let c ← ProbOracleComp.sample (E.encrypt n ke request.2)
      (fun tag => (encProd encBits encBits (c, tag), ())) <$>
        (List.take tagBound <$> ProbOracleComp.query ((), c))
    else pure ([], ())

/-- Ciphertext-integrity to SUF-CMA reduction `etmToMACForger` ([BonehShoup2023], Section 9.4.1,
Theorem 9.2, Part 1, printed pp. 367–368). -/
noncomputable def etmToMACForger (E : SymmetricCipher) (M : MACScheme) (tagBound : ℕ → ℕ)
    (adversary : CIAdversary) : Forger :=
  fun n _ => do
    let ke ← ProbOracleComp.sample (E.keyGen n)
    (fun out : List Bool × Unit =>
      if (encProd encBits encBits (undelimit out.1, dropDelimited out.1) == out.1) &&
          (E.decrypt n ke (undelimit out.1)).isSome then
        (undelimit out.1, dropDelimited out.1)
      else (if M.msgLen n == 0 then [false] else [], [])) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (etmToMACHandler E n (tagBound n) ke))
        (adversary n [])).run ()

/-- Open stateful handler simulating `oneTimeCIEncryptionOracle` of `encryptThenMAC E M` inside
`M.sufOneTimeGame` ([BonehShoup2023], Section 9.4.1, Theorem 9.2). -/
noncomputable def etmToOneTimeMACHandler (E : SymmetricCipher) (n tagBound : ℕ) (ke : List Bool)
    (request : Unit × List Bool) : StateT Bool (FunctionOracleComp Unit) (List Bool) :=
  fun alreadyQueried =>
    if !alreadyQueried && (request.2.length == n) then do
      let c ← ProbOracleComp.sample (E.encrypt n ke request.2)
      (fun tag => (encProd encBits encBits (c, tag), true)) <$>
        (List.take tagBound <$> ProbOracleComp.query ((), c))
    else pure ([], alreadyQueried)

/-- One-time ciphertext-integrity to `OneTimeSUFCMA` reduction `etmToOneTimeMACForger`
([BonehShoup2023], Section 9.4.1, Theorem 9.2, printed p. 367). -/
noncomputable def etmToOneTimeMACForger (E : SymmetricCipher) (M : MACScheme) (tagBound : ℕ → ℕ)
    (adversary : CIAdversary) : Forger :=
  fun n _ => do
    let ke ← ProbOracleComp.sample (E.keyGen n)
    (fun out : List Bool × Bool =>
      if (encProd encBits encBits (undelimit out.1, dropDelimited out.1) == out.1) &&
          (E.decrypt n ke (undelimit out.1)).isSome then
        (undelimit out.1, dropDelimited out.1)
      else (if M.msgLen n == 0 then [false] else [], [])) <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (etmToOneTimeMACHandler E n (tagBound n) ke))
        (adversary n [])).run false

@[local enc_simps]
private theorem etmToMACHandler_eq_on (E : SymmetricCipher) (n tb : ℕ) (ke : List Bool) :
    etmToMACHandler E n tb ke = etmMACHandlerOn (fun _ => true) id E n tb ke := by
  funext req ⟨⟩
  rfl

@[local enc_simps]
private theorem etmToOneTimeMACHandler_eq_on (E : SymmetricCipher) (n tb : ℕ) (ke : List Bool) :
    etmToOneTimeMACHandler E n tb ke = etmMACHandlerOn (! ·) (fun _ => true) E n tb ke := rfl

private theorem mem_supportWith_sample {Query : Type} {spec : Query → Type} {α : Type}
    {p : ProbComp α} {x : α} :
    x ∈ OracleComp.supportWith (fun _ => Set.univ) (ProbOracleComp.sample (spec := spec) p) ↔
      x ∈ (ProbComp.eval p).support := by
  change x ∈ OracleComp.support (ProbOracleComp.sample (spec := spec) p) ↔ _
  rw [ProbOracleComp.support_sample]

private theorem isOraclePPT_etmMACForgerOf {S : Type} (encS : S ↪ List Bool) (init : S)
    (hS : ∀ s : S, (encS s).length ≤ 1) (E : SymmetricCipher) (M : MACScheme) {tagBound : ℕ → ℕ}
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    (allow : S → Bool) (next : S → S)
    (handler : ℕ → ℕ → List Bool → Unit × List Bool →
      StateT S (FunctionOracleComp Unit) (List Bool))
    (heq : ∀ n tb ke, handler n tb ke = etmMACHandlerOn allow next E n tb ke)
    (hhandler : IsOraclePPTOn (encETMHandlerIn S encS) (encProd encBits encS)
      (fun p => handler p.caller.param.secParam (tagBound p.caller.param.secParam) p.caller.key
        (p.req.tag, p.req.msg) p.state))
    {adversary : CIAdversary} (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT (encProd encBits encBits) (fun n _ => do
      let ke ← ProbOracleComp.sample (E.keyGen n)
      (fun out : List Bool × S =>
        if (encProd encBits encBits (undelimit out.1, dropDelimited out.1) == out.1) &&
            (E.decrypt n ke (undelimit out.1)).isSome then
          (undelimit out.1, dropDelimited out.1)
        else (if M.msgLen n == 0 then [false] else [], [])) <$>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler n (tagBound n) ke))
          (adversary n [])).run init) := by
  obtain ⟨ce, de, hlenEnc⟩ := E.encrypt_ppt.length_le
  refine isOraclePPT_etmSampleRunMap encS init hS E.keyGen E.keyGen_ppt
    (fun n ke => handler n (tagBound n) ke) hhandler
    (fun n key query =>
      2 * (ce * (2 * n + 2 * key.length + query.length + 3) ^ de) + tagBound n + 3)
    (by realize_ppt) (fun n key req s result hresult => ?_) _ ?_ hadversary
  · rw [heq, etmMACHandlerOn] at hresult
    supp_cases hresult [mem_supportWith_sample] with
      ⟨-, c, hc, _, ⟨rawTag, -, rfl⟩, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · have hcBound : c.length ≤ ce * (2 * n + 2 * key.length + req.2.length + 3) ^ de :=
        (hlenEnc (n, key, req.2) c hc).trans
          (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by enc_len) de))
      have htagTake := List.length_take_le (tagBound n) rawTag
      exact ⟨by enc_len, by lia⟩
    · exact ⟨by simp, by lia⟩
  · have : ComputableInPolyTime
        (fun ct : List Bool => encProd encBits encBits (undelimit ct, dropDelimited ct))
        encBits encBits := by realize_ppt
    realize_ppt

private theorem isQueryBounded_etmMACHandlerOn {S : Type} (allow : S → Bool) (next : S → S)
    (E : SymmetricCipher) (n tagBound : ℕ) (ke : List Bool) (req : Unit × List Bool) (s : S) :
    (etmMACHandlerOn allow next E n tagBound ke req s).IsQueryBounded 1 := by
  unfold etmMACHandlerOn
  split_ifs
  · simpa only [Nat.zero_add, OracleComp.isCostBounded_map_iff] using
      (ProbOracleComp.IsQueryBounded.sample (E.encrypt n ke req.2)).bind fun c => by
        simp only [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.query ((), c)
  · exact OracleComp.IsCostBounded.pure ([], s) 1

/-- `etmToMACForger` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_etmToMACForger (E : SymmetricCipher) (M : MACScheme) {tagBound : ℕ → ℕ}
    {adversary : CIAdversary}
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT (encProd encBits encBits) (etmToMACForger E M tagBound adversary) :=
  isOraclePPT_etmMACForgerOf (encFinEnum Unit) () (fun ⟨⟩ => by decide) E M htagBound
    (fun _ => true) id (etmToMACHandler E) (etmToMACHandler_eq_on E)
    (by realize_ppt [etmToMACHandler]) hadversary

/-- **Query-count preservation for `etmToMACForger`** ([BonehShoup2023], Section 9.4.1,
Theorem 9.2, Part 1, printed p. 367). -/
theorem isQueryBounded_etmToMACForger (E : SymmetricCipher) (M : MACScheme)
    (tagBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ) (aux : List Bool) {Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (etmToMACForger E M tagBound adversary n aux).IsQueryBounded Q :=
  isQueryBounded_sample_run_interpret (E.keyGen n) (etmToMACHandler E n (tagBound n))
    (isQueryBounded_etmMACHandlerOn (fun _ => true) id E n (tagBound n)) _ hq ()

/-- `etmToOneTimeMACForger` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_etmToOneTimeMACForger (E : SymmetricCipher) (M : MACScheme)
    {tagBound : ℕ → ℕ} {adversary : CIAdversary}
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    (hadversary : IsOraclePPT encBits adversary) :
    IsOraclePPT (encProd encBits encBits) (etmToOneTimeMACForger E M tagBound adversary) :=
  isOraclePPT_etmMACForgerOf encBool false (by simp [encBool_apply]) E M htagBound (! ·)
    (fun _ => true) (etmToOneTimeMACHandler E) (etmToOneTimeMACHandler_eq_on E)
    (by realize_ppt [etmToOneTimeMACHandler]) hadversary

/-- **Query-count preservation for `etmToOneTimeMACForger`** ([BonehShoup2023], Section 9.4.1,
Theorem 9.2, printed p. 367). -/
theorem isQueryBounded_etmToOneTimeMACForger (E : SymmetricCipher) (M : MACScheme)
    (tagBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ) (aux : List Bool) {Q : ℕ}
    (hq : (adversary n []).IsQueryBounded Q) :
    (etmToOneTimeMACForger E M tagBound adversary n aux).IsQueryBounded Q :=
  isQueryBounded_sample_run_interpret (E.keyGen n) (etmToOneTimeMACHandler E n (tagBound n))
    (isQueryBounded_etmMACHandlerOn (! ·) (fun _ => true) E n (tagBound n)) _ hq false

private theorem list_contains_map_encProd (pairs : List (List Bool × List Bool))
    (p : List Bool × List Bool) :
    (pairs.map (encProd encBits encBits)).contains (encProd encBits encBits p) =
      pairs.contains p := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact List.mem_map_of_injective (encProd encBits encBits).injective

private theorem etm_sufCma_win_eq_ci_win (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    (n : ℕ) (ke km out : List Bool) (queriedPairs : List (List Bool × List Bool)) :
    (let pair :=
      if (encProd encBits encBits (undelimit out, dropDelimited out) == out) &&
          (E.decrypt n ke (undelimit out)).isSome then
        (undelimit out, dropDelimited out)
      else (if M.msgLen n == 0 then [false] else [], [])
     (pair.1.length == M.msgLen n) && !queriedPairs.contains pair && M.verify km pair.1 pair.2) =
      (!(queriedPairs.map (encProd encBits encBits)).contains out &&
        ((encryptThenMAC E M hctLen).decrypt n (encProd encBits encBits (ke, km)) out).isSome) := by
  dsimp only [encryptThenMAC]
  simp only [enc_simps]
  have hlenDummy : ((if M.msgLen n == 0 then [false] else []).length == M.msgLen n) = false := by
    cases M.msgLen n <;> rfl
  by_cases hframe : (encProd encBits encBits (undelimit out, dropDelimited out) == out) = true
  · by_cases hdec : (E.decrypt n ke (undelimit out)).isSome = true
    · simp only [hframe, hdec, Bool.true_and, ↓reduceIte]
      rw [← list_contains_map_encProd queriedPairs (undelimit out, dropDelimited out),
        beq_iff_eq.mp hframe]
      cases ((undelimit out).length == M.msgLen n) <;>
        cases (queriedPairs.map (encProd encBits encBits)).contains out <;>
        cases M.verify km (undelimit out) (dropDelimited out) <;> simp [hdec]
    · have hdecF := Bool.eq_false_iff.mpr hdec
      simp only [hframe, hdecF, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hlenDummy,
        Bool.false_and]
      split_ifs <;> simp [hdecF]
  · simp only [Bool.eq_false_iff.mpr hframe, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hlenDummy, Option.isSome_none, Bool.and_false]

private noncomputable def etmMACIntermediateOracleOn (allow : List (List Bool) → Bool)
    (E : SymmetricCipher) (M : MACScheme) (n : ℕ) (ke km : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  fun queriedPairs =>
    if allow (queriedPairs.map (encProd encBits encBits)) && (request.2.length == n) then do
      let c ← ProbComp.eval (E.encrypt n ke request.2)
      let tag ← ProbComp.eval (M.sign km c)
      return (encProd encBits encBits (c, tag), (c, tag) :: queriedPairs)
    else PMF.pure ([], queriedPairs)

private theorem runWith_etmMACHandlerOn {S : Type} (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (n tagBound : ℕ) {ke km : List Bool}
    (hke : ke ∈ (ProbComp.eval (E.keyGen n)).support)
    (htagBound : ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound)
    (allow : S → Bool) (next : S → S) (ciAllow : List (List Bool) → Bool)
    (admit : List Bool → List (List Bool × List Bool) → Bool)
    (proj : List (List Bool × List Bool) → S)
    (hallow : ∀ pairs, allow (proj pairs) = ciAllow (pairs.map (encProd encBits encBits)))
    (hadmit : ∀ c pairs, c.length = M.msgLen n → allow (proj pairs) = true → admit c pairs = true)
    (hnext : ∀ p pairs, allow (proj pairs) = true → proj (p :: pairs) = next (proj pairs))
    (program : FunctionOracleComp Unit (List Bool)) :
    (ProbOracleComp.runWith (fun q s => ProbComp.eval (M.signingPairOracleOn admit km q s))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (etmMACHandlerOn allow next E n tagBound ke)) program).run (proj [])) []).map
        (fun x => (x.1.1, x.2.map (encProd encBits encBits))) =
      ProbOracleComp.runWith (fun q s => ProbComp.eval
        ((encryptThenMAC E M hctLen).ciEncryptionOracleOn ciAllow n
          (encProd encBits encBits (ke, km)) q s)) program [] := by
  have hsim1 := ProbOracleComp.runWith_run_interpret_map
    (etmMACHandlerOn allow next E n tagBound ke)
    (fun q s => ProbComp.eval (M.signingPairOracleOn admit km q s))
    (etmMACIntermediateOracleOn ciAllow E M n ke km) proj id
    (fun ⟨⟨⟩, msg⟩ pairs => by
      simp only [StateT.run, etmMACIntermediateOracleOn, etmMACHandlerOn, id_eq, ← hallow]
      by_cases hcond : (allow (proj pairs) && (msg.length == n)) = true
      · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          pmf_norm]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
        have hcLen := hctLen n ke hke msg hcond.2 c hc
        simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          MACScheme.signingPairOracleOn, hadmit c pairs hcLen hcond.1, ↓reduceIte,
          Prod.map_apply, id_eq, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
        rw [List.take_of_length_le (htagBound c hcLen tag htag), hnext _ _ hcond.1]
      · simp [hcond, runWith_norm, pmf_norm])
    program []
  have hsim2 := ProbOracleComp.runWith_map_state (etmMACIntermediateOracleOn ciAllow E M n ke km)
    (fun q s => ProbComp.eval ((encryptThenMAC E M hctLen).ciEncryptionOracleOn ciAllow n
      (encProd encBits encBits (ke, km)) q s))
    (fun pairs => pairs.map (encProd encBits encBits))
    (fun ⟨⟨⟩, msg⟩ pairs => by
      unfold etmMACIntermediateOracleOn SymmetricCipher.ciEncryptionOracleOn
      dsimp only [encryptThenMAC]
      simp only [enc_simps]
      by_cases hcond :
          (ciAllow (pairs.map (encProd encBits encBits)) && (msg.length == n)) = true <;>
        simp [hcond, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def])
    program []
  dsimp only [id_eq, List.map] at hsim1 hsim2
  rw [hsim1, PMF.map_comp, ← hsim2]
  rfl

private theorem eval_sufGameOn_etmMACForgerOn {S : Type} (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ) (adversary : CIAdversary)
    (n : ℕ)
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (allow : S → Bool) (next : S → S) (ciAllow : List (List Bool) → Bool)
    (admit : List Bool → List (List Bool × List Bool) → Bool)
    (proj : List (List Bool × List Bool) → S)
    (hallow : ∀ pairs, allow (proj pairs) = ciAllow (pairs.map (encProd encBits encBits)))
    (hadmit : ∀ c pairs, c.length = M.msgLen n → allow (proj pairs) = true → admit c pairs = true)
    (hnext : ∀ p pairs, allow (proj pairs) = true → proj (p :: pairs) = next (proj pairs)) :
    (ProbComp.eval (M.keyGen n)).bind (fun km =>
      (ProbOracleComp.runWith (fun q s => ProbComp.eval (M.signingPairOracleOn admit km q s))
        (do
          let ke ← ProbOracleComp.sample (E.keyGen n)
          (fun out : List Bool × S =>
            if (encProd encBits encBits (undelimit out.1, dropDelimited out.1) == out.1) &&
                (E.decrypt n ke (undelimit out.1)).isSome then
              (undelimit out.1, dropDelimited out.1)
            else (if M.msgLen n == 0 then [false] else [], [])) <$>
            (OracleComp.interpret
              (OracleComp.sumHandler
                (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                (etmMACHandlerOn allow next E n (tagBound n) ke))
              (adversary n [])).run (proj [])) []).bind
        (fun x => PMF.pure ((x.1.1.length == M.msgLen n) && !x.2.contains x.1 &&
          M.verify km x.1.1 x.1.2))) =
      ProbComp.eval ((encryptThenMAC E M hctLen).ciGameOn ciAllow adversary n) := by
  simp only [SymmetricCipher.ciGameOn, enc_simps, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
    Prod.map_fst, Prod.map_snd, id_eq, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun ke hke =>
    PMF.bind_congr_on_support _ _ _ fun km hkm => ?_
  conv_lhs =>
    rhs
    ext x
    rw [etm_sufCma_win_eq_ci_win E M hctLen n ke km x.1.1 x.2]
  rw [← runWith_etmMACHandlerOn E M hctLen n (tagBound n) hke (htagBound km hkm) allow next
      ciAllow admit proj hallow hadmit hnext (adversary n []), PMF.bind_map]
  rfl

section ETMCIQuantitative

variable (E : SymmetricCipher) (M : MACScheme)
  (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
  (tagBound : ℕ → ℕ) (adversary : CIAdversary) (n : ℕ)
  (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
    ∀ c, c.length = M.msgLen n →
    ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
include htagBound

/-- `etmToMACForger` in `M.sufCmaGame` matches `adversary` in
`(encryptThenMAC E M hctLen).ciGame`. -/
theorem eval_sufCmaGame_etmToMACForger :
    ProbComp.eval (M.sufCmaGame (etmToMACForger E M tagBound adversary) n) =
      ProbComp.eval ((encryptThenMAC E M hctLen).ciGame adversary n) := by
  have h := eval_sufGameOn_etmMACForgerOn E M hctLen tagBound adversary n htagBound
    (fun _ => true) id (fun _ => true) (fun msg _ => msg.length == M.msgLen n) (fun _ => ())
    (fun _ => rfl) (fun _ _ hcLen _ => beq_iff_eq.mpr hcLen) (fun _ _ _ => rfl)
  simpa only [MACScheme.sufCmaGame, MACScheme.signingPairOracle, etmToMACForger, enc_simps,
    ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm, SymmetricCipher.ciGame,
    SymmetricCipher.ciGameOn, SymmetricCipher.ciEncryptionOracle,
    SymmetricCipher.ciEncryptionOracleOn, Bool.true_and] using h

/-- **Quantitative CI to SUF-CMA equality** ([BonehShoup2023], Theorem 9.2, Part 1, pp. 367–368). -/
theorem succProbability_ciGame_encryptThenMAC_eq :
    Game.succProbability (ProbComp.eval ((encryptThenMAC E M hctLen).ciGame adversary n)) =
      Game.succProbability
        (ProbComp.eval (M.sufCmaGame (etmToMACForger E M tagBound adversary) n)) := by
  rw [eval_sufCmaGame_etmToMACForger E M hctLen tagBound adversary n htagBound]

/-- `etmToOneTimeMACForger` in `M.sufOneTimeGame` matches `adversary` in
`(encryptThenMAC E M hctLen).ciOneTimeGame`. -/
theorem eval_sufOneTimeGame_etmToOneTimeMACForger :
    ProbComp.eval (M.sufOneTimeGame (etmToOneTimeMACForger E M tagBound adversary) n) =
      ProbComp.eval ((encryptThenMAC E M hctLen).ciOneTimeGame adversary n) := by
  have h := eval_sufGameOn_etmMACForgerOn E M hctLen tagBound adversary n htagBound (! ·)
    (fun _ => true) List.isEmpty (fun msg pairs => msg.length == M.msgLen n && pairs.isEmpty)
    (fun pairs => !pairs.isEmpty) (fun _ => by rw [Bool.not_not, List.isEmpty_map])
    (fun _ _ hcLen h => by simpa [hcLen] using h) (fun _ _ _ => rfl)
  simpa only [MACScheme.sufOneTimeGame, MACScheme.oneTimeSigningPairOracle, etmToOneTimeMACForger,
    SymmetricCipher.ciOneTimeGame_eq_on, SymmetricCipher.oneTimeCIEncryptionOracle_eq_on,
    enc_simps, List.isEmpty_nil, Bool.not_true,
    ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm] using h

/-- **Quantitative one-time CI to `OneTimeSUFCMA` equality** ([BonehShoup2023], Theorem 9.2). -/
theorem succProbability_ciOneTimeGame_encryptThenMAC_eq :
    Game.succProbability (ProbComp.eval ((encryptThenMAC E M hctLen).ciOneTimeGame adversary n)) =
      Game.succProbability
        (ProbComp.eval (M.sufOneTimeGame (etmToOneTimeMACForger E M tagBound adversary) n)) := by
  rw [eval_sufOneTimeGame_etmToOneTimeMACForger E M hctLen tagBound adversary n htagBound]

end ETMCIQuantitative

/-! #### IND-CPA Reduction for Theorem 9.2 -/

private noncomputable def etmCPAHandlerOn {S : Type} (allow : S → Bool) (next : S → S)
    (M : MACScheme) (n : ℕ) (km : List Bool) (request : Unit × List Bool) :
    StateT S (FunctionOracleComp Unit) (List Bool) :=
  fun s =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if allow s && (m0.length == n) && (m1.length == n) then do
      let c ← List.take (M.msgLen n) <$> ProbOracleComp.query ((), request.2)
      (fun tag => (encProd encBits encBits (c, tag), next s)) <$>
        ProbOracleComp.sample (M.sign km c)
    else pure ([], s)

/-- Open stateful handler simulating the CPA oracle of `encryptThenMAC E M` inside `E.cpaGame`
([BonehShoup2023], Section 9.4.1, Theorem 9.2, Part 2). -/
noncomputable def etmToCPAHandler (M : MACScheme) (n : ℕ) (km : List Bool)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) :=
  fun _ =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if (m0.length == n) && (m1.length == n) then do
      let c ← List.take (M.msgLen n) <$> ProbOracleComp.query ((), request.2)
      (fun tag => (encProd encBits encBits (c, tag), ())) <$> ProbOracleComp.sample (M.sign km c)
    else pure ([], ())

/-- IND-CPA reduction `etmToCPAAdversary` for `encryptThenMAC E M` ([BonehShoup2023], Section 9.4.1,
Theorem 9.2, Part 2, printed pp. 367–368). -/
noncomputable def etmToCPAAdversary (M : MACScheme) (adversary : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let km ← ProbOracleComp.sample (M.keyGen n)
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (etmToCPAHandler M n km))
      (adversary n [])).run ()

/-- Open stateful handler simulating `oneTimeCPAEncryptionOracle` of `encryptThenMAC E M` inside
`E.cpaOneTimeGame` ([BonehShoup2023], Section 9.4.1, Theorem 9.2). -/
noncomputable def etmToOneTimeCPAHandler (M : MACScheme) (n : ℕ) (km : List Bool)
    (request : Unit × List Bool) : StateT Bool (FunctionOracleComp Unit) (List Bool) :=
  fun alreadyQueried =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if !alreadyQueried && (m0.length == n) && (m1.length == n) then do
      let c ← List.take (M.msgLen n) <$> ProbOracleComp.query ((), request.2)
      (fun tag => (encProd encBits encBits (c, tag), true)) <$> ProbOracleComp.sample (M.sign km c)
    else pure ([], alreadyQueried)

/-- One-time IND-CPA reduction `etmToOneTimeCPAAdversary` for `encryptThenMAC E M`
([BonehShoup2023], Section 9.4.1, Theorem 9.2, printed p. 367). -/
noncomputable def etmToOneTimeCPAAdversary (M : MACScheme) (adversary : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let km ← ProbOracleComp.sample (M.keyGen n)
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (etmToOneTimeCPAHandler M n km))
      (adversary n [])).run false

@[local enc_simps]
private theorem etmToCPAHandler_eq_on (M : MACScheme) (n : ℕ) (km : List Bool) :
    etmToCPAHandler M n km = etmCPAHandlerOn (fun _ => true) id M n km := by
  funext req ⟨⟩
  simp [etmToCPAHandler, etmCPAHandlerOn]

@[local enc_simps]
private theorem etmToOneTimeCPAHandler_eq_on (M : MACScheme) (n : ℕ) (km : List Bool) :
    etmToOneTimeCPAHandler M n km = etmCPAHandlerOn (! ·) (fun _ => true) M n km := rfl

private theorem isOraclePPT_etmCPAAdversaryOf {S : Type} (encS : S ↪ List Bool) (init : S)
    (hS : ∀ s : S, (encS s).length ≤ 1) (M : MACScheme) (allow : S → Bool) (next : S → S)
    (handler : ℕ → List Bool → Unit × List Bool → StateT S (FunctionOracleComp Unit) (List Bool))
    (heq : ∀ n km, handler n km = etmCPAHandlerOn allow next M n km)
    (hhandler : IsOraclePPTOn (encETMHandlerIn S encS) (encProd encBits encS)
      (fun p => handler p.caller.param.secParam p.caller.key (p.req.tag, p.req.msg) p.state))
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (fun n _ => do
      let km ← ProbOracleComp.sample (M.keyGen n)
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (handler n km))
        (adversary n [])).run init) := by
  obtain ⟨cs, ds, hlenSign⟩ := M.sign_ppt.length_le
  refine isOraclePPT_etmSampleRunMap encS init hS M.keyGen M.keyGen_ppt handler hhandler
    (fun n key _ => 2 * M.msgLen n + cs * (2 * key.length + M.msgLen n + 2) ^ ds + 3)
    (by realize_ppt) (fun n key req s result hresult => ?_)
    (fun _ _ => Prod.fst) (by realize_ppt) hadversary
  rw [heq, etmCPAHandlerOn] at hresult
  supp_cases hresult [mem_supportWith_sample] with
    ⟨-, _, ⟨rawCt, -, rfl⟩, tag, htag, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · have hcTake := List.length_take_le (M.msgLen n) rawCt
    have htagBound : tag.length ≤ cs * (2 * key.length + M.msgLen n + 2) ^ ds :=
      (hlenSign (key, List.take (M.msgLen n) rawCt) tag htag).trans
        (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by enc_len) ds))
    exact ⟨by enc_len, by lia⟩
  · exact ⟨by simp, by lia⟩

private theorem isQueryBounded_etmCPAHandlerOn {S : Type} (allow : S → Bool) (next : S → S)
    (M : MACScheme) (n : ℕ) (km : List Bool) (req : Unit × List Bool) (s : S) :
    (etmCPAHandlerOn allow next M n km req s).IsQueryBounded 1 := by
  unfold etmCPAHandlerOn
  dsimp only
  split_ifs
  · have hq : (List.take (M.msgLen n) <$>
        (ProbOracleComp.query ((), req.2) : FunctionOracleComp Unit (List Bool))).IsQueryBounded
          1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    exact hq.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.sample _)
  · exact OracleComp.IsCostBounded.pure ([], s) 1

/-- `etmToCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_etmToCPAAdversary (M : MACScheme) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (etmToCPAAdversary M adversary) :=
  isOraclePPT_etmCPAAdversaryOf (encFinEnum Unit) () (fun ⟨⟩ => by decide) M (fun _ => true) id
    (etmToCPAHandler M) (etmToCPAHandler_eq_on M) (by realize_ppt [etmToCPAHandler]) hadversary

/-- **Query-count preservation for `etmToCPAAdversary`** ([BonehShoup2023], Theorem 9.2, Part 2). -/
theorem isQueryBounded_etmToCPAAdversary (M : MACScheme) (adversary : OracleDistinguisher)
    (n : ℕ) (aux : List Bool) {Q : ℕ} (hq : (adversary n []).IsQueryBounded Q) :
    (etmToCPAAdversary M adversary n aux).IsQueryBounded Q :=
  isQueryBounded_sample_run_interpret (M.keyGen n) (etmToCPAHandler M n)
    (fun km => by
      rw [etmToCPAHandler_eq_on]
      exact isQueryBounded_etmCPAHandlerOn _ _ M n km)
    _ hq ()

/-- `etmToOneTimeCPAAdversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_etmToOneTimeCPAAdversary (M : MACScheme) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (etmToOneTimeCPAAdversary M adversary) :=
  isOraclePPT_etmCPAAdversaryOf encBool false (by simp [encBool_apply]) M (! ·) (fun _ => true)
    (etmToOneTimeCPAHandler M) (etmToOneTimeCPAHandler_eq_on M)
    (by realize_ppt [etmToOneTimeCPAHandler]) hadversary

/-- **Query-count preservation for `etmToOneTimeCPAAdversary`** ([BonehShoup2023], Theorem 9.2). -/
theorem isQueryBounded_etmToOneTimeCPAAdversary (M : MACScheme) (adversary : OracleDistinguisher)
    (n : ℕ) (aux : List Bool) {Q : ℕ} (hq : (adversary n []).IsQueryBounded Q) :
    (etmToOneTimeCPAAdversary M adversary n aux).IsQueryBounded Q :=
  isQueryBounded_sample_run_interpret (M.keyGen n) (etmToOneTimeCPAHandler M n)
    (isQueryBounded_etmCPAHandlerOn (! ·) (fun _ => true) M n) _ hq false

private theorem runWith_unit_map_fst_eq_evalWith {α : Type}
    (handler : Unit × List Bool → StateT Unit PMF (List Bool))
    (reply : Unit × List Bool → PMF (List Bool))
    (hstep : ∀ q, handler q () = (reply q).map (·, ()))
    (prog : FunctionOracleComp Unit α) :
    (ProbOracleComp.runWith handler prog ()).map Prod.fst =
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle reply) prog := by
  have h : handler = fun q s => (reply q).map (·, s) := by
    funext q ⟨⟩
    exact hstep q
  rw [h, ProbOracleComp.runWith_memoryless, PMF.map_comp,
    show (Prod.fst ∘ fun x : α => (x, ())) = id from rfl, PMF.map_id]

private theorem etmCPA_step_congr {S : Type} (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (n : ℕ) {ke km : List Bool}
    (hke : ke ∈ (ProbComp.eval (E.keyGen n)).support) (bit : Bool) (payload : List Bool)
    (hm0 : (undelimit payload).length = n) (hm1 : (dropDelimited payload).length = n) (s' : S) :
    ((ProbComp.eval (E.encrypt n ke
        (if bit then dropDelimited payload else undelimit payload))).bind
      fun c => (ProbComp.eval (M.sign km (List.take (M.msgLen n) c))).bind
        fun tag => PMF.pure (encProd encBits encBits (List.take (M.msgLen n) c, tag), s')) =
      (ProbComp.eval ((encryptThenMAC E M hctLen).encrypt n (encProd encBits encBits (ke, km))
        (if bit then dropDelimited payload else undelimit payload))).map (·, s') := by
  have hmbLen : (if bit then dropDelimited payload else undelimit payload).length = n := by
    cases bit <;> simp [hm0, hm1]
  simp only [encryptThenMAC, enc_simps, pmf_norm, ← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  rw [List.take_of_length_le (le_of_eq (hctLen n ke hke _ hmbLen c hc))]

section ETMCPAQuantitative

variable (E : SymmetricCipher) (M : MACScheme)
  (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (adversary : OracleDistinguisher)

/-- `etmToCPAAdversary` in `E.cpaGame` matches `adversary` in
`(encryptThenMAC E M hctLen).cpaGame`. -/
theorem eval_cpaGame_etmToCPAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (E.cpaGame (etmToCPAAdversary M adversary) bit n) =
      ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adversary bit n) := by
  simp only [SymmetricCipher.cpaGame, symmetricCPAGameOn, ProbOracleComp.run, etmToCPAAdversary,
    enc_simps, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ke hke =>
    PMF.bind_congr_on_support _ _ _ fun km _ =>
      runWith_unit_map_fst_eq_evalWith _ _ (fun ⟨⟨⟩, payload⟩ => ?_) (adversary n [])
  unfold etmCPAHandlerOn symmetricCPAReplyOn
  dsimp only [StateT.run]
  by_cases hlenEq : ((undelimit payload).length == n && (dropDelimited payload).length == n) = true
  · simp only [Bool.true_and, hlenEq, ↓reduceIte, runWith_norm, pmf_norm]
    obtain ⟨hm0, hm1⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hlenEq
    exact etmCPA_step_congr E M hctLen n hke bit payload hm0 hm1 ()
  · simp [hlenEq, runWith_norm, pmf_norm]

/-- **Quantitative IND-CPA equality for Encrypt-then-MAC** ([BonehShoup2023], Theorem 9.2,
Part 2, pp. 367–368). -/
theorem advantage_cpaGame_encryptThenMAC_eq (n : ℕ) :
    Game.advantage
      (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adversary false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adversary true n)) =
    Game.advantage
      (ProbComp.eval (E.cpaGame (etmToCPAAdversary M adversary) false n))
      (ProbComp.eval (E.cpaGame (etmToCPAAdversary M adversary) true n)) := by
  rw [eval_cpaGame_etmToCPAAdversary, eval_cpaGame_etmToCPAAdversary]

/-- `etmToOneTimeCPAAdversary` in `E.cpaOneTimeGame` matches `adversary` in
`(encryptThenMAC E M hctLen).cpaOneTimeGame`. -/
theorem eval_cpaOneTimeGame_etmToOneTimeCPAAdversary (bit : Bool) (n : ℕ) :
    ProbComp.eval (E.cpaOneTimeGame (etmToOneTimeCPAAdversary M adversary) bit n) =
      ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adversary bit n) := by
  simp only [SymmetricCipher.cpaOneTimeGame, etmToOneTimeCPAAdversary, enc_simps,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ke hke =>
    PMF.bind_congr_on_support _ _ _ fun km _ => ?_
  have hsim := ProbOracleComp.runWith_run_interpret_map
    (etmCPAHandlerOn (! ·) (fun _ => true) M n km)
    (fun q s => ProbComp.eval (E.oneTimeCPAEncryptionOracle n ke bit q s))
    (fun q s => ProbComp.eval ((encryptThenMAC E M hctLen).oneTimeCPAEncryptionOracle n
      (encProd encBits encBits (ke, km)) bit q s))
    id id (fun ⟨⟨⟩, payload⟩ alreadyQueried => by
      unfold etmCPAHandlerOn SymmetricCipher.oneTimeCPAEncryptionOracle
      dsimp only [StateT.run, id_eq]
      by_cases hcond :
          (!alreadyQueried && ((undelimit payload).length == n) &&
            ((dropDelimited payload).length == n)) = true
      · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, Prod.map_apply, id_eq,
          pmf_norm]
        obtain ⟨⟨_, hm0⟩, hm1⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hcond
        simpa only [← PMF.bind_pure_comp, Function.comp_def, PMF.map_bind, PMF.pure_map] using
          (etmCPA_step_congr E M hctLen n hke bit payload hm0 hm1 (true, true)).symm
      · simp [hcond, runWith_norm, pmf_norm])
    (adversary n []) false
  dsimp only [id_eq] at hsim
  rw [hsim, PMF.bind_map]
  rfl

/-- **Quantitative one-time IND-CPA equality for Encrypt-then-MAC**
([BonehShoup2023], Theorem 9.2). -/
theorem advantage_cpaOneTimeGame_encryptThenMAC_eq (n : ℕ) :
    Game.advantage
      (ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adversary false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adversary true n)) =
    Game.advantage
      (ProbComp.eval (E.cpaOneTimeGame (etmToOneTimeCPAAdversary M adversary) false n))
      (ProbComp.eval (E.cpaOneTimeGame (etmToOneTimeCPAAdversary M adversary) true n)) := by
  rw [eval_cpaOneTimeGame_etmToOneTimeCPAAdversary, eval_cpaOneTimeGame_etmToOneTimeCPAAdversary]

end ETMCPAQuantitative

/-! #### Asymptotic Security of Encrypt-then-MAC (Boneh–Shoup Theorem 9.2) -/

section ETMAsymptotic

variable (E : SymmetricCipher) (M : MACScheme)
  (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))

/-- **SUF-CMA implies Ciphertext Integrity for Encrypt-then-MAC**
([BonehShoup2023], Theorem 9.2). -/
theorem ciphertextIntegrity_encryptThenMAC (hmac : M.SUFCMA) :
    (encryptThenMAC E M hctLen).CiphertextIntegrity := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine SymmetricCipher.CiphertextIntegrity.of_negligible fun adversary hadversary =>
    (hmac.negligible (etmToMACForger E M tagBound adversary)
      (isOraclePPT_etmToMACForger E M htagBoundPoly hadversary)).congr fun n =>
      (succProbability_ciGame_encryptThenMAC_eq E M hctLen tagBound adversary n
        (htagBound n)).symm

/-- **IND-CPA transfers to Encrypt-then-MAC** ([BonehShoup2023], Theorem 9.2, Part 2). -/
theorem indcpa_encryptThenMAC (hcpa : E.INDCPA) :
    (encryptThenMAC E M hctLen).INDCPA := fun adversary hadversary =>
  (hcpa (etmToCPAAdversary M adversary) (isOraclePPT_etmToCPAAdversary M hadversary)).congr fun n =>
    (advantage_cpaGame_encryptThenMAC_eq E M hctLen adversary n).symm

/-- **Encrypt-then-MAC Authenticated Encryption Theorem** ([BonehShoup2023], Theorem 9.2). -/
theorem authenticatedEncryption_encryptThenMAC (hcpa : E.INDCPA) (hmac : M.SUFCMA) :
    (encryptThenMAC E M hctLen).AuthenticatedEncryption :=
  ⟨indcpa_encryptThenMAC E M hctLen hcpa, ciphertextIntegrity_encryptThenMAC E M hctLen hmac⟩

/-- `INDCPA` + `SUFCMA` implies `INDCCA` for `encryptThenMAC` (Theorems 9.1 and 9.2). -/
theorem indcca_encryptThenMAC (hcpa : E.INDCPA) (hmac : M.SUFCMA) :
    (encryptThenMAC E M hctLen).INDCCA :=
  (authenticatedEncryption_encryptThenMAC E M hctLen hcpa hmac).indcca

/-- **`OneTimeSUFCMA` implies `OneTimeCiphertextIntegrity` for Encrypt-then-MAC**. -/
theorem oneTimeCiphertextIntegrity_encryptThenMAC (hmac : M.OneTimeSUFCMA) :
    (encryptThenMAC E M hctLen).OneTimeCiphertextIntegrity := by
  obtain ⟨tagBound, htagBoundPoly, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  refine SymmetricCipher.OneTimeCiphertextIntegrity.of_negligible fun adversary hadversary =>
    (hmac.negligible (etmToOneTimeMACForger E M tagBound adversary)
      (isOraclePPT_etmToOneTimeMACForger E M htagBoundPoly hadversary)).congr fun n =>
      (succProbability_ciOneTimeGame_encryptThenMAC_eq E M hctLen tagBound adversary n
        (htagBound n)).symm

/-- **`OneTimeINDCPA` transfers to Encrypt-then-MAC** ([BonehShoup2023], Theorem 9.2). -/
theorem oneTimeINDCPA_encryptThenMAC (hcpa : E.OneTimeINDCPA) :
    (encryptThenMAC E M hctLen).OneTimeINDCPA := fun adversary hadversary =>
  (hcpa (etmToOneTimeCPAAdversary M adversary)
    (isOraclePPT_etmToOneTimeCPAAdversary M hadversary)).congr fun n =>
    (advantage_cpaOneTimeGame_encryptThenMAC_eq E M hctLen adversary n).symm

/-- **One-time Encrypt-then-MAC Authenticated Encryption Theorem**
([BonehShoup2023], Theorem 9.2). -/
theorem oneTimeAuthenticatedEncryption_encryptThenMAC (hcpa : E.OneTimeINDCPA)
    (hmac : M.OneTimeSUFCMA) :
    (encryptThenMAC E M hctLen).OneTimeAuthenticatedEncryption :=
  ⟨oneTimeINDCPA_encryptThenMAC E M hctLen hcpa,
    oneTimeCiphertextIntegrity_encryptThenMAC E M hctLen hmac⟩

/-- `OneTimeINDCPA` + `OneTimeSUFCMA` implies `OneTimeINDCCA` for `encryptThenMAC`. -/
theorem oneTimeINDCCA_encryptThenMAC (hcpa : E.OneTimeINDCPA) (hmac : M.OneTimeSUFCMA) :
    (encryptThenMAC E M hctLen).OneTimeINDCCA :=
  (oneTimeAuthenticatedEncryption_encryptThenMAC E M hctLen hcpa hmac).oneTimeINDCCA

end ETMAsymptotic

section ETMPrfMAC

variable (E : SymmetricCipher) {family : List Bool → List Bool → List Bool}
  (hprf : PseudorandomFunction family) {ctLen : ℕ → ℕ}
  (hctPoly : ComputableInPolyTime ctLen encUnary encUnary)
  (hctMono : StrictMono ctLen) (hctLen : ∀ n, E.CiphertextLength n (ctLen n))
include hctMono

/-- **Encrypt-then-MAC with reindexed `prfMAC` is `AuthenticatedEncryption`** ([BonehShoup2023],
Theorem 6.2 + Theorem 9.2). -/
theorem authenticatedEncryption_encryptThenMAC_prfMAC (hcpa : E.INDCPA) :
    (encryptThenMAC E ((prfMAC family hprf.polyTime).reindex ctLen hctPoly)
      hctLen).AuthenticatedEncryption :=
  authenticatedEncryption_encryptThenMAC E
    ((prfMAC family hprf.polyTime).reindex ctLen hctPoly) hctLen hcpa
    (hprf.sufCma_prfMAC.reindex hctPoly hctMono)

/-- **Encrypt-then-MAC with reindexed `prfMAC` is `INDCCA`**. -/
theorem indcca_encryptThenMAC_prfMAC (hcpa : E.INDCPA) :
    (encryptThenMAC E ((prfMAC family hprf.polyTime).reindex ctLen hctPoly) hctLen).INDCCA :=
  (authenticatedEncryption_encryptThenMAC_prfMAC E hprf hctPoly hctMono hctLen hcpa).indcca

/-- **One-time Encrypt-then-MAC with reindexed `prfMAC` is `OneTimeAuthenticatedEncryption`**. -/
theorem oneTimeAuthenticatedEncryption_encryptThenMAC_prfMAC (hcpa : E.OneTimeINDCPA) :
    (encryptThenMAC E ((prfMAC family hprf.polyTime).reindex ctLen hctPoly)
      hctLen).OneTimeAuthenticatedEncryption :=
  oneTimeAuthenticatedEncryption_encryptThenMAC E
    ((prfMAC family hprf.polyTime).reindex ctLen hctPoly) hctLen hcpa
    (hprf.oneTimeSUFCMA_prfMAC.reindex hctPoly hctMono)

/-- **One-time Encrypt-then-MAC with reindexed `prfMAC` is `OneTimeINDCCA`**. -/
theorem oneTimeINDCCA_encryptThenMAC_prfMAC (hcpa : E.OneTimeINDCPA) :
    (encryptThenMAC E ((prfMAC family hprf.polyTime).reindex ctLen hctPoly)
      hctLen).OneTimeINDCCA :=
  (oneTimeAuthenticatedEncryption_encryptThenMAC_prfMAC E hprf hctPoly hctMono hctLen
    hcpa).oneTimeINDCCA

end ETMPrfMAC

/-! ### Concrete Non-Vacuous PRF-Based Cipher (Boneh–Shoup Example 5.2 & Theorem 5.2) -/

private theorem prfCipher_pad_len {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} {k r msg : List Bool} (hk : k ∈ (BitString.uniformList n).support)
    (hr : r ∈ (BitString.uniformList n).support) (hmsg : msg.length = n) :
    r.length = n ∧ (family k r).length = n ∧
      (r ++ List.zipWith xor (family k r) msg).length = 2 * n := by
  have hkLen := BitString.length_of_mem_support_uniformList hk
  have hrLen := BitString.length_of_mem_support_uniformList hr
  have hpadLen := (hlen k r (hrLen.trans hkLen.symm)).trans hkLen
  exact ⟨hrLen, hpadLen, by
    simp only [List.length_append, List.length_zipWith, hrLen, hpadLen, hmsg, min_self]
    lia⟩

section PRFCipherDef

variable (family : List Bool → List Bool → List Bool)
  (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
    (encProd encBits encBits) encBits)
  (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)

/-- **Randomized PRF-based symmetric cipher** ([BonehShoup2023], Section 5.4.1, Example 5.2 and
Theorem 5.2, printed pp. 183–189): outputs `r ++ List.zipWith xor (family k r) msg`. -/
noncomputable def prfCipher : SymmetricCipher where
  keyGen n := BitString.sampleList n
  encrypt n k msg := do
    let r ← BitString.sampleList n
    return (r ++ List.zipWith xor (family k r) msg)
  decrypt n k ct :=
    if ct.length == 2 * n then some (List.zipWith xor (family k (ct.take n)) (ct.drop n)) else none
  ctSpace n ct := ct.length == 2 * n
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp_all
  keyGen_ppt := by realize_ppt
  encrypt_ppt := by realize_ppt
  decrypt_polyTime := by realize_ppt
  decrypt_encrypt := fun n k hk msg hmsg ct hct => by
    rw [BitString.eval_sampleList] at hk
    supp_cases hct [BitString.eval_sampleList] with ⟨r, hr, rfl⟩
    obtain ⟨hrLen, hpadLen, hctLen⟩ := prfCipher_pad_len hlen hk hr hmsg
    simp [hctLen, List.take_left' hrLen, List.drop_left' hrLen,
      BitString.zipWith_xor_self_left (family k r) msg (hpadLen.trans hmsg.symm)]

/-- Every supported ciphertext of `prfCipher family hpoly hlen` on an `n`-bit plaintext has length
`2 * n`. -/
theorem prfCipher_ciphertext_length (n : ℕ) :
    (prfCipher family hpoly hlen).CiphertextLength n (2 * n) := fun k hk msg hmsg ct hct => by
  dsimp only [prfCipher] at hk hct
  rw [BitString.eval_sampleList] at hk
  supp_cases hct [BitString.eval_sampleList] with ⟨r, hr, rfl⟩
  exact (prfCipher_pad_len hlen hk hr hmsg).2.2

end PRFCipherDef

/-! #### CPA-to-PRF Reduction and Game Hops for Theorem 5.2 -/

/-- Open stateful handler simulating the CPA oracle of `prfCipher` inside the PRF distinguishing
experiment ([BonehShoup2023], Section 5.4.1, Theorem 5.2, Figure 5.1, printed pp. 185–186). -/
noncomputable def cpaToPrfHandler (n : ℕ) (bit : Bool) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Unit) (List Bool) :=
  fun _ =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if (m0.length == n) && (m1.length == n) then do
      let msg := if bit then m1 else m0
      let r ← ProbOracleComp.sample (BitString.sampleList n)
      (fun pad => (r ++ List.zipWith xor pad msg, ())) <$>
        (List.take n <$> ProbOracleComp.query ((), r))
    else pure ([], ())

/-- CPA-to-PRF reduction `cpaToPrfDistinguisher` ([BonehShoup2023], Section 5.4.1, Theorem 5.2,
Figure 5.1, printed pp. 185–186). -/
noncomputable def cpaToPrfDistinguisher (adversary : OracleDistinguisher) (bit : Bool) :
    OracleDistinguisher :=
  fun n _ =>
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (cpaToPrfHandler n bit))
      (adversary n [])).run ()

/-- `cpaToPrfDistinguisher` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_cpaToPrfDistinguisher {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool (cpaToPrfDistinguisher adversary bit) := by
  have hrun : IsOraclePPTOn (Operation := Unit)
      (encProd encUnary encBits) (encProd encBool (encFinEnum Unit))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (cpaToPrfHandler caller.1 bit))
          (adversary caller.1 [])).run ()) := by
    apply hadversary.run_interpret_preprocess_open (operationEncoding := encFinEnum Unit)
      (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
      (initial := fun _ => ()) (resources := fun caller _ => 2 * caller.1 + 2)
      (by realize_ppt) (by cases bit <;> realize_ppt [cpaToPrfHandler]) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt)
    intro caller request _ _ result hresult
    supp_cases hresult [cpaToPrfHandler, mem_supportWith_sample, BitString.eval_sampleList] with
      ⟨-, r, hr, _, ⟨rawPad, -, rfl⟩, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · have hrLen := BitString.length_of_mem_support_uniformList hr
      have hpadTake := List.length_take_le caller.1 rawPad
      simp only [List.length_append, List.length_zipWith, hrLen]
      exact ⟨trivial, by lia, Nat.le_add_right _ _⟩
    · exact ⟨trivial, by simp, Nat.le_add_right _ _⟩
  realize_ppt [cpaToPrfDistinguisher]

/-- `cpaToPrfDistinguisher adversary bit` in `prfRealGame id family` matches `adversary` in
`(prfCipher family hpoly hlen).cpaGame` ([BonehShoup2023], Theorem 5.2, Game 0). -/
theorem eval_prfRealGame_cpaToPrfDistinguisher (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary bit) n) =
      ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary bit n) := by
  have hkeyGen : (prfCipher family hpoly hlen).keyGen = BitString.sampleList := rfl
  simp only [prfRealGame, id_eq, ProbOracleComp.run, SymmetricCipher.cpaGame, symmetricCPAGameOn,
    cpaToPrfDistinguisher, hkeyGen, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [BitString.eval_sampleList] at hk
  refine runWith_unit_map_fst_eq_evalWith _ _ (fun ⟨⟨⟩, payload⟩ => ?_) (adversary n [])
  unfold cpaToPrfHandler symmetricCPAReplyOn
  dsimp only [prfCipher, StateT.run]
  by_cases hlenEq : ((undelimit payload).length == n && (dropDelimited payload).length == n) = true
  · simp only [hlenEq, ↓reduceIte, runWith_norm, pmf_norm, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    obtain ⟨hrLen, hpadLen, -⟩ := prfCipher_pad_len hlen hk hr
      (List.length_replicate (n := n) (a := false))
    simp [prfOracle, hrLen, List.take_of_length_le hpadLen.le]
  · simp [hlenEq, runWith_norm, pmf_norm]

private structure PRFCipherBadState where
  cache : List (List Bool × List Bool)
  bad : Bool

private def PRFCipherBadState.cacheLens :
    StateLens PRFCipherBadState (List (List Bool × List Bool)) :=
  ⟨(·.cache), fun s c => { s with cache := c }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private def PRFCipherBadState.badLens : StateLens PRFCipherBadState Bool :=
  ⟨(·.bad), fun s b => { s with bad := b }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private noncomputable def prfCipherFaithfulStep (n : ℕ) (bit : Bool)
    (request : Unit × List Bool) (st : PRFCipherBadState) : PMF (List Bool × PRFCipherBadState) :=
  let m0 := undelimit request.2
  let m1 := dropDelimited request.2
  if (m0.length == n) && (m1.length == n) then do
    let r ← BitString.uniformList n
    (PRFCipherBadState.cacheLens.zoom (memoize (fun _ => BitString.uniformList n) r) st).map
      fun res => (r ++ List.zipWith xor (res.1.take n) (if bit then m1 else m0),
        { res.2 with bad := (st.cache.lookup r).isSome })
  else PMF.pure ([], { st with bad := false })

private noncomputable def prfCipherForgetfulStep (n : ℕ) (bit : Bool)
    (request : Unit × List Bool) (st : PRFCipherBadState) : PMF (List Bool × PRFCipherBadState) :=
  let m0 := undelimit request.2
  let m1 := dropDelimited request.2
  if (m0.length == n) && (m1.length == n) then do
    let r ← BitString.uniformList n
    (BitString.uniformList n).map fun pad =>
      (r ++ List.zipWith xor (pad.take n) (if bit then m1 else m0),
        ⟨(r, pad) :: st.cache, (st.cache.lookup r).isSome⟩)
  else PMF.pure ([], ⟨st.cache, false⟩)

private noncomputable def prfCipherOTPOracle (n : ℕ) (request : Unit × List Bool) :
    StateT Unit PMF (List Bool) :=
  fun _ =>
    if ((undelimit request.2).length == n) && ((dropDelimited request.2).length == n) then do
      let r ← BitString.uniformList n
      (BitString.uniformList n).map fun pad => (r ++ pad, ())
    else PMF.pure ([], ())

private theorem eval_prfIdealGame_cpaToPrfDistinguisher (adversary : OracleDistinguisher)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary bit) n) =
      (ProbOracleComp.runWith (PRFCipherBadState.badLens.latch (prfCipherFaithfulStep n bit))
        (adversary n []) ⟨[], false⟩).map Prod.fst := by
  rw [prfIdealGame_eq_cached]
  simp only [cpaToPrfDistinguisher, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, PMF.map_comp]
  have hsim := ProbOracleComp.runWith_run_interpret_map (cpaToPrfHandler n bit)
    (fun req s => ProbComp.eval (cachedRandomFunctionOracle (·.length == n) n req.2 s))
    (fun q cache =>
      (prfCipherFaithfulStep n bit q ⟨cache, false⟩).map (Prod.map id PRFCipherBadState.cache))
    (fun _ => ()) id
    (fun ⟨⟨⟩, payload⟩ cache => by
      unfold cpaToPrfHandler prfCipherFaithfulStep
      dsimp only [StateT.run, id_eq]
      by_cases hlenEq :
          ((undelimit payload).length == n && (dropDelimited payload).length == n) = true
      · simp only [hlenEq, ↓reduceIte, runWith_norm, BitString.eval_sampleList, StateLens.zoom,
          PRFCipherBadState.cacheLens, Prod.map_apply, id_eq, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        simp only [cachedRandomFunctionOracle, cachedSamplerOracle, beq_iff_eq,
          BitString.length_of_mem_support_uniformList hr, ↓reduceIte, ProbComp.eval_memoize,
          BitString.eval_sampleList]
      · simp [hlenEq, runWith_norm])
    (adversary n []) []
  have hdrop := PRFCipherBadState.badLens.runWith_latch_map (prfCipherFaithfulStep n bit)
    (fun q cache =>
      (prfCipherFaithfulStep n bit q ⟨cache, false⟩).map (Prod.map id PRFCipherBadState.cache))
    PRFCipherBadState.cache (fun _ _ => rfl) (fun _ ⟨_, _⟩ hb => hb ▸ rfl)
    (adversary n []) ⟨[], false⟩
  have h1 := congrArg (PMF.map fun x => x.1.1) hsim
  have h2 := congrArg (PMF.map Prod.fst) hdrop
  simp only [PMF.map_comp, Function.comp_def, id_eq] at h1 h2 ⊢
  exact h1.trans h2.symm

private theorem run_prfCipherForgetfulStep_map_fst (adversary : OracleDistinguisher)
    (bit : Bool) (n : ℕ) (st : PRFCipherBadState) :
    (ProbOracleComp.runWith (PRFCipherBadState.badLens.latch (prfCipherForgetfulStep n bit))
        (adversary n []) st).map Prod.fst =
    (ProbOracleComp.runWith (prfCipherOTPOracle n) (adversary n []) ()).map Prod.fst := by
  have hsim := PRFCipherBadState.badLens.runWith_latch_map (prfCipherForgetfulStep n bit)
    (prfCipherOTPOracle n) (fun _ => ()) (fun _ _ => rfl)
    (fun ⟨⟨⟩, payload⟩ s _ => by
      unfold prfCipherForgetfulStep prfCipherOTPOracle
      by_cases hlenEq :
          ((undelimit payload).length == n && (dropDelimited payload).length == n) = true
      · simp only [hlenEq, ↓reduceIte, Prod.map_apply, id_eq, pmf_norm]
        simp only [Bool.and_eq_true, beq_iff_eq] at hlenEq
        have hmsgLen : (if bit then dropDelimited payload else undelimit payload).length = n := by
          cases bit <;> simp [hlenEq]
        congr 1 with r : 1
        simpa [PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map fun otp => (r ++ otp, ()))
            (BitString.uniformList_map_take_zipWith_xor hmsgLen)
      · simp [hlenEq])
    (adversary n []) st
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id_eq] using
    congrArg (PMF.map Prod.fst) hsim

private theorem identicalUntilBad_prfCipherStep (n : ℕ) (bit : Bool) :
    ProbOracleComp.IdenticalUntilBad
      (PRFCipherBadState.badLens.latch (prfCipherFaithfulStep n bit))
      (PRFCipherBadState.badLens.latch (prfCipherForgetfulStep n bit))
      PRFCipherBadState.badLens.Bad := by
  refine PRFCipherBadState.badLens.probIdenticalUntilBad_latch _ _
    fun request st _ _ st' hst' => ?_
  unfold prfCipherFaithfulStep prfCipherForgetfulStep
  by_cases hlenEq :
      ((undelimit request.2).length == n && (dropDelimited request.2).length == n) = true
  · simp only [hlenEq, ↓reduceIte, Probability.PMF.monad_bind_eq_bind, PMF.bind_apply]
    refine tsum_congr fun r => congrArg (_ * ·) ?_
    cases hlookup : st.cache.lookup r with
    | some _ =>
      refine ((PMF.apply_eq_zero_iff _ _).mpr fun hx => ?_).trans
        ((PMF.apply_eq_zero_iff _ _).mpr fun hx => ?_).symm <;>
      · supp_cases hx with ⟨_, -, _, hbad⟩
        exact Bool.false_ne_true (hst'.symm.trans (congrArg PRFCipherBadState.bad hbad).symm)
    | none =>
      rw [PRFCipherBadState.cacheLens.zoom_memoize_of_none _ r st hlookup]
      simp [PRFCipherBadState.cacheLens, PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
  · simp [hlenEq]

private theorem step_bad_prfCipherForgetfulStep_le (n : ℕ) (bit : Bool)
    (request : Unit × List Bool) (st : PRFCipherBadState) :
    (prfCipherForgetfulStep n bit request st).toOuterMeasure
        {x | PRFCipherBadState.badLens.Bad x.2} ≤
      (st.cache.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
  unfold prfCipherForgetfulStep
  by_cases hlenEq :
      ((undelimit request.2).length == n && (dropDelimited request.2).length == n) = true
  · simp only [hlenEq, ↓reduceIte, Probability.PMF.monad_bind_eq_bind]
    refine (Probability.PMF.toOuterMeasure_bind_failure_le
      (BitString.uniformList n) _ {r : List Bool | (st.cache.lookup r).isSome = false}
      {x : List Bool × PRFCipherBadState | PRFCipherBadState.badLens.Bad x.2} 0
      fun r _ hr => nonpos_iff_eq_zero.mpr <|
        (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
          Set.disjoint_left.mpr fun x hx hbad => by
            supp_cases hx
            exact Bool.false_ne_true (hr.symm.trans hbad)).trans ?_
    rw [show {r : List Bool | (st.cache.lookup r).isSome = false}ᶜ =
        {r : List Bool | (st.cache.lookup r).isSome = true} from Set.ext fun _ => by simp,
      add_zero]
    exact BitString.toOuterMeasure_lookup_uniformList_le n st.cache
  · simp [hlenEq, StateLens.Bad, PRFCipherBadState.badLens]

private theorem advantage_prfIdealGame_prfCipherOTPOracle_le (adversary : OracleDistinguisher)
    (bit : Bool) (n Q : ℕ) (hq : (adversary n []).IsQueryBounded Q) :
    (Game.advantage
      (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary bit) n))
      ((ProbOracleComp.runWith (prfCipherOTPOracle n) (adversary n []) ()).map Prod.fst) : ℝ) ≤
      (Q : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  rw [eval_prfIdealGame_cpaToPrfDistinguisher,
    ← run_prfCipherForgetfulStep_map_fst adversary bit n ⟨[], false⟩]
  set δ : ℝ≥0∞ := (1 : ℝ≥0∞) / 2 ^ n
  until_bad using (identicalUntilBad_prfCipherStep n bit).symm
  have hbad := PRFCipherBadState.badLens.toOuterMeasure_latch_le
    (step := prfCipherForgetfulStep n bit)
    (fun _ => 1) (fun st => (st.cache.length : ℝ≥0∞) * δ) δ
    (fun q st _ => by
      simpa only [Nat.cast_one, one_mul] using step_bad_prfCipherForgetfulStep_le n bit q st)
    (fun q st _ x hx _ => by
      unfold prfCipherForgetfulStep at hx
      by_cases hlen : ((undelimit q.2).length == n && (dropDelimited q.2).length == n) = true
      · supp_cases hx [hlen]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, le_rfl]
      · supp_cases hx [hlen, Bool.false_eq_true]
        exact le_add_of_nonneg_right zero_le)
    hq hq (s := ⟨[], false⟩) rfl
  simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add, δ] at hbad
  ennreal_to_real at hbad
  exact hbad.trans_eq (by ring)

/-- **Quantitative IND-CPA security bound for `prfCipher`** ([BonehShoup2023], Section 5.4.1,
Theorem 5.2, equation (5.5), pp. 184–189, with union-bound collision term `2 * Q^2 / 2^n`). -/
theorem advantage_cpaGame_prfCipher_le (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (adversary : OracleDistinguisher) (n Q : ℕ) (hq : (adversary n []).IsQueryBounded Q) :
    (Game.advantage
      (ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary false n))
      (ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary false) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary true) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary true) n)) : ℝ) +
      2 * (Q : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  rw [← eval_prfRealGame_cpaToPrfDistinguisher family hpoly hlen adversary false n,
    ← eval_prfRealGame_cpaToPrfDistinguisher family hpoly hlen adversary true n]
  game_trans using [le_rfl,
    advantage_prfIdealGame_prfCipherOTPOracle_le adversary false n Q hq,
    advantage_prfIdealGame_prfCipherOTPOracle_le adversary true n Q hq, le_rfl]

/-- **Any secure `PseudorandomFunction` yields an `INDCPA`-secure `prfCipher`** ([BonehShoup2023],
Section 5.4.1, Example 5.2 and Theorem 5.2, printed pp. 183–189). -/
theorem PseudorandomFunction.indcpa_prfCipher
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfCipher family hprf.polyTime hprf.length_eq).INDCPA := by
  intro adversary hadversary
  obtain ⟨cq, dq, hqbounds⟩ := hadversary.query_bounds
  let Q : ℕ → ℕ := fun n => cq * (n + 2) ^ dq
  have hq (n : ℕ) : (adversary n []).IsQueryBounded (Q n) := by
    simpa only [Q, List.length_nil, Nat.add_zero] using (hqbounds n []).1
  have _ (b : Bool) := hprf.secure (cpaToPrfDistinguisher adversary b)
    (isOraclePPT_cpaToPrfDistinguisher hadversary b)
  negligible using fun n =>
    advantage_cpaGame_prfCipher_le family hprf.polyTime hprf.length_eq adversary n (Q n) (hq n)

/-! #### End-to-End Non-Vacuous PRF Encrypt-then-MAC Instance -/

/-- **Concrete PRF-based Encrypt-then-MAC cipher** combining `prfCipher` with
`(prfMAC family hpoly).reindex (fun n => 2 * n) _`. -/
noncomputable def prfEncryptThenMAC (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length) :
    SymmetricCipher :=
  encryptThenMAC (prfCipher family hpoly hlen)
    ((prfMAC family hpoly).reindex (fun n => 2 * n) (by fun_prop))
    (prfCipher_ciphertext_length family hpoly hlen)

/-- **End-to-end non-vacuity of `authenticatedEncryption_encryptThenMAC`**: any secure
`PseudorandomFunction` yields `AuthenticatedEncryption` for `prfEncryptThenMAC`. -/
theorem PseudorandomFunction.authenticatedEncryption_prfEncryptThenMAC
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfEncryptThenMAC family hprf.polyTime hprf.length_eq).AuthenticatedEncryption :=
  authenticatedEncryption_encryptThenMAC_prfMAC (prfCipher family hprf.polyTime hprf.length_eq)
    hprf (by fun_prop) (strictMono_mul_left_of_pos two_pos)
    (prfCipher_ciphertext_length family hprf.polyTime hprf.length_eq) hprf.indcpa_prfCipher

/-- **End-to-end non-vacuity of `indcca_encryptThenMAC`**: any secure `PseudorandomFunction`
yields `INDCCA` for `prfEncryptThenMAC`. -/
theorem PseudorandomFunction.indcca_prfEncryptThenMAC
    {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfEncryptThenMAC family hprf.polyTime hprf.length_eq).INDCCA :=
  hprf.authenticatedEncryption_prfEncryptThenMAC.indcca

end Cslib.Crypto
