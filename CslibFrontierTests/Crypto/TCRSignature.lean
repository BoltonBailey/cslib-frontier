/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.TCRSignature.ManyTime
import CslibFrontierTests.Crypto.KeyedHashFixture

/-!
# Tests for `IndexedSignatureScheme.double` and `TCRSignature`

Provides concrete execution checks for `IndexedSignatureScheme.double`, `TCRSignature.otsMsg`,
`TCRSignature.otsMsg_inj`, `TCRSignature.scheme`, and `TCRSignature.wordScheme`, verifies canonical
public-key and signature framing (`TCRSignature.verify_eq_true_iff`, rejection of non-unary key
prefixes, delimiter-malleated signatures, and unterminated bitstrings), proves that
`TCRSignature.scheme S zeroKeyedHashFamily` is never `IndexedEUFCMA` for a constant hash family
`zeroKeyedHashFamily` via an explicit 1-query strict oracle-PPT indexed forger winning with
probability `1` at every security parameter `n` (confirming that `H.TargetCollisionResistant` is
essential even when `S` is `OneTimeEUFCMA`), and checks the public security endpoints through
`OneWayPermutation.exists_eufCMA`.
-/

namespace CslibFrontierTests.Crypto.TCRSignature

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete checks for `IndexedSignatureScheme.double` -/

/-- Toy deterministic capacity-`1` indexed scheme whose valid signatures at index `0` have length
`pk.length + msg.length`. -/
noncomputable def lengthIdxOne : IndexedSignatureScheme where
  capacity _ := 1
  keyGen n := pure (List.replicate n false, List.replicate n false)
  sign sk u msg := pure (if u == 0 then sk ++ msg else [])
  verify pk u msg sig := (u == 0) && (sig.length == pk.length + msg.length)
  capacity_polyTime := .const 1
  keyGen_ppt :=
    (((ComputableInPolyTime.bitsReplicate false).prod
      (ComputableInPolyTime.bitsReplicate false)).of_enc_eq fun _ => rfl).isPPTOn
  sign_ppt := by
    let encIn := encProd encBits (encProd encUnary encBits)
    have hsk := ComputableInPolyTime.fst encBits (encProd encUnary encBits)
    have hrest := ComputableInPolyTime.snd encBits (encProd encUnary encBits)
    have hu := hrest.fst'
    have hmsg := hrest.snd'
    have hcond := ComputableInPolyTime.unary_beq hu (.const 0)
    have happ := ComputableInPolyTime.bitsAppend hsk hmsg
    exact ((hcond.ite happ (.const (encIn := encIn) (encOut := encBits) [])).of_enc_eq
      fun _ => rfl).isPPTOn
  verify_polyTime := by
    let encRest := encProd encUnary (encProd encBits encBits)
    have hpkLen :=
      (ComputableInPolyTime.fst encBits encRest).trans ComputableInPolyTime.length_bits
    have hrest := ComputableInPolyTime.snd encBits encRest
    have hu := hrest.fst'
    have hmsgLen := hrest.snd'.fst'.trans ComputableInPolyTime.length_bits
    have hsigLen := hrest.snd'.snd'.trans ComputableInPolyTime.length_bits
    exact ((ComputableInPolyTime.unary_beq hu (.const 0)).bool_and'
      (hsigLen.unary_beq (hpkLen.unary_add' hmsgLen))).of_enc_eq fun _ => rfl
  verify_sign n keys hkeys u hu msg sig hsig := by
    have hu0 : u = 0 := by omega
    subst hu0
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys
    simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp

/-- Capacity-`2` doubled scheme built from `lengthIdxOne`. -/
noncomputable abbrev lengthIdxTwo : IndexedSignatureScheme :=
  lengthIdxOne.double (fun _ => le_rfl)

example (n : ℕ) : lengthIdxTwo.capacity n = 2 := rfl

/-- Bundled public key pairing a 1-bit slot-`0` key with a 2-bit slot-`1` key. -/
def sampleDoublePk : List Bool :=
  encProd encBits encBits ([false], [false, false])

-- Slot 0 accepts length `1 + 1 = 2` and rejects slot 1's length `2 + 1 = 3`:
example : lengthIdxTwo.verify sampleDoublePk 0 [true] [false, true] = true := by
  decide +kernel

example : lengthIdxTwo.verify sampleDoublePk 0 [true] [false, false, true] = false := by
  decide +kernel

-- Slot 1 accepts length `2 + 1 = 3` and rejects slot 0's length `1 + 1 = 2`:
example : lengthIdxTwo.verify sampleDoublePk 1 [true] [false, false, true] = true := by
  decide +kernel

example : lengthIdxTwo.verify sampleDoublePk 1 [true] [false, true] = false := by
  decide +kernel

-- Every index `u ≥ 2` is rejected:
example : lengthIdxTwo.verify sampleDoublePk 2 [true] [false, true] = false := by
  decide +kernel

/-! ### Concrete checks for `TCRSignature` -/

/-- Toy deterministic one-time signature scheme checking `pk.length == msg.length` and
`sig.length == msg.length`. -/
noncomputable def lengthOneTime : SignatureScheme where
  keyGen n := pure (List.replicate n false, List.replicate n false)
  sign _ msg := pure msg
  verify pk msg sig := (pk.length == msg.length) && (sig.length == msg.length)
  keyGen_ppt :=
    (((ComputableInPolyTime.bitsReplicate false).prod
      (ComputableInPolyTime.bitsReplicate false)).of_enc_eq fun _ => rfl).isPPTOn
  sign_ppt := (ComputableInPolyTime.snd encBits encBits).isPPTOn
  verify_polyTime := by
    let encRest := encProd encBits encBits
    have hpkLen :=
      (ComputableInPolyTime.fst encBits encRest).trans ComputableInPolyTime.length_bits
    have hrest := ComputableInPolyTime.snd encBits encRest
    have hmsgLen := hrest.fst'.trans ComputableInPolyTime.length_bits
    have hsigLen := hrest.snd'.trans ComputableInPolyTime.length_bits
    exact ((hpkLen.unary_beq hmsgLen).bool_and'
      (hsigLen.unary_beq hmsgLen)).of_enc_eq fun _ => rfl
  verify_sign n keys hkeys msg hmsg sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsig
    subst hkeys
    subst hsig
    simp [hmsg]

example :
    ([true, false] : List Bool) = [true, false] ∧
      ([false, true, true] : List Bool) = [false, true, true] :=
  TCRSignature.otsMsg_inj zeroKeyedHashFamily (n := 2)
    (k₁ := [true, false]) (k₂ := [true, false])
    (d₁ := [false, true, true]) (d₂ := [false, true, true])
    rfl rfl rfl rfl rfl

/-- Sample public key at `n = 2` for `TCRSignature.scheme lengthOneTime zeroKeyedHashFamily`. -/
def sampleTcrPk : List Bool :=
  encProd encUnary encBits
    (2, List.replicate (TCRSignature.otsParam zeroKeyedHashFamily 2) false)

/-- Sample signature at `n = 2` with hash key `[true, false]` under `lengthOneTime` and
`zeroKeyedHashFamily`. -/
def sampleTcrSig : List Bool :=
  let m := TCRSignature.otsMsg zeroKeyedHashFamily 2 [true, false] [false, false, false]
  encProd encBits encBits ([true, false], m)

-- Messages `[]`, `[true]`, and `[true, false, true, true, false]` verify at `u = 0`:
example :
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 0 [] sampleTcrSig = true := by
  decide +kernel

example :
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 0 [true] sampleTcrSig = true := by
  decide +kernel

example :
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify sampleTcrPk 0
      [true, false, true, true, false] sampleTcrSig = true := by
  decide +kernel

-- Rejected at index `u = 1`:
example :
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 1 [true] sampleTcrSig = false := by
  decide +kernel

-- Rejected when the hash key length differs from `zeroKeyedHashFamily.keyLen 2 = 2`:
example :
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify sampleTcrPk 0 [true]
      (encProd encBits encBits
        ([true],
          TCRSignature.otsMsg zeroKeyedHashFamily 2 [true, false] [false, false, false])) =
      false := by
  decide +kernel

-- Rejected when the inner one-time signature is empty:
example :
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify sampleTcrPk 0 [true]
      (encProd encBits encBits ([true, false], [])) = false := by
  decide +kernel

/-! ### Canonical public-key and signature framing checks -/

/-- Any two accepted `(pk, sig)` pairs with identical decoded components under `keyDecoder` and
`sigDecoder` are equal as bit words. -/
theorem eq_of_verify_eq_true_of_decode_eq (S : SignatureScheme) (H : KeyedHashFamily)
    {pk pk' : List Bool} {u : ℕ} {msg sig sig' : List Bool}
    (hv : TCRSignature.verify S H pk u msg sig = true)
    (hv' : TCRSignature.verify S H pk' u msg sig' = true)
    (hpk : TCRSignature.keyDecoder.decode pk = TCRSignature.keyDecoder.decode pk')
    (hsig : TCRSignature.sigDecoder.decode sig = TCRSignature.sigDecoder.decode sig') :
    pk = pk' ∧ sig = sig' := by
  obtain ⟨_, n, otvk, k, ots, rfl, rfl, _, _⟩ :=
    (TCRSignature.verify_eq_true_iff S H pk u msg sig).mp hv
  obtain ⟨_, n', otvk', k', ots', rfl, rfl, _, _⟩ :=
    (TCRSignature.verify_eq_true_iff S H pk' u msg sig').mp hv'
  simp only [TCRSignature.keyDecoder.decode_enc,
    TCRSignature.sigDecoder.decode_enc] at hpk hsig
  exact ⟨congrArg (encProd encUnary encBits) hpk,
    congrArg (encProd encBits encBits) hsig⟩

/-- Any public key `delimit pfx ++ otvk` whose delimited prefix `pfx` contains a `false` bit
(including `List.replicate n false` for every `1 ≤ n`) is universally rejected by
`TCRSignature.verify`. -/
theorem verify_delimit_of_false_mem_eq_false
    (S : SignatureScheme) (H : KeyedHashFamily)
    {pfx : List Bool} (hfalse : false ∈ pfx) (otvk : List Bool) (u : ℕ) (msg sig : List Bool) :
    TCRSignature.verify S H (delimit pfx ++ otvk) u msg sig = false := by
  rw [Bool.eq_false_iff]
  intro hv
  obtain ⟨_, m, _, _, _, hpk, _, _, _⟩ :=
    (TCRSignature.verify_eq_true_iff S H _ u msg sig).mp hv
  have hu : pfx = List.replicate m true := by
    simpa only [encProd_apply, encUnary_apply, encBits_apply,
      undelimit_delimit_append] using congrArg undelimit hpk
  rw [hu] at hfalse
  exact Bool.false_ne_true (List.eq_of_mem_replicate hfalse)

example (S : SignatureScheme) (H : KeyedHashFamily) {n : ℕ} (hn : 1 ≤ n)
    (otvk : List Bool) (u : ℕ) (msg sig : List Bool) :
    TCRSignature.verify S H (delimit (List.replicate n false) ++ otvk) u msg sig = false :=
  verify_delimit_of_false_mem_eq_false S H (List.mem_replicate.mpr ⟨by omega, rfl⟩) otvk u msg sig

/-- Replace the terminating `false` of `delimit w` with `true`. -/
private def delimitMalleated : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitMalleated w

private theorem delimitMalleated_ne_delimit : ∀ w : List Bool, delimitMalleated w ≠ delimit w
  | [] => by decide
  | b :: w => fun h => by
    simp only [delimitMalleated, delimit_cons, List.cons.injEq, true_and] at h
    exact delimitMalleated_ne_delimit w h

private theorem undelimit_delimitMalleated : ∀ w : List Bool, undelimit (delimitMalleated w) = w
  | [] => rfl
  | b :: w => by
    simp only [delimitMalleated, undelimit_true_cons_cons, undelimit_delimitMalleated w]

private theorem dropDelimited_delimitMalleated :
    ∀ w : List Bool, dropDelimited (delimitMalleated w) = []
  | [] => rfl
  | b :: w => by
    simp only [delimitMalleated, dropDelimited_true_cons_cons, dropDelimited_delimitMalleated w]

/-- Any delimiter-malleated signature `delimitMalleated k` is universally rejected by
`TCRSignature.verify`. -/
theorem verify_delimitMalleated_eq_false
    (S : SignatureScheme) (H : KeyedHashFamily)
    (pk : List Bool) (u : ℕ) (msg k : List Bool) :
    TCRSignature.verify S H pk u msg (delimitMalleated k) = false := by
  have hdec : TCRSignature.sigDecoder.decode (delimitMalleated k) = (k, []) := by
    simp [TCRSignature.sigDecoder, Decoder.pair, Decoder.bits, undelimit_delimitMalleated,
      dropDelimited_delimitMalleated]
  have hne :
      (encProd encBits encBits (TCRSignature.sigDecoder.decode (delimitMalleated k)) ==
        delimitMalleated k) = false := by
    rw [hdec, beq_eq_false_iff_ne]
    simpa [encProd_apply, encBits_apply] using (delimitMalleated_ne_delimit k).symm
  simp only [TCRSignature.verify, hne, Bool.and_false, Bool.false_and]

/-- Unterminated bitstrings `[]` and `[true]` are universally rejected as both public keys and
signatures by `TCRSignature.verify`. -/
theorem verify_malformed_nil_and_singleton_true_eq_false
    (S : SignatureScheme) (H : KeyedHashFamily)
    (pk : List Bool) (u : ℕ) (msg sig : List Bool) :
    TCRSignature.verify S H [] u msg sig = false ∧
      TCRSignature.verify S H [true] u msg sig = false ∧
      TCRSignature.verify S H pk u msg [] = false ∧
      TCRSignature.verify S H pk u msg [true] = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [TCRSignature.verify, TCRSignature.keyDecoder, Decoder.pair, Decoder.unary, Decoder.bits]
  · simp [TCRSignature.verify, TCRSignature.keyDecoder, Decoder.pair, Decoder.unary, Decoder.bits]
  · simp [TCRSignature.verify, TCRSignature.sigDecoder, Decoder.pair, Decoder.bits]
  · simp [TCRSignature.verify, TCRSignature.sigDecoder, Decoder.pair, Decoder.bits]

/-- Permissive toy `SignatureScheme` with empty keys and signatures, used to test canonical
`n = 0` framing `[false] = encProd encUnary encBits (0, []) = encProd encBits encBits ([], [])`
against malformed `[]` and `[true]`. -/
private noncomputable def acceptEmptySig : SignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := .const true
  verify_sign _ _ _ _ _ _ _ := rfl

-- At `n = 0` under `acceptEmptySig`, canonical `[false]` verifies while `[]`, `[true]`, and
-- `delimitMalleated []` are rejected (no aliasing across `[]`, `[true]`, `[false]`):
example :
    TCRSignature.verify acceptEmptySig zeroKeyedHashFamily [false] 0 [] [false] = true ∧
    TCRSignature.verify acceptEmptySig zeroKeyedHashFamily [] 0 [] [false] = false ∧
    TCRSignature.verify acceptEmptySig zeroKeyedHashFamily [true] 0 [] [false] = false ∧
    TCRSignature.verify acceptEmptySig zeroKeyedHashFamily [false] 0 [] [] = false ∧
    TCRSignature.verify acceptEmptySig zeroKeyedHashFamily [false] 0 [] [true] = false ∧
    TCRSignature.verify acceptEmptySig zeroKeyedHashFamily [false] 0 []
      (delimitMalleated []) = false := by
  decide +kernel

-- Concrete negative checks on `lengthOneTime` for both `scheme` and `wordScheme`: non-unary key
-- prefixes (`[false, false]` and `[true, false]`), `delimitMalleated`, and all three short words
-- `[]`, `[true]`, `[false]` are rejected as both public keys and signatures:
example :
    let otvk := List.replicate (TCRSignature.otsParam zeroKeyedHashFamily 2) false
    let badPkAllFalse := delimit [false, false] ++ otvk
    let badPkMixed := delimit [true, false] ++ otvk
    let badSig := delimitMalleated [true, false]
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      badPkAllFalse 0 [true] sampleTcrSig = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      badPkMixed 0 [true] sampleTcrSig = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 0 [true] badSig = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      [] 0 [true] sampleTcrSig = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      [true] 0 [true] sampleTcrSig = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      [false] 0 [true] sampleTcrSig = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 0 [true] [] = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 0 [true] [true] = false ∧
    (TCRSignature.scheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk 0 [true] [false] = false ∧
    (TCRSignature.wordScheme lengthOneTime zeroKeyedHashFamily).verify
      badPkAllFalse [true] sampleTcrSig = false ∧
    (TCRSignature.wordScheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk [true] badSig = false ∧
    (TCRSignature.wordScheme lengthOneTime zeroKeyedHashFamily).verify
      [false] [true] sampleTcrSig = false ∧
    (TCRSignature.wordScheme lengthOneTime zeroKeyedHashFamily).verify
      sampleTcrPk [true] [false] = false := by
  decide +kernel

/-! ### Necessity of `H.TargetCollisionResistant` -/

/-- Explicit 1-query indexed forger against `TCRSignature.scheme S zeroKeyedHashFamily`: asks the
signing oracle to sign `[false]` at index `0` (truncating the reply to `replyBound n`) and reuses
that signature to forge `(0, [true], sig)`. -/
def constHashForger (replyBound : ℕ → ℕ) : IndexedForger :=
  fun n _ => do
    let sig ← List.take (replyBound n) <$>
      ProbOracleComp.query ((), encProd encUnary encBits (0, [false]))
    return (0, [true], sig)

theorem isOraclePPT_constHashForger {replyBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime replyBound encUnary encUnary) :
    IsOraclePPT (encProd encUnary (encProd encBits encBits)) (constHashForger replyBound) := by
  apply IsOraclePPTOn.isOraclePPT
  let In := ℕ × List Bool
  let encIn : In ↪ List Bool := encProd encUnary encBits
  have hn : ComputableInPolyTime (fun p : In => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hquery : IsOraclePPTOn (Operation := Unit) encIn encBits
      (fun p : In => List.take (replyBound p.1) <$>
        ProbOracleComp.query ((), encProd encUnary encBits (0, [false]))) :=
    IsOraclePPTOn.query_take () (.const (encProd encUnary encBits (0, [false]))) (hn.trans hbound)
  have hpost : ComputableInPolyTime (fun q : In × List Bool => (0, [true], q.2))
      (encProd encIn encBits) (encProd encUnary (encProd encBits encBits)) :=
    ((ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.const [true]).prod
        (ComputableInPolyTime.snd encIn encBits))).of_enc_eq fun _ => rfl
  exact (hquery.bind_with (second := fun _ sig => pure (0, [true], sig))
    (hpost.isOraclePPTOn (Operation := Unit))).congr fun _ _ _ _ => rfl

/-- Target collision resistance of `H` is essential in
`SignatureScheme.OneTimeEUFCMA.indexedEUFCMA_tcrSignature`: for **every** signature scheme `S`
(even a `OneTimeEUFCMA` one), instantiating `TCRSignature.scheme S zeroKeyedHashFamily` with the
constant hash family allows `constHashForger` to win `indexedEufCmaGame` with probability `1` at
every `n`. -/
theorem not_indexedEUFCMA_tcrSignature_constHash (S : SignatureScheme) :
    ¬ (TCRSignature.scheme S zeroKeyedHashFamily).IndexedEUFCMA := by
  intro hsec
  obtain ⟨_, _, sigBound, hsigBoundPoly, _, hsigBoundLe⟩ :=
    TCRSignature.exists_ots_bounds S zeroKeyedHashFamily
  let replyBound (n : ℕ) : ℕ := 2 * n + 1 + sigBound n
  have hreplyBoundPoly : ComputableInPolyTime replyBound encUnary encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' .id').unary_add' (.const 1)).unary_add'
      hsigBoundPoly
  have hforger := isOraclePPT_constHashForger hreplyBoundPoly
  have hneg := hsec.negligible (constHashForger replyBound) hforger
  have hone : ∀ n,
      Game.succProbability
        (ProbComp.eval
          ((TCRSignature.scheme S zeroKeyedHashFamily).indexedEufCmaGame
            (constHashForger replyBound) n)) = 1 := by
    intro n
    have heval :
        ProbComp.eval
          ((TCRSignature.scheme S zeroKeyedHashFamily).indexedEufCmaGame
            (constHashForger replyBound) n) = PMF.pure true := by
      simp only [IndexedSignatureScheme.indexedEufCmaGame, TCRSignature.scheme_keyGen,
        TCRSignature.scheme_verify, TCRSignature.keyGen, constHashForger, bind_map_left,
        ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_bind,
        OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
        ProbOracleComp.interpret_query, PMF.bind_bind, PMF.pure_bind]
      have horacle : ∀ otsk : List Bool,
          ProbComp.eval
            (((TCRSignature.scheme S zeroKeyedHashFamily).indexedSigningOracle n
              (encProd encUnary encBits (n, otsk))
              ((), encProd encUnary encBits (0, [false]))).run []) =
          (BitString.uniformList n).bind fun k =>
            (ProbComp.eval
              (S.sign otsk
                (TCRSignature.otsMsg zeroKeyedHashFamily n k
                  (List.replicate (n + 1) false)))).bind
              fun ots => PMF.pure (encProd encBits encBits (k, ots), [(0, [false])]) := by
        intro otsk
        simp only [StateT.run, IndexedSignatureScheme.indexedSigningOracle,
          IndexedSignatureScheme.requestDecoder.decode_enc, TCRSignature.scheme_capacity,
          TCRSignature.scheme_sign, Nat.zero_lt_one, List.map_nil, List.not_mem_nil,
          not_false_eq_true, and_self, ↓reduceIte, TCRSignature.sign,
          TCRSignature.keyDecoder.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure,
          BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, zeroKeyedHashFamily_keyLen,
          zeroKeyedHashFamily_eval]
      calc
        _ = (ProbComp.eval (S.keyGen (TCRSignature.otsParam zeroKeyedHashFamily n))).bind
              (fun _ => PMF.pure true) := by
              refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
              rw [horacle keys.2]
              simp only [PMF.bind_bind, PMF.pure_bind]
              calc
                _ = (BitString.uniformList n).bind (fun _ => PMF.pure true) := by
                      refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
                      have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
                      calc
                        _ = (ProbComp.eval
                              (S.sign keys.2
                                (TCRSignature.otsMsg zeroKeyedHashFamily n k
                                  (List.replicate (n + 1) false)))).bind
                              (fun _ => PMF.pure true) := by
                              refine PMF.bind_congr_on_support _ _ _ fun ots hots => ?_
                              have hmsgLen :
                                  (TCRSignature.otsMsg zeroKeyedHashFamily n k
                                    (List.replicate (n + 1) false)).length =
                                    TCRSignature.otsParam zeroKeyedHashFamily n :=
                                TCRSignature.length_otsMsg zeroKeyedHashFamily n k _
                              have hotsLen : ots.length ≤ sigBound n :=
                                hsigBoundLe n keys hkeys _ hmsgLen ots hots
                              have hsigLen :
                                  (encProd encBits encBits (k, ots)).length ≤ replyBound n := by
                                simp only [length_encProd, encBits_apply, hkLen, replyBound]
                                omega
                              have htake :
                                  (encProd encBits encBits (k, ots)).take (replyBound n) =
                                    encProd encBits encBits (k, ots) :=
                                List.take_of_length_le hsigLen
                              have hv :
                                  S.verify keys.1
                                    (TCRSignature.otsMsg zeroKeyedHashFamily n k
                                      (List.replicate (n + 1) false)) ots = true :=
                                S.verify_sign (TCRSignature.otsParam zeroKeyedHashFamily n) keys
                                  hkeys _ hmsgLen ots hots
                              have hnotContains :
                                  ([(0, [false])] : List (ℕ × List Bool)).contains (0, [true]) =
                                    false := by
                                decide
                              simp only [htake, hnotContains, Bool.not_false, TCRSignature.verify,
                                TCRSignature.keyDecoder.decode_enc,
                                TCRSignature.sigDecoder.decode_enc, beq_self_eq_true,
                                zeroKeyedHashFamily_keyLen, zeroKeyedHashFamily_eval, hkLen, hv,
                                TCRSignature.scheme_capacity, Nat.zero_lt_one, decide_true,
                                Bool.and_self]
                        _ = PMF.pure true := PMF.bind_const _ _
                _ = PMF.pure true := PMF.bind_const _ _
        _ = PMF.pure true := PMF.bind_const _ _
    simp [Game.succProbability, heval]
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (by simpa only [hone] using hneg)

end CslibFrontierTests.Crypto.TCRSignature
