/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.INDCCA2
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.ROMINDCCA2
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.UGROMINDCCA2
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.SupportEval
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Traditional-Leg Pre+Post-Challenge ROM IND-CCA2 Security for CG

This module proves the traditional-leg pre- and post-challenge random-oracle IND-CCA2 security
theorem for the compact nominal-group hybrid KEM combiner CG (`c2priWordContext label`) under
`EncodedGapDH` of the traditional group family and computational `C2PRI` of the post-quantum KEM
([ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, and 6.2.1, and PR `#130` Sections 5.7, 6.1.3
(`EncodedGapDH`), and 6.4.1).

Unlike UG (`qsfWordContext`), CG omits `ct_PQ` from the KDF context and therefore permits a
Phase-2 decapsulation query `(ct_PQ', ct_T*)` with `ct_PQ' ≠ ct_PQ*` to collide with the challenge
KDF input `q*` whenever `kemPQ.decaps n skPQ ct_PQ' = some ss_PQ*`. Reusing the DDH-oracle
simulation machinery of `UGROMINDCCA2.lean` and the shared parameterized lazy-ROM simulator and
algebraic reduction helper of `ROMINDCCA2.lean`, `romSim_phase2_hit_cases` splits any
challenge-query hit into three mutually covering events:
1. a direct `.kdf` query exposing `ss_T*` (solved deterministically by `hybridROMToEncodedGapDH`),
2. a Phase-1 `.decaps` collision on `ct_T*` (bounded by `Q₁(n) / F.order d`), or
3. a Phase-2 `.decaps` query on `(ct_PQ', ct_T*)` with `ct_PQ' ≠ ct_PQ*` and
   `kemPQ.decaps n skPQ ct_PQ' = some ss_PQ*` (captured by the uniform strict-PPT `C2PRI`
   reduction `cgROMToPQC2PRI`).

## Formal-setting deviations from [ConnollyBarnesGrubbs2026]

Relative to [ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, and 6.2.1, and PR `#130` Sections
6.1.3 and 6.4.1:
* **Classical ROM, prime-order group, and approximate scalars:** works in the classical lazy ROM
  (not QROM) over a prime-order `DecodablePrimeOrderGroupFamily`, with honest exponents sampled via
  `F.sampleExp` (within `1 / 2 ^ n` of uniform on `ZMod (F.order d)`, including `0`).
* **PPT setup sampler `setupProb` and leaked-key `WordKEM.C2PRI`:** `EncodedGapDH.cgROMINDCCA2`
  takes a uniform strict-PPT setup sampler `setupProb` matching `setup` (so `cgROMToPQC2PRI` is
  strict PPT and `hDescBound` is derived automatically) and uses the leaked-key `WordKEM.C2PRI`
  game (`c2priGame`, giving the adversary `(pk, sk, ct*, ss*)`) so `cgROMToPQC2PRI` can answer
  hybrid decapsulation queries using `skPQ` without requiring a PQ decapsulation oracle or
  `kemPQ.WellFormed`.
* **Encodings, key format, and game conventions:** uses expanded `(pk, sk)` keys, framed bit-string
  encodings (`encKDFInput`, `encHybridCiphertext`), an infallible closed `WordKEM` `kemPQ`, returns
  `PMF.pure false` when `E.toSharedSecret d ((a * b) • F.generator d) = none`, states two-experiment
  advantage (`Adv_CCA' = 2 * Adv_CCA`), leaves correctness/efficiency unbundled, and provides no
  bridge to `Frameworks.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.cgROMToPQC2PRI`: explicit uniform strict-PPT
  reduction from a CG random-oracle adversary to `WordKEM.C2PRI` of the post-quantum component.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_cgROMToPQC2PRI`: uniform strict-PPT
  certificate for `cgROMToPQC2PRI`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH.cgROMINDCCA2`: traditional-leg
  pre+post-challenge `HybridROMINDCCA2` security of CG (`c2priWordContext label`) from
  `EncodedGapDH` of the traditional group family and `WordKEM.C2PRI` of the post-quantum KEM.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, 6.1.3, and 6.2.1 (commit
  `7f5e2c605c22`) and PR `#130` Sections 5.7, 6.1.3, and 6.4.1 (commit `f66e61012992`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Uniform Strict-PPT Reduction `cgROMToPQC2PRI` & Certificate -/

private theorem contextBindsTradCT_c2pri (label : ℕ → List Bool) :
    ContextBindsTradCT (fun _ _ => True) (c2priWordContext label) := by
  intro n pkPQ pkT ctPQ₁ ctPQ₂ ctT₁ ctT₂ _ _ heq
  simp only [c2priWordContext, List.append_assoc] at heq
  exact List.append_cancel_right heq

/-- Phase-2 decapsulation collision-recording hook passed to `hybridROMLazyHandler` and
`hybridROMFlaggedOracleHandler`. -/
private def cgRecordColl (ctPQStar ssPQStar ctTStar : List Bool)
    (ct : HybridCiphertext (List Bool) (List Bool)) (ssPQ : List Bool)
    (found : Option (List Bool)) : Option (List Bool) :=
  if (ct.trad == ctTStar) && (ssPQ == ssPQStar) && !(ct.pq == ctPQStar) then
    some ct.pq
  else found

/-- Phase-1 caller input for `cgC2PRIPhase1Run`. -/
private structure CGC2PRIPhase1Caller (F : PrimeOrderGroupFamily) where
  chal : C2PRIChallenge
  groupParameters : F.Desc
  bNat : ℕ
  pkT : List Bool

private enc_structure encCGC2PRIPhase1Caller (F : PrimeOrderGroupFamily) :
    CGC2PRIPhase1Caller F where
  chal : encC2PRIChallenge, groupParameters : F.encDesc, bNat : encNat, pkT : encBits

/-- Phase-2 caller input for `cgC2PRIPhase2Run`. -/
private structure CGC2PRIPhase2Caller (F : PrimeOrderGroupFamily) where
  chal : C2PRIChallenge
  groupParameters : F.Desc
  bNat : ℕ
  pkT : List Bool
  ctT : List Bool
  stA : List Bool
  state₁ : Option (List Bool) × List (List Bool × List Bool)
  kStar : List Bool

private enc_structure encCGC2PRIPhase2Caller (F : PrimeOrderGroupFamily) :
    CGC2PRIPhase2Caller F where
  chal : encC2PRIChallenge, groupParameters : F.encDesc, bNat : encNat, pkT : encBits,
  ctT : encBits, stA : encBits,
  state₁ : (encProd (encSilentOption encBits) (encMemoCache encBits encBits)),
  kStar : encBits

/-- Phase-1 lazy-ROM simulation runner inside `cgROMToPQC2PRI`. -/
private noncomputable def cgC2PRIPhase1Run (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (c : CGC2PRIPhase1Caller F.toPrimeOrderGroupFamily) :
    ProbComp (List Bool × (Option (List Bool) × List (List Bool × List Bool))) :=
  let env : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT, none⟩
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ f => f) env))
    (A.phase1 ⟨c.chal.secParam, c.groupParameters, c.chal.pk, c.pkT⟩)).run (none, [])

/-- Phase-2 lazy-ROM simulation runner inside `cgROMToPQC2PRI`. -/
private noncomputable def cgC2PRIPhase2Run (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (c : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) :
    ProbComp (Bool × (Option (List Bool) × List (List Bool × List Bool))) :=
  let env : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT,
      some (encHybridCiphertext ⟨c.chal.ct, c.ctT⟩)⟩
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (hybridROMLazyHandler F elemToSS kemPQ ctx outLen
        (cgRecordColl c.chal.ct c.chal.ss c.ctT) env))
    (A.phase2 ⟨c.chal.secParam, c.stA,
      ⟨c.groupParameters, c.chal.pk, c.pkT, c.chal.ct, c.ctT, c.kStar⟩⟩)).run c.state₁

/-- Explicit uniform strict-PPT `C2PRI` reduction against `kemPQ` extracted from a
`HybridROMCCA2Adversary` against CG: samples `d ← setupProb n`, `aNat, bNat ← F.sampleExp n d`,
simulates the KDF random oracle and hybrid decapsulation lazily using `bNat` and `elemToSS`, and
outputs any Phase-2 colliding PQ ciphertext `ct_PQ' ≠ ct_PQ*` decapsulating to `ss_PQ*`. -/
noncomputable def cgROMToPQC2PRI (F : DecodablePrimeOrderGroupFamily)
    (setupProb : ℕ → ProbComp F.Desc)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (chal : C2PRIChallenge) : ProbComp (List Bool) := do
  let d ← setupProb chal.secParam
  let aNat ← F.sampleExp chal.secParam d
  let bNat ← F.sampleExp chal.secParam d
  let gWord := F.encode d (F.generator d)
  let pkT := F.smul (d, bNat, gWord)
  let ctT := F.smul (d, aNat, gWord)
  let (stA, state₁) ← cgC2PRIPhase1Run F elemToSS kemPQ ctx outLen A ⟨chal, d, bNat, pkT⟩
  let kStar ← BitString.sampleList (outLen chal.secParam)
  let (_, state₂) ← cgC2PRIPhase2Run F elemToSS kemPQ ctx outLen A
    ⟨chal, d, bNat, pkT, ctT, stA, state₁, kStar⟩
  return state₂.1.getD []

private theorem isPPTOn_cgC2PRIPhase1Run {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn (encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (encProd encBits (encProd (encSilentOption encBits) (encMemoCache encBits encBits)))
      (cgC2PRIPhase1Run F elemToSS kemPQ ctx outLen A) := by
  let mkEnv (c : CGC2PRIPhase1Caller F.toPrimeOrderGroupFamily) :
      HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT, none⟩
  have hmk : ComputableInPolyTime mkEnv (encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
      (encHybridROMLazyEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv]
  obtain ⟨g, hgPoly, hg⟩ := hybridROMLazyHandler_growth (encAux := encSilentOption encBits)
    (onDecaps := fun _ _ _ (f : Option (List Bool)) => f) (auxGrowth := fun _ _ => 0)
    hmk ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩ (fun _ _ _ _ _ => Nat.le_add_right _ _)
    helem hEffPQ hctx houtLen
  unfold cgC2PRIPhase1Run
  exact hA.phase1.run_interpret_preprocess_of_bounded_growth
    (input := encCGC2PRIPhase1Caller F.toPrimeOrderGroupFamily)
    (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd (encSilentOption encBits) (encMemoCache encBits encBits))
    (prepare := fun c => ⟨c.chal.secParam, c.groupParameters, c.chal.pk, c.pkT⟩)
    (handler := fun c req st => hybridROMLazyHandler F elemToSS kemPQ ctx outLen
      (fun _ _ (f : Option (List Bool)) => f) (mkEnv c) req st)
    (initial := fun _ => (none, [])) (by realize_ppt)
    (isPPTOn_hybridROMLazyHandler (encAux := encSilentOption encBits) hmk
      (onDecaps := fun _ _ _ (f : Option (List Bool)) => f) (by realize_ppt)
      helem hEffPQ hctx houtLen)
    (ComputableInPolyTime.const (none, [])) (fun _ _ => True) (fun _ => trivial) hgPoly
    (fun c req st _ res hres => ⟨trivial, hg c req st res hres⟩)

private theorem isPPTOn_cgC2PRIPhase2Run {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (encProd encBool (encProd (encSilentOption encBits) (encMemoCache encBits encBits)))
      (cgC2PRIPhase2Run F elemToSS kemPQ ctx outLen A) := by
  let mkEnv (c : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) :
      HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
    ⟨c.chal.secParam, c.groupParameters, c.bNat, c.chal.pk, c.chal.sk, c.pkT,
      some (encHybridCiphertext ⟨c.chal.ct, c.ctT⟩)⟩
  have hmk : ComputableInPolyTime mkEnv (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
      (encHybridROMLazyEnv F.toPrimeOrderGroupFamily) := by realize_ppt [mkEnv]
  have hcoll : ComputableInPolyTime
      (fun q : ((List Bool × List Bool × List Bool) ×
          HybridCiphertext (List Bool) (List Bool)) × List Bool × Option (List Bool) =>
        cgRecordColl q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encBits (encProd encBits encBits)) encHybridCiphertext)
        (encProd encBits (encSilentOption encBits)))
      (encSilentOption encBits) := by realize_ppt [cgRecordColl]
  have hon : ComputableInPolyTime
      (fun p : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily ×
          HybridCiphertext (List Bool) (List Bool) × List Bool × Option (List Bool) =>
        cgRecordColl p.1.chal.ct p.1.chal.ss p.1.ctT p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
        (encProd encHybridCiphertext (encProd encBits (encSilentOption encBits))))
      (encSilentOption encBits) :=
    hcoll.comp
      (g := fun p : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily ×
          HybridCiphertext (List Bool) (List Bool) × List Bool × Option (List Bool) =>
        (((p.1.chal.ct, p.1.chal.ss, p.1.ctT), p.2.1), p.2.2.1, p.2.2.2))
      (by realize_ppt)
  have hauxPoly : PolyBounded
      (fun p : CGC2PRIPhase2Caller F.toPrimeOrderGroupFamily × List Bool =>
        (encProd (encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily) encBits p).length)
      (fun p => p.2.length + 1) :=
    ⟨fun m => m + 1, by fun_prop, fun p => Nat.add_le_add_right (by enc_len) 1⟩
  obtain ⟨g, hgPoly, hg⟩ := hybridROMLazyHandler_growth (encAux := encSilentOption encBits)
    (onDecaps := fun c => cgRecordColl c.chal.ct c.chal.ss c.ctT)
    (auxGrowth := fun _ w => w.length + 1) hmk hauxPoly (fun _ w _ aux hcan => by
      unfold cgRecordColl; split_ifs
      · have hpq : (decHybridCiphertext.decode w).pq.length ≤ w.length := by
          conv_rhs => rw [(beq_iff_eq.mp hcan).symm]
          enc_len [encHybridCiphertext_apply]
        simp only [encSilentOption_some, encBits_apply, List.length_cons]
        omega
      · omega) helem hEffPQ hctx houtLen
  have hHandler := isPPTOn_hybridROMLazyHandler (encAux := encSilentOption encBits)
    (onDecaps := fun c => cgRecordColl c.chal.ct c.chal.ss c.ctT) hmk hon helem hEffPQ hctx houtLen
  have hRes := hA.phase2.run_interpret_preprocess_of_bounded_growth
    (input := encCGC2PRIPhase2Caller F.toPrimeOrderGroupFamily)
    (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd (encSilentOption encBits) (encMemoCache encBits encBits))
    (prepare := fun c => ⟨c.chal.secParam, c.stA,
      ⟨c.groupParameters, c.chal.pk, c.pkT, c.chal.ct, c.ctT, c.kStar⟩⟩)
    (handler := fun c req st => hybridROMLazyHandler F elemToSS kemPQ ctx outLen
      (cgRecordColl c.chal.ct c.chal.ss c.ctT) (mkEnv c) req st)
    (initial := fun c => c.state₁) (by realize_ppt) hHandler
    (encCGC2PRIPhase2Caller_state₁_polyTime F.toPrimeOrderGroupFamily ComputableInPolyTime.id')
    (fun _ _ => True) (fun _ => trivial) hgPoly
    (fun c req st _ res hres => ⟨trivial, hg c req st res hres⟩)
  unfold cgC2PRIPhase2Run
  exact hRes

/-- **Uniform strict-PPT certificate** for `cgROMToPQC2PRI`. -/
theorem isPPTOn_cgROMToPQC2PRI {F : DecodablePrimeOrderGroupFamily}
    {setupProb : ℕ → ProbComp F.Desc} (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn encC2PRIChallenge encBits
      (cgROMToPQC2PRI F setupProb elemToSS kemPQ ctx outLen A) := by
  have _ := F.computableInPolyTime_generator; have _ := F.computableInPolyTime_smul
  have _ := isPPTOn_cgC2PRIPhase1Run helem hEffPQ hctx houtLen hA
  have _ := isPPTOn_cgC2PRIPhase2Run helem hEffPQ hctx houtLen hA
  unfold cgROMToPQC2PRI
  realize_ppt

/-! ### Section 2: Flagged ROM Bridge & Coupled Phase-2 Simulation -/

/-- Deterministic Phase-2 collision-flag update aligned with `hybridROMFlaggedOracleHandler`. -/
private def cgNextFound (F : DecodablePrimeOrderGroupFamily) (kemPQ : WordKEM)
    (n : ℕ) (d : F.Desc) (skPQ ctPQStar ssPQStar ctTStar : List Bool)
    (req : HybridROMOp × List Bool) (found : Option (List Bool)) : Option (List Bool) :=
  match req.1 with
  | .kdf => found
  | .decaps =>
    let ct := decHybridCiphertext.decode req.2
    if (some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩) == some req.2) ||
        !(isCanonicalHybridCT req.2 && kemPQ.ctSpace n ct.pq) then found
    else
      match kemPQ.decaps n skPQ ct.pq with
      | none => found
      | some ssPQ =>
        if F.isElem (d, ct.trad) && (ct.trad == ctTStar) && (ssPQ == ssPQStar) &&
            !(ct.pq == ctPQStar) then
          some ct.pq
        else found

/-- Coupled Phase-2 simulation handler on `Option (List Bool) × List HybridROMSimEntry`: runs
`hybridROMSimHandler` on the table while updating `found` via `cgNextFound`. -/
private noncomputable def cgPairSimHandler (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT ctPQStar ssPQStar ctTStar : List Bool)
    (b : ZMod (F.order d))
    (req : HybridROMOp × List Bool) (st : Option (List Bool) × List HybridROMSimEntry) :
    PMF (List Bool × (Option (List Bool) × List HybridROMSimEntry)) :=
  let found' := cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req st.1
  (ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT
      (some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩)) req st.2).run
    fun q => pure (encodedDDHFunctionOracle F E d b q.2))).map fun (r, t') => (r, (found', t'))

private theorem cgNextFound_preserves_win {F : DecodablePrimeOrderGroupFamily} {kemPQ : WordKEM}
    {n : ℕ} {d : F.Desc} {skPQ ctPQStar ssPQStar ctTStar : List Bool}
    {req : HybridROMOp × List Bool} {found : Option (List Bool)}
    (hprev : ∀ ct', found = some ct' → isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true)
    {ct' : List Bool} (hct' : cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req found =
      some ct') :
    isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true := by
  rcases req with ⟨_ | _, w⟩
  · exact hprev ct' hct'
  · dsimp only [cgNextFound] at hct'
    split_ifs at hct' with hbad
    · exact hprev ct' hct'
    · cases hdPQ : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => simp only [hdPQ] at hct'; exact hprev ct' hct'
      | some ssPQ =>
        simp only [hdPQ] at hct'
        split_ifs at hct' with hhit
        · obtain rfl := Option.some.inj hct'
          simp_all [isC2PRIWin, WordKEM.toKEM]
        · exact hprev ct' hct'

private theorem cgNextFound_isSome_mono {F : DecodablePrimeOrderGroupFamily} {kemPQ : WordKEM}
    {n : ℕ} {d : F.Desc} {skPQ ctPQStar ssPQStar ctTStar : List Bool}
    (req : HybridROMOp × List Bool) {found : Option (List Bool)} (hs : found.isSome = true) :
    (cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req found).isSome = true := by
  rcases req with ⟨_ | _, w⟩
  · exact hs
  · dsimp only [cgNextFound]
    split_ifs
    · exact hs
    · cases kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => exact hs
      | some _ => dsimp only; split_ifs <;> simp [hs]

private theorem cgPairSimHandler_map_cache {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hBind : ContextBindsTradCT (fun _ _ => True) ctx)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT ctPQStar ssPQStar ssTStar : List Bool}
    {a b : ZMod (F.order d)} (hb : b ≠ 0)
    (hss : E.toSharedSecret d ((a * b) • F.generator d) = some ssTStar)
    (req : HybridROMOp × List Bool) (st : Option (List Bool) × List HybridROMSimEntry)
    (hvalid : ∀ e ∈ st.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) :
    (cgPairSimHandler F E elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctPQStar ssPQStar
        (F.encode d (a • F.generator d)) b req st).map
      (Prod.map id fun p => (p.1, simTableToCache F E d b p.2)) =
    hybridROMFlaggedOracleHandler F E kemPQ ctx outLen
      (cgRecordColl ctPQStar ssPQStar (F.encode d (a • F.generator d))) n d pkPQ skPQ pkT b
      (some (encHybridCiphertext ⟨ctPQStar, F.encode d (a • F.generator d)⟩)) req
      (st.1, simTableToCache F E d b st.2) := by
  let ctTStar := F.encode d (a • F.generator d)
  let f' := cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar req st.1
  rw [show (cgPairSimHandler F E elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctPQStar ssPQStar
      ctTStar b req st).map _ = _ by
    simpa only [cgPairSimHandler, f', PMF.map_comp, Function.comp_def, Prod.map_apply,
      id_eq] using congrArg (PMF.map fun p => (p.1, (f', p.2)))
      (hybridROMSimHandler_step_sim (outLen := outLen) helem_eq hNonzero (fun _ _ _ => trivial)
        hBind hb (some (encHybridCiphertext ⟨ctPQStar, ctTStar⟩)) req st.2 hvalid)]
  refine hybridROMFlaggedOracleHandler_eq_map _
    (cgNextFound F kemPQ n d skPQ ctPQStar ssPQStar ctTStar) req st.1 _
    (fun _ h => h ▸ rfl) (fun w h hcond => ?_) (fun w ssPQ U _ h hne hcan hsp hdec hU _ => ?_)
  · subst h
    dsimp only [cgNextFound]
    split_ifs with hbad
    · rfl
    · cases hdecPQ : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => rfl
      | some _ =>
        rcases hcond with h | h | hdecU | ⟨U, hdecU, hssNone⟩ <;>
          simp_all [DecodablePrimeOrderGroupFamily.isElem]
        have hUne : (decHybridCiphertext.decode w).trad ≠ ctTStar := fun heq => by
          have hUa := F.encode_injective d ((F.encode_eq_of_decode_eq_some hdecU).symm.trans heq)
          exact nomatch (by rwa [hUa, smul_smul, mul_comm, hss] at hssNone : some ssTStar = none)
        simp [hUne]
  · subst h
    simp only [cgNextFound, cgRecordColl, beq_false_of_ne hne, hcan, hsp, hdec,
      DecodablePrimeOrderGroupFamily.isElem, hU, Option.isSome_some, Bool.false_or, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    rfl

private theorem cgPairSimHandler_preserves {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT ctPQStar ssPQStar ctTStar : List Bool}
    {b : ZMod (F.order d)} (hb : b ≠ 0) (t₁ : List HybridROMSimEntry)
    (req : HybridROMOp × List Bool) (st : Option (List Bool) × List HybridROMSimEntry)
    (hinv : (∀ e ∈ st.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) ∧
      (∀ ct', st.1 = some ct' → isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true) ∧
      (∀ e ∈ st.2, e ∉ t₁ → e.isDecaps = true → e.wordA = ssPQStar → e.wordB = ctTStar →
        st.1.isSome = true))
    (r : List Bool) (st' : Option (List Bool) × List HybridROMSimEntry)
    (hm : (r, st') ∈ (cgPairSimHandler F E elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT
      ctPQStar ssPQStar ctTStar b req st).support) :
    (∀ e ∈ st'.2, ValidROMSimEntry F E kemPQ ctx n d pkPQ skPQ pkT b e) ∧
      (∀ ct', st'.1 = some ct' → isC2PRIWin (kemPQ.toKEM n) skPQ ctPQStar ssPQStar ct' = true) ∧
      (∀ e ∈ st'.2, e ∉ t₁ → e.isDecaps = true → e.wordA = ssPQStar → e.wordB = ctTStar →
        st'.1.isSome = true) := by
  rcases st' with ⟨found', t''⟩
  supp_cases hm [cgPairSimHandler] with ⟨⟨r₀, t'⟩, hsim, rfl, rfl, rfl⟩
  refine ⟨hybridROMSimHandler_preserves_valid hNonzero hb _ req st.2 hinv.1 (r₀, t') hsim,
    fun ct' h => cgNextFound_preserves_win hinv.2.1 h, fun e he hnt1 hdec hA hB => ?_⟩
  have hmono := fun hs => cgNextFound_isSome_mono
    (F := F) (kemPQ := kemPQ) (n := n) (d := d) (skPQ := skPQ)
    (ctPQStar := ctPQStar) (ssPQStar := ssPQStar) (ctTStar := ctTStar) (found := st.1) req hs
  rcases hybridROMSimHandler_table_cases
      (OracleComp.mem_support_of_mem_support_evalWith
        (ProbOracleComp.eval_run_eq_evalWith _ _ ▸ hsim)) with
    heq | ⟨_, _, ⟨_, heq⟩ | ⟨hop, hne, hcan, hsp, his, ssPQ, hdPQ, ⟨_, _, _, heq⟩ | ⟨_, heq⟩⟩⟩
  · exact hmono (hinv.2.2 e (heq ▸ he) hnt1 hdec hA hB)
  · rcases List.mem_cons.mp (heq ▸ he) with rfl | hm'
    · exact nomatch hdec
    · exact hmono (hinv.2.2 e hm' hnt1 hdec hA hB)
  · rcases List.mem_cons.mp (heq ▸ he) with rfl | hm'
    · exact nomatch hdec
    · exact hmono (hinv.2.2 e hm' hnt1 hdec hA hB)
  · rcases List.mem_cons.mp (heq ▸ he) with rfl | hm'
    · dsimp only at hA hB
      have hnePQ : (decHybridCiphertext.decode req.2).pq ≠ ctPQStar := fun hpq => by
        have hct : decHybridCiphertext.decode req.2 = ⟨ctPQStar, ctTStar⟩ := by
          cases hd : decHybridCiphertext.decode req.2; simp_all
        exact hne (congrArg some
          ((congrArg encHybridCiphertext hct).symm.trans (beq_iff_eq.mp hcan)))
      rcases req with ⟨op, w⟩; cases hop
      simp only [cgNextFound, beq_false_of_ne hne, hcan, hsp, hdPQ, hB ▸ his, hA, hB,
        beq_false_of_ne hnePQ, beq_self_eq_true, Bool.false_or, Bool.and_self, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
    · exact hmono (hinv.2.2 e hm' hnt1 hdec hA hB)

/-! ### Section 3: CG Traditional-Leg ROM IND-CCA2 Theorem -/

/-- `C2PRI` win distribution of `cgROMToPQC2PRI` at fixed `(n, d, a, b)`, expressed using
`hybridROMFlaggedOracleHandler`. -/
private noncomputable def cgC2PRIAt (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) : Game :=
  (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
  (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun ePQ =>
  let pkT := F.encode d (b • F.generator d)
  let ctTStar := F.encode d (a • F.generator d)
  (ProbOracleComp.runWith
    (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ f => f) n d kPQ.1 kPQ.2 pkT b none)
    (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none)).bind fun (stA, st₁) =>
  (BitString.uniformList (outLen n)).bind fun kStar =>
  (ProbOracleComp.runWith
    (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
      kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
    (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) st₁).map
    fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])

private theorem eval_c2priGame_cgROMToPQC2PRI_eq {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    ProbComp.eval (c2priGame kemPQ
        (cgROMToPQC2PRI F setupProb elemToSS kemPQ ctx outLen A) n) =
      (setup n).bind fun d =>
      (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
      (ProbComp.eval (F.sampleExp n d)).bind fun bNat =>
        cgC2PRIAt F E kemPQ ctx outLen A n d (aNat : ZMod (F.order d))
          (bNat : ZMod (F.order d)) := by
  simp only [c2priGame, cgROMToPQC2PRI, cgC2PRIAt, ProbComp.eval_bind, ProbComp.eval_pure,
    hsetupEq, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kPQ _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ePQ _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun aNat _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun bNat _ => ?_).trans (by pmf_swap)
  simp only [F.smul_encode, cgC2PRIPhase1Run, cgC2PRIPhase2Run,
    ProbOracleComp.eval_run_interpret_eq_runWith, BitString.eval_sampleList]
  rw [← RandomOracle.ofList_nil,
    ← runWith_hybridROMLazyHandler_map_ofList (E := E) _ helem_eq _ (none, []), PMF.bind_map]
  simp only [Function.comp_def]
  peel_binds st₁ kStar
  dsimp only [Prod.map, id_eq]
  rw [← runWith_hybridROMLazyHandler_map_ofList (E := E) _ helem_eq _ st₁.2, PMF.map_comp, PMF.map]
  rfl

private theorem bind_apply_le_add3_on_support {α β : Type*} (μ : PMF α)
    {f g₁ g₂ g₃ : α → PMF β} (b : β)
    (h : ∀ a ∈ μ.support, f a b ≤ g₁ a b + g₂ a b + g₃ a b) :
    μ.bind f b ≤ μ.bind g₁ b + μ.bind g₂ b + μ.bind g₃ b := by
  simp only [PMF.bind_apply]
  exact (Probability.PMF.tsum_mul_mono_support μ h).trans_eq (by simp only [mul_add, tsum_add])

/-- Phase-2 pointwise 3-way bad-event bound from a fixed Phase-1 table `t₁` satisfying validity. -/
private theorem cg_phase2_pointwise_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} (outLen : ℕ → ℕ)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hBind : ContextBindsTradCT (fun _ _ => True) ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {a b : ZMod (F.order d)} (hb : b ≠ 0)
    {kPQ ePQ : List Bool × List Bool}
    {ssTStar : List Bool} (hss : E.toSharedSecret d ((a * b) • F.generator d) = some ssTStar)
    (stA kStar : List Bool) {t₁ : List HybridROMSimEntry}
    (hval1 : ∀ e ∈ t₁, ValidROMSimEntry F E kemPQ ctx n d kPQ.1 kPQ.2
      (F.encode d (b • F.generator d)) b e) :
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
    let simO := fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
      kPQ.1 kPQ.2 pkT (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)) req t).run
      fun q => pure (encodedDDHFunctionOracle F E d b q.2))
    ((ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b
          (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩)
        (simTableToCache F E d b t₁)).map
      fun (_, c₂) => decide (c₂ qStar ≠ none)) true ≤
    ((ProbOracleComp.runWith simO
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) t₁).bind fun (_, t₂) =>
      (ProbComp.eval ((extractEncodedDHWord ctTStar t₂).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) true +
    (PMF.pure (decide (∃ e ∈ t₁, e.wordB = ctTStar))) true +
    ((ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
          kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩)
        (none, simTableToCache F E d b t₁)).map
      fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])) true := by
  intro pkT ctTStar qStar simO
  let pairO := cgPairSimHandler F E elemToSS kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT
    ePQ.2 ePQ.1 ctTStar b
  let prog := A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩
  have hPairSnd := ProbOracleComp.runWith_map_state pairO simO Prod.snd (fun req st => by
    simp only [pairO, cgPairSimHandler, simO, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _) prog (none, t₁)
  have hPairFlag := ProbOracleComp.runWith_map_state_of_invariant pairO _
    (fun p => (p.1, simTableToCache F E d b p.2)) _
    (fun req st hst r st' hm => cgPairSimHandler_preserves hNonzero hb t₁ req st hst r st' hm)
    (fun req st hst => cgPairSimHandler_map_cache helem_eq hNonzero hBind hb hss req st hst.1)
    prog (none, t₁) ⟨hval1, (fun _ h => nomatch h), fun _ he hnt1 => absurd he hnt1⟩
  rw [← run_romSim_map_cache helem_eq hNonzero (fun _ _ _ => trivial) hBind hb _ _ t₁ hval1,
    eval_romSimRun_eq_runWith, ← hPairSnd, ← hPairFlag]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
  rw [PMF.map, PMF.map, ← PMF.bind_const (ProbOracleComp.runWith pairO prog (none, t₁))
    (PMF.pure (decide (∃ e ∈ t₁, e.wordB = ctTStar)))]
  refine bind_apply_le_add3_on_support _ true fun ⟨bOut, found, t₂⟩ hy => ?_
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  by_cases hhit : simTableToCache F E d b t₂ qStar ≠ none
  · have hinv := ProbOracleComp.runWith_invariant pairO _
      (fun req st hs r st' hm => cgPairSimHandler_preserves hNonzero hb t₁ req st hs r st' hm)
      prog (none, t₁) ⟨hval1, (fun _ h => nomatch h), fun _ he hnt1 => absurd he hnt1⟩
      bOut (found, t₂) hy
    have hph2 := ProbOracleComp.runWith_invariant simO _
      (fun req t ht r t' hm => hybridROMSimHandler_phase2_entry _ t₁ req t ht r t' hm)
      prog t₁ (fun _ hm => Or.inl hm) bOut t₂
      (hPairSnd ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(bOut, found, t₂), hy, rfl⟩)
    rcases romSim_phase2_hit_cases (fun _ _ _ => trivial) hBind trivial hinv.1 hph2 hhit with
      hKdf | hP1 | ⟨e, hem, hnt1, hdec, hA, hB, _⟩
    · rw [congrArg (· true) (eval_extractEncodedDHWord_of_mem hss hKdf), PMF.pure_apply_self]
      exact le_add_of_le_left (le_add_right (PMF.coe_le_one _ _))
    · simp only [hP1, decide_true, PMF.pure_apply_self]
      exact le_add_of_le_left (le_add_left (PMF.coe_le_one _ _))
    · obtain ⟨ct', hct'⟩ := Option.isSome_iff_exists.mp (hinv.2.2 e hem hnt1 hdec hA hB)
      dsimp only at hct'
      simp only [hct', Option.getD_some, hinv.2.1 ct' hct', PMF.pure_apply_self]
      exact le_add_left (PMF.coe_le_one _ _)
  · simp [hhit, PMF.pure_apply]

/-- Pointwise CG bad-event bound at fixed `(d, a, b, kPQ, ePQ)` with `b ≠ 0`. -/
private theorem cg_pointwise_bad_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} (outLen : ℕ → ℕ)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hBind : ContextBindsTradCT (fun _ _ => True) ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a : ZMod (F.order d)) {b : ZMod (F.order d)} (hb : b ≠ 0)
    (kPQ ePQ : List Bool × List Bool) :
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let simO (ctChal? : Option (List Bool)) :=
      fun req t => ProbComp.eval ((hybridROMSimHandler F elemToSS kemPQ ctx outLen n d
        kPQ.1 kPQ.2 pkT ctChal? req t).run
        fun q => pure (encodedDDHFunctionOracle F E d b q.2))
    (match E.toSharedSecret d ((a * b) • F.generator d) with
    | none => PMF.pure false
    | some ssTStar =>
      let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (fun _ => none)).bind fun (stA, c₁) =>
      (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b
          (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) c₁).map
        fun ((_ : Bool), (c₂ : RandomOracle.Cache fun _ : List Bool => List Bool)) =>
          decide (c₂ qStar ≠ none)) true ≤
    ((ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).bind fun (stA, t₁) =>
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith (simO (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) t₁).bind fun (_, t₂) =>
      (ProbComp.eval ((extractEncodedDHWord ctTStar t₂).run
        fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
        fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) true +
    ((ProbOracleComp.runWith (simO none) (A.phase1 ⟨n, d, kPQ.1, pkT⟩) []).map
      fun (_, t₁) => decide (∃ e ∈ t₁, e.wordB = ctTStar)) true +
    ((ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ f => f) n d kPQ.1 kPQ.2 pkT b
          none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (none, fun _ => none)).bind fun (stA, st₁) =>
      (BitString.uniformList (outLen n)).bind fun kStar =>
      (ProbOracleComp.runWith
        (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (cgRecordColl ePQ.2 ePQ.1 ctTStar) n d
          kPQ.1 kPQ.2 pkT b (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) st₁).map
        fun (_, st₂) => isC2PRIWin (kemPQ.toKEM n) kPQ.2 ePQ.2 ePQ.1 (st₂.1.getD [])) true := by
  intro pkT ctTStar simO
  cases hss : E.toSharedSecret d ((a * b) • F.generator d) with
  | none => simp
  | some ssTStar =>
    dsimp only
    rw [← runWith_hybridROMFlaggedOracleHandler_lift_const (none : Option (List Bool)),
      ← simTableToCache_nil F E d b,
      ← run_romSim_map_cache helem_eq hNonzero (fun _ _ _ => trivial) hBind hb none _ [] (by simp),
      eval_romSimRun_eq_runWith, PMF.map_comp]
    simp only [PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (BitString.uniformList (outLen n)), PMF.map]
    refine bind_apply_le_add3_on_support _ true fun ⟨stA, t₁⟩ hx => ?_
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
    have hval1 := ProbOracleComp.runWith_invariant (simO none) _
      (fun req t ht r t' hm => hybridROMSimHandler_preserves_valid hNonzero hb none req t ht
        (r, t') hm) _ [] (by simp) stA t₁ hx
    rw [← PMF.bind_const (BitString.uniformList (outLen n))
      (PMF.pure (decide (∃ e ∈ t₁, e.wordB = ctTStar)))]
    exact bind_apply_le_add3_on_support _ true fun kStar _ => by
      simpa only [hss] using
        cg_phase2_pointwise_le outLen helem_eq hNonzero hBind A n d hb hss stA kStar hval1

/-- Averaging `cg_pointwise_bad_le` over `(a, kPQ, ePQ)` at fixed `(d, b)` with `b ≠ 0`. -/
private theorem cg_fixed_db_bad_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    (hBind : ContextBindsTradCT (fun _ _ => True) ctx)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {b : ZMod (F.order d)} (hb : b ≠ 0) {q₁ : ℕ}
    (hQ₁ : ∀ kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support,
      (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩).IsQueryBounded q₁) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        hybridROMBadAt F E kemPQ ctx outLen A n d a b) ≤
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
          ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
          fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) +
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        cgC2PRIAt F E kemPQ ctx outLen A n d a b) +
      (q₁ : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  rw [add_right_comm]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (phase1_hit_avg_le (E := E)
    (elemToSS := elemToSS) (ctx := ctx) (outLen := outLen) A n d b hQ₁)) le_rfl)
  simp only [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    hybridROMBadAt, eval_hybridROMToEncodedGapDH_eq_runWith, cgC2PRIAt]
  exact bind_apply_le_add3_on_support _ true fun a _ =>
    bind_apply_le_add3_on_support _ true fun kPQ _ =>
      bind_apply_le_add3_on_support _ true fun ePQ _ =>
        cg_pointwise_bad_le outLen helem_eq hNonzero hBind A n d a hb kPQ ePQ

/-- **Traditional-leg pre+post-challenge ROM IND-CCA2 security for CG**
([ConnollyBarnesGrubbs2026], Sections 5.5, 6.1.2, and 6.2.1, and PR `#130` Sections 6.1.3 and
6.4.1):
whenever `F` and `E` satisfy `EncodedGapDH F E setup` (with efficiently sampleable `setupProb`,
efficiently computable `elemToSS` defined on non-identity elements) and `kemPQ` is efficient and
computationally `WordKEM.C2PRI`-secure, the compact nominal-group hybrid combiner using
`c2priWordContext label` achieves full pre- and post-challenge `HybridROMINDCCA2` security (with
no `kemPQ.WellFormed` requirement).

Formal-setting notes: classical lazy ROM (not QROM), prime-order `DecodablePrimeOrderGroupFamily`,
`F.sampleExp` approximate scalars (within `1 / 2 ^ n` of uniform on `ZMod (F.order d)`, including
`0`), PPT `setupProb`, leaked-key `WordKEM.C2PRI` (`c2priGame`), expanded `(pk, sk)` keys, framed
bit-string encodings, infallible closed `kemPQ`, `PMF.pure false` when `E.toSharedSecret = none`,
two-experiment advantage (`Adv_CCA' = 2 * Adv_CCA`), unbundled correctness/efficiency, and no
bridge to `Frameworks.lean`. -/
theorem EncodedGapDH.cgROMINDCCA2 {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    {setupProb : ℕ → ProbComp F.Desc}
    (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    (hEGDH : EncodedGapDH F E setup)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    (hC2PRI : kemPQ.C2PRI)
    (label : ℕ → List Bool) (hlabel : ComputableInPolyTime label encUnary encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    HybridROMINDCCA2 F E setup kemPQ (c2priWordContext label) outLen := by
  have hctx : ComputableInPolyTime (c2priWordContext label) encContextInput encBits := by
    realize_ppt [c2priWordContext]
  obtain ⟨c, k, hlen⟩ := hsetup.length_le
  intro A hA
  obtain ⟨Q₁, hQ₁Poly, hQ₁⟩ := exists_phase1_queryBound hA hEffPQ
    ⟨fun n => c * (n + 1) ^ k, by fun_prop, fun n d hd => by
      simpa only [encUnary_apply, List.length_replicate] using hlen n d (hsetupEq n ▸ hd)⟩
  let R := hybridROMToEncodedGapDH F elemToSS kemPQ (c2priWordContext label) outLen A
  let C := cgROMToPQC2PRI F setupProb elemToSS kemPQ (c2priWordContext label) outLen A
  have _ := hEGDH R (isOraclePPTOn_hybridROMToEncodedGapDH helem hEffPQ hctx houtLen hA)
  have _ := hC2PRI C (isPPTOn_cgROMToPQC2PRI hsetup helem hEffPQ hctx houtLen hA)
  have _ := hEGDH.negligible_expected_inv_order helem helem_eq hNonzero
  have _ : PolynomiallyBounded (fun n => Q₁ n + 1) := by fun_prop
  have hle (n : ℕ) : Game.advantage
      (hybridROMCCA2RealGame F E setup kemPQ (c2priWordContext label) outLen A n)
      (hybridROMCCA2IdealGame F E setup kemPQ (c2priWordContext label) outLen A n) ≤
      Game.succProbability (encodedGapDHWordGame F E setup R n) +
      Game.succProbability (ProbComp.eval (c2priGame kemPQ C n)) +
      ((Q₁ n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      6 / 2 ^ n := by
    have hC2Hop := Game.succProbability_le_add_of_advantage_le
      (g₁ := ProbComp.eval (c2priGame kemPQ C n)) (B := 2 / 2 ^ n) (by
        rw [Game.advantage_comm, eval_c2priGame_cgROMToPQC2PRI_eq hsetupEq helem_eq]
        exact Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
          F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d _)
    have hAvg := advantage_hybridROMCCA2_of_reduction_le (F := F) (E := E) (setup := setup)
      (elemToSS := elemToSS) (kemPQ := kemPQ) (ctx := c2priWordContext label) (outLen := outLen)
      A n (fun d a b => cgC2PRIAt F E kemPQ (c2priWordContext label) outLen A n d a b) (Q₁ n : ℝ≥0)
      fun d hd b hb => cg_fixed_db_bad_le helem_eq hNonzero (contextBindsTradCT_c2pri label) A n d
        hb fun kPQ hkPQ => hQ₁ n d hd kPQ hkPQ b
    refine hAvg.trans
      ((add_le_add (add_le_add (add_le_add le_rfl hC2Hop) le_rfl) le_rfl).trans_eq ?_)
    rw [Nat.cast_add, Nat.cast_one, ← show (2 : ℝ≥0) / 2 ^ n + 4 / 2 ^ n = 6 / 2 ^ n by
      rw [← add_div]; norm_num]
    ac_rfl
  negligible using hle

end Cslib.Crypto.Protocols.KEM.HybridCombiner
