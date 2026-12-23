/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.ROMINDCCA2
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.SharedSeed
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared-Seed Key-Format ROM IND-CCA2 Transfer for Nominal-Group Combiners

This module proves the shared-seed vs. expanded-key random-oracle IND-CCA2 security transfer of
[ConnollyBarnesGrubbs2026], Sections 4.2, 5.1.1, 5.2, and 6.2.1, and PR `#130` Section 6.4.1
(commits `7f5e2c605c22` and `f66e61012992`), for nominal-group hybrid combiners (UG and CG under
`HybridROMINDCCA2`).

Reusing the closed lazy-table KDF random-oracle simulator `hybridROMLazyHandler` from
`ROMINDCCA2.lean`, three uniform strict-PPT distinguishers transfer pre- and post-challenge ROM
IND-CCA2 security from independent expanded keys (`HybridROMINDCCA2`) to compact shared-seed keys
(`SharedSeedROMINDCCA2`):
1. `sharedSeedGToPRG`: reduces the PRG-output vs. uniform-seed hop to `PseudorandomGenerator`.
2. `sharedSeedGToPQDerive`: reduces PQ `DeriveKeyPair` vs. `GenerateKeyPair`.
3. `sharedSeedGToRandomScalar`: reduces traditional `RandomScalar` (reduced modulo `F.order d`) vs.
   group exponent sampling `PrimeOrderGroupFamily.sampleExp`.

A checked negative witness (`not_sharedSeedROMINDCCA2_constPRG`) refutes `SharedSeedROMINDCCA2`
when the `PseudorandomGenerator` hypothesis is dropped (under constant seed expansion, total
`E.toSharedSecret`, and `randomScalar` returning `some 1`, giving advantage at least `1 / 2`).

## Formal-setting deviations from [ConnollyBarnesGrubbs2026]

Relative to [ConnollyBarnesGrubbs2026], Sections 4.2, 5.1.1, 5.2, and 6.2.1, and PR `#130`
Sections 4.1, 5.7, and 6.4.1:
* **Static vs. ephemeral scalar sampling:** `sharedSeedROMCCA2Game` derives the static recipient
  scalar `bNat` via `randomScalar` from the `n`-bit PRG-expanded seed while sampling the ephemeral
  challenge scalar `aNat` directly via `F.sampleExp n d` (rather than Section 5.1.1
  `prepareEncapsG` / `Frameworks.lean`, which draw a fresh seed and apply `randomScalar`).
* **Coercion into `ZMod (F.order d)` without zero rejection:** `bNat : ℕ` is coerced into
  `ZMod (F.order d)` without rejecting `0` unless `randomScalar` or `E.toSharedSecret` rejects it.
* **Closed standard-model seed-expansion primitives:** `prg`, `derivePQ`, and `randomScalar` are
  closed deterministic functions with no access to the KDF random oracle.
* **Fixed `n`-bit hybrid seed and strict stretch:** the hybrid seed has length `n`
  (`BitString.uniformList n`), matching `PseudorandomGenerator`, whose stretch requires
  `∀ n, n < seedPQLen n + seedTradLen n` (including `n = 0`).
* **Failure returns `false`, unbundled properties, and transfer premises:** returning `none` from
  `splitSeedBits`, `derivePQ`, `randomScalar`, or `E.toSharedSecret` yields `PMF.pure false`, and
  correctness, non-failure, and honest-algorithm efficiency are unbundled. The transfer theorem
  `sharedSeedROMINDCCA2_of_expanded` additionally assumes a PPT `setupProb` realizing `setup` and
  polytime `elemToSS` realizing `E.toSharedSecret`, comparing
  `(randomScalar n d s).map (· % F.order d)` against `F.sampleExp n d` (not `RandomScalarDistEq` /
  uniform nonzero scalars).
* **Inherited `HybridROMINDCCA2` deviations:** classical lazy ROM (not QROM), prime-order
  `DecodablePrimeOrderGroupFamily`, approximate `F.sampleExp` within `1 / 2 ^ n` including `0`,
  framed bit-string encodings, infallible closed `kemPQ.keyGen` / `kemPQ.encaps`, two-experiment
  advantage (`Adv_CCA' = 2 * Adv_CCA`), and no formal bridge to `Frameworks.lean` /
  `expandDecapsKeyG`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encRandomScalarInput`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encRandomScalarDistInput`: canonical input encodings
  for `RandomScalar` and its distinguisher.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMCCA2Game`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMCCA2RealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMCCA2IdealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSeedROMINDCCA2`: pre+post-challenge
  shared-seed random-oracle IND-CCA2 games and security notion for nominal-group combiners.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedGToPRG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedGToPQDerive`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedGToRandomScalar`: uniform strict-PPT
  distinguishers for the G-type shared-seed hybrid transfer.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedGToPRG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_sharedSeedGToPQDerive`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_sharedSeedGToRandomScalar`: uniform strict-PPT
  certificates for the G-type shared-seed distinguishers.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_sharedSeedG_single_side_le`: concrete
  single-side three-term hybrid advantage bound for the G-type shared-seed distinguishers.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.sharedSeedROMINDCCA2_of_expanded`: asymptotic
  shared-seed `SharedSeedROMINDCCA2` transfer for nominal-group combiners.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 4.1, 4.2, 5.1.1, 5.2, 6.2.1, and PR `#130`
  Sections 4.1, 5.7, and 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Shared-Seed Nominal-Group ROM IND-CCA2 Games -/

/-- Framed input encoding for `randomScalar`: security parameter `n` in unary (`encUnary`),
paired on the right via `encProd` with `(d, seed)` encoded by `encProd F.encDesc encBits`. -/
abbrev encRandomScalarInput (F : PrimeOrderGroupFamily) : (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Framed input encoding for `sharedSeedGToRandomScalar`: security parameter `n` in unary
(`encUnary`) paired via `encProd` with `(d, bNat?)`, where `d` uses `F.encDesc` and `bNat?` uses
`encSilentOption encNat` (`none ↦ []`, `some b ↦ true :: encNat b`, `b` in LSB-first binary). -/
abbrev encRandomScalarDistInput (F : PrimeOrderGroupFamily) : (ℕ × F.Desc × Option ℕ) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encSilentOption encNat))

/-- Shared-seed pre+post-challenge ROM IND-CCA2 experiment (parameterized by `isReal : Bool`) for
nominal-group hybrid combiners (UG / CG, [ConnollyBarnesGrubbs2026], Sections 5.1.1, 5.2, and 6.2.1,
and PR `#130` Section 6.4.1): draws `d ← setup n` and `seed ← BitString.uniformList n`, expands
`seed` via `prg` into `(s₁, s₂)`, derives `(pkPQ, skPQ) := derivePQ n s₁` and
`bNat := randomScalar n d s₂`, and runs `hybridROMCCA2WithKey` (returning `false` if any derivation
step fails). -/
-- negative-witness: not_sharedSeedROMINDCCA2_constPRG
@[expose] noncomputable def sharedSeedROMCCA2Game (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  (setup n).bind fun d =>
  (BitString.uniformList n).bind fun seed =>
    match (splitSeedBits (seedPQLen n) (seedTradLen n) (prg seed)).bind fun s =>
        (derivePQ n s.1).bind fun pq => (randomScalar n d s.2).map fun bNat => (pq, bNat) with
    | none => PMF.pure false
    | some (pq, bNat) =>
      (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
        hybridROMCCA2WithKey F E kemPQ ctx outLen isReal A n d pq.1 pq.2 aNat bNat

/-- Real pre+post-challenge shared-seed ROM IND-CCA2 game for nominal-group hybrid combiners. -/
noncomputable abbrev sharedSeedROMCCA2RealGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
    randomScalar true A n

/-- Ideal pre+post-challenge shared-seed ROM IND-CCA2 game for nominal-group hybrid combiners. -/
noncomputable abbrev sharedSeedROMCCA2IdealGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
    randomScalar false A n

/-- **Shared-seed pre+post-challenge ROM IND-CCA2 security** for nominal-group hybrid combiners
([ConnollyBarnesGrubbs2026], Sections 5.2 and 6.2.1, and PR `#130` Section 6.4.1).

Formal-setting notes relative to [ConnollyBarnesGrubbs2026]: derives static `bNat` via closed
standard-model `prg`, `derivePQ`, and `randomScalar` (no KDF random-oracle access) from an `n`-bit
seed while sampling ephemeral `aNat` directly via `F.sampleExp n d` (deviating from Section 5.1.1
`prepareEncapsG` / `Frameworks.lean`); coerces `bNat` into `ZMod (F.order d)` without rejecting `0`
unless `randomScalar` or `E.toSharedSecret` rejects it; returns `PMF.pure false` on
`splitSeedBits`/`derivePQ`/`randomScalar`/`E.toSharedSecret = none` with unbundled correctness,
non-failure, and efficiency; and inherits all `HybridROMINDCCA2` deviations (classical lazy ROM,
prime-order `DecodablePrimeOrderGroupFamily`, approximate `F.sampleExp` within `1 / 2 ^ n`
including `0`, framed bit-string encodings, infallible closed `kemPQ.keyGen`/`kemPQ.encaps`,
two-experiment `Adv_CCA' = 2 * Adv_CCA`, and no bridge to `Frameworks.lean` / `expandDecapsKeyG`).
-/
@[expose] def SharedSeedROMINDCCA2 (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (prg : List Bool → List Bool)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) : Prop :=
  Game.Indistinguishable
    (sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar)
    (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar)
    HybridROMCCA2Adversary.IsPPT

/-! ### Section 2: Lazy-ROM Simulator for G-Type Shared-Seed Distinguishers -/

/-- Caller context for Phase 1 of `sharedSeedGGameBody`. -/
private structure GPhase1Caller (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : F.Desc
  /-- Traditional recipient scalar representative `bNat`. -/
  bNat : ℕ
  /-- Post-quantum public key `pk_PQ`. -/
  pkPQ : List Bool
  /-- Post-quantum secret key `sk_PQ`. -/
  skPQ : List Bool
  /-- Encoded traditional public key `pk_T`. -/
  pkT : List Bool

/-- Framed encoding of `GPhase1Caller F`. -/
private enc_structure encGPhase1Caller (F : PrimeOrderGroupFamily) : GPhase1Caller F where
  secParam : encUnary, groupParameters : F.encDesc, bNat : encNat, pkPQ : encBits,
  skPQ : encBits, pkT : encBits

/-- Caller context for Phase 2 of `sharedSeedGGameBody`. -/
private structure GPhase2Caller (F : PrimeOrderGroupFamily) where
  /-- Phase 1 caller context (`n, d, bNat, pk_PQ, sk_PQ, pk_T`). -/
  phase1 : GPhase1Caller F
  /-- Adversary Phase 1 saved state `stA`. -/
  advState : List Bool
  /-- Post-quantum challenge ciphertext `ct_PQ*`. -/
  ctPQ : List Bool
  /-- Traditional challenge ciphertext `ct_T*`. -/
  ctTrad : List Bool
  /-- Challenge symmetric key `k*`. -/
  key : List Bool
  /-- Lazy KDF random-oracle cache carried into Phase 2. -/
  cache : List (List Bool × List Bool)

/-- Framed encoding of `GPhase2Caller F`. -/
private enc_structure encGPhase2Caller (F : PrimeOrderGroupFamily) : GPhase2Caller F where
  phase1 : (encGPhase1Caller F), advState : encBits, ctPQ : encBits, ctTrad : encBits,
  key : encBits, cache : (encMemoCache encBits encBits)

/-- Closed lazy-ROM simulator for `hybridROMCCA2WithKey` at `(n, d, pq?, bNat?)`, delegating the
lazy KDF random oracle to `hybridROMLazyHandler` from `ROMINDCCA2.lean`. -/
private noncomputable def sharedSeedGGameBody (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (pq? : Option (List Bool × List Bool)) (bNat? : Option ℕ) :
    ProbComp Bool :=
  match pq?, bNat? with
  | some (pkPQ, skPQ), some bNat => do
    let gWord := F.encode d (F.generator d)
    let pkT := F.smul (d, bNat, gWord)
    let c1 : GPhase1Caller F.toPrimeOrderGroupFamily := ⟨n, d, bNat, pkPQ, skPQ, pkT⟩
    let env1 : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
      ⟨c1.secParam, c1.groupParameters, c1.bNat, c1.pkPQ, c1.skPQ, c1.pkT, none⟩
    let (stA, st₁) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u) env1))
      (A.phase1 ⟨c1.secParam, c1.groupParameters, c1.pkPQ, c1.pkT⟩)).run ((), [])
    let aNat ← F.sampleExp n d
    let ctTStar := F.smul (d, aNat, gWord)
    let ePQ ← kemPQ.encaps n pkPQ
    match elemToSS (d, F.smul (d, bNat, ctTStar)) with
    | none => pure false
    | some ssTStar => do
      let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, pkPQ, pkT⟩⟩
      let step : ProbComp (List Bool × List (List Bool × List Bool)) :=
        if isReal then
          Cslib.memoize (fun _ => BitString.sampleList (outLen n)) qStar st₁.2
        else
          (fun k => (k, st₁.2)) <$> BitString.sampleList (outLen n)
      let (kStar, cache₂) ← step
      let c2 : GPhase2Caller F.toPrimeOrderGroupFamily :=
        ⟨c1, stA, ePQ.2, ctTStar, kStar, cache₂⟩
      let env2 : HybridROMLazyEnv F.toPrimeOrderGroupFamily :=
        ⟨c2.phase1.secParam, c2.phase1.groupParameters, c2.phase1.bNat, c2.phase1.pkPQ,
          c2.phase1.skPQ, c2.phase1.pkT, some (encHybridCiphertext ⟨c2.ctPQ, c2.ctTrad⟩)⟩
      let (bOut, _) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u) env2))
        (A.phase2 ⟨c2.phase1.secParam, c2.advState, ⟨c2.phase1.groupParameters, c2.phase1.pkPQ,
          c2.phase1.pkT, c2.ctPQ, c2.ctTrad, c2.key⟩⟩)).run ((), c2.cache)
      return bOut
  | _, _ => pure false

/-- Shared closed-PPT runner for Phase 1 and Phase 2 of `sharedSeedGGameBody` against
`hybridROMLazyHandler` with `Unit` auxiliary state. -/
private theorem isPPTOn_run_hybridROMLazyUnit {F : DecodablePrimeOrderGroupFamily}
    {Caller Src Out : Type} {encCaller : Caller ↪ List Bool} {encSrc : Src ↪ List Bool}
    {encOut : Out ↪ List Bool} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {mkEnv : Caller → HybridROMLazyEnv F.toPrimeOrderGroupFamily}
    {prepare : Caller → Src} {initial : Caller → Unit × List (List Bool × List Bool)}
    {prog : Src → FunctionOracleComp HybridROMOp Out}
    (hprog : IsOraclePPTOn encSrc encOut prog)
    (hmk : ComputableInPolyTime mkEnv encCaller (encHybridROMLazyEnv F.toPrimeOrderGroupFamily))
    (hprep : ComputableInPolyTime prepare encCaller encSrc)
    (hinit : ComputableInPolyTime initial encCaller
      (encProd encUnit (encMemoCache encBits encBits)))
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn encCaller (encProd encOut (encProd encUnit (encMemoCache encBits encBits)))
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u) (mkEnv c)))
        (prog (prepare c))).run (initial c)) := by
  have hH := isPPTOn_hybridROMLazyHandler (encAux := encUnit)
    (onDecaps := fun _ _ _ (u : Unit) => u) hmk (by realize_ppt) helem hEffPQ hctx houtLen
  obtain ⟨_, hgPoly, hg⟩ := hybridROMLazyHandler_growth (encAux := encUnit)
    (onDecaps := fun _ _ _ (u : Unit) => u) (auxGrowth := fun _ _ => 0) hmk
    ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩ (fun _ _ _ _ _ => Nat.le_add_right _ _)
    helem hEffPQ hctx houtLen
  exact hprog.run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encFinEnum HybridROMOp)
    (stateEncoding := encProd encUnit (encMemoCache encBits encBits))
    (prepare := prepare)
    (handler := fun c req st =>
      hybridROMLazyHandler F elemToSS kemPQ ctx outLen (fun _ _ (u : Unit) => u) (mkEnv c) req st)
    (initial := initial) hprep hH hinit (fun _ _ => True) (fun _ => trivial) hgPoly
    (fun c req st _ res hres => ⟨trivial, hg c req st res hres⟩)

private theorem isPPTOn_sharedSeedGGameBody {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn
      (encProd encUnary (encProd F.encDesc (encProd encOptWordPair (encSilentOption encNat))))
      encBool
      (fun p => sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A p.1 p.2.1 p.2.2.1
        p.2.2.2) := by
  have _ := F.computableInPolyTime_generator; have _ := F.computableInPolyTime_smul
  have _ := hEffPQ.encaps_ppt
  have _ : ComputableInPolyTime (fun x : KDFInput => encKDFInput x) encKDFInput encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encKDFInput))
  have _ := isPPTOn_run_hybridROMLazyUnit (encCaller := encGPhase1Caller F.toPrimeOrderGroupFamily)
    (mkEnv := fun c => ⟨c.secParam, c.groupParameters, c.bNat, c.pkPQ, c.skPQ, c.pkT, none⟩)
    (prepare := fun c => ⟨c.secParam, c.groupParameters, c.pkPQ, c.pkT⟩)
    (initial := fun _ => ((), [])) hA.phase1 (by realize_ppt) (by realize_ppt) (by realize_ppt)
    helem hEffPQ hctx houtLen
  have _ := isPPTOn_run_hybridROMLazyUnit (encCaller := encGPhase2Caller F.toPrimeOrderGroupFamily)
    (mkEnv := fun c => ⟨c.phase1.secParam, c.phase1.groupParameters, c.phase1.bNat, c.phase1.pkPQ,
      c.phase1.skPQ, c.phase1.pkT, some (encHybridCiphertext ⟨c.ctPQ, c.ctTrad⟩)⟩)
    (prepare := fun c => ⟨c.phase1.secParam, c.advState, ⟨c.phase1.groupParameters,
      c.phase1.pkPQ, c.phase1.pkT, c.ctPQ, c.ctTrad, c.key⟩⟩)
    (initial := fun c => ((), c.cache)) hA.phase2 (by realize_ppt) (by realize_ppt)
    (by realize_ppt) helem hEffPQ hctx houtLen
  unfold sharedSeedGGameBody
  realize_ppt

private theorem eval_sharedSeedGGameBody_eq {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (isReal : Bool) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (pq? : Option (List Bool × List Bool)) (bNat? : Option ℕ) :
    ProbComp.eval (sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d pq? bNat?) =
      match pq?, bNat? with
      | some (pkPQ, skPQ), some bNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
          hybridROMCCA2WithKey F E kemPQ ctx outLen isReal A n d pkPQ skPQ aNat bNat
      | _, _ => PMF.pure false := by
  rcases pq? with _ | ⟨pkPQ, skPQ⟩
  · simp [sharedSeedGGameBody]
  rcases bNat? with _ | bNat
  · simp [sharedSeedGGameBody]
  simp only [sharedSeedGGameBody, hybridROMCCA2WithKey, F.smul_encode, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  let pkT := F.encode d ((bNat : ZMod (F.order d)) • F.generator d)
  have hrun {α : Type} (ctChal? : Option (List Bool)) (prog : FunctionOracleComp HybridROMOp α)
      (cache : List (List Bool × List Bool)) :
      (ProbOracleComp.runWith (fun req st => ProbComp.eval (hybridROMLazyHandler F elemToSS kemPQ
          ctx outLen (fun _ _ (u : Unit) => u) ⟨n, d, bNat, pkPQ, skPQ, pkT, ctChal?⟩ req st))
        prog ((), cache)).map (Prod.map id fun s => RandomOracle.ofList s.2) =
        ProbOracleComp.runWith (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT
          (bNat : ZMod (F.order d)) ctChal?) prog (RandomOracle.ofList cache) := by
    have hL := congrArg (PMF.map (Prod.map id Prod.snd)) <|
      runWith_hybridROMLazyHandler_map_ofList (E := E) (kemPQ := kemPQ) (ctx := ctx)
        (outLen := outLen) (n := n) (d := d) (bNat := bNat) (pkPQ := pkPQ) (skPQ := skPQ)
        (pkT := pkT) (ctChal? := ctChal?) (fun _ _ (u : Unit) => u) helem_eq prog ((), cache)
    have hR := congrArg (PMF.map (Prod.map id Prod.snd)) <|
      runWith_hybridROMFlaggedOracleHandler_lift_const (E := E) (kemPQ := kemPQ) (ctx := ctx)
        (outLen := outLen) (n := n) (d := d) (pkPQ := pkPQ) (skPQ := skPQ) (pkT := pkT)
        (b := (bNat : ZMod (F.order d))) (ctChal? := ctChal?) () prog (RandomOracle.ofList cache)
    simpa only [PMF.map_comp, Function.comp_def, Prod.map_def, id_eq, PMF.map_id'] using
      hL.trans hR.symm
  have h1 := hrun none (A.phase1 ⟨n, d, pkPQ, pkT⟩) []
  rw [RandomOracle.ofList_nil] at h1
  rw [PMF.bind_comm (ProbComp.eval (F.sampleExp n d)), ← h1, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun (stA, st₁) _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun aNat _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ePQ _ => ?_
  rw [smul_smul, mul_comm (bNat : ZMod (F.order d)), helem_eq]
  cases hss : E.toSharedSecret d
      (((aNat : ZMod (F.order d)) * (bNat : ZMod (F.order d))) • F.generator d) with
  | none => simp
  | some ssTStar =>
    dsimp only
    let ctTStar := F.encode d ((aNat : ZMod (F.order d)) • F.generator d)
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, pkPQ, pkT⟩⟩
    have hstep : (ProbComp.eval (if isReal then
          Cslib.memoize (fun _ => BitString.sampleList (outLen n)) qStar st₁.2
        else (fun k => (k, st₁.2)) <$> BitString.sampleList (outLen n))).map
          (Prod.map id RandomOracle.ofList) =
        if isReal then RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) qStar
          (RandomOracle.ofList st₁.2)
        else (BitString.uniformList (outLen n)).map fun kStar =>
          (kStar, RandomOracle.ofList st₁.2) := by
      cases isReal
      · simp [ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp, Function.comp_def]
      · simpa only [↓reduceIte, ProbComp.eval_memoize, BitString.eval_sampleList, Prod.map_def,
          id_eq] using RandomOracle.memoize_map_ofList _ qStar st₁.2
    simp only [Prod.map_apply, id_eq]
    rw [ProbComp.eval_bind, ← hstep, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun (kStar, cache₂) _ => ?_
    have h2 := hrun (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩))
      (A.phase2 ⟨n, stA, ⟨d, pkPQ, pkT, ePQ.2, ctTStar, kStar⟩⟩) cache₂
    simp only [Function.comp_def, Prod.map_apply, Prod.map_fst, id_eq, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith, ← h2, pkT, ctTStar, PMF.map,
      PMF.bind_bind, PMF.pure_bind]

/-! ### Section 3: G-Type Shared-Seed Distinguishers & Transfer Theorems -/

/-- Uniform strict-PPT PRG distinguisher for the G-type shared-seed hybrid transfer
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 1). -/
noncomputable def sharedSeedGToPRG (F : DecodablePrimeOrderGroupFamily)
    (setupProb : ℕ → ProbComp F.Desc) (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) : Distinguisher :=
  fun n w => do
    let d ← setupProb n
    match splitSeedBits (seedPQLen n) (seedTradLen n) w with
    | none => pure false
    | some (s₁, s₂) =>
      sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d (derivePQ n s₁)
        (randomScalar n d s₂)

/-- Uniform strict-PPT PQ `DeriveKeyPair` vs. `GenerateKeyPair` distinguisher for the G-type
shared-seed transfer ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 2a). -/
noncomputable def sharedSeedGToPQDerive (F : DecodablePrimeOrderGroupFamily)
    (setupProb : ℕ → ProbComp F.Desc) (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (seedTradLen : ℕ → ℕ) (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) : Distinguisher :=
  fun n w => do
    let d ← setupProb n
    let s₂ ← BitString.sampleList (seedTradLen n)
    sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d
      ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode w) (randomScalar n d s₂)

/-- Uniform strict-PPT `Group_T.RandomScalar` vs. `sampleExp` distinguisher for the G-type
shared-seed transfer ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Hop 2b). -/
noncomputable def sharedSeedGToRandomScalar (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (p : ℕ × F.Desc × Option ℕ) : ProbComp Bool := do
  let (n, d, bNat?) := p
  let pq ← kemPQ.keyGen n
  sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d (some pq) bNat?

/-- **Uniform strict-PPT certificate** for `sharedSeedGToPRG`. -/
theorem isPPT_sharedSeedGToPRG {F : DecodablePrimeOrderGroupFamily}
    {setupProb : ℕ → ProbComp F.Desc} (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {seedPQLen seedTradLen : ℕ → ℕ}
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptWordPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
      derivePQ randomScalar isReal A) := by
  have _ := isPPTOn_sharedSeedGGameBody helem hEffPQ hctx houtLen isReal hA
  unfold sharedSeedGToPRG
  realize_ppt

/-- **Uniform strict-PPT certificate** for `sharedSeedGToPQDerive`. -/
theorem isPPT_sharedSeedGToPQDerive {F : DecodablePrimeOrderGroupFamily}
    {setupProb : ℕ → ProbComp F.Desc} (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {seedTradLen : ℕ → ℕ} (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPT encBool (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
      randomScalar isReal A) := by
  have _ := (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
  have _ := isPPTOn_sharedSeedGGameBody helem hEffPQ hctx houtLen isReal hA
  unfold sharedSeedGToPQDerive
  realize_ppt

/-- **Uniform strict-PPT certificate** for `sharedSeedGToRandomScalar`. -/
theorem isPPTOn_sharedSeedGToRandomScalar {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (isReal : Bool) {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn (encRandomScalarDistInput F.toPrimeOrderGroupFamily) encBool
      (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A) := by
  have _ := hEffPQ.keyGen_ppt
  have _ := isPPTOn_sharedSeedGGameBody helem hEffPQ hctx houtLen isReal hA
  unfold sharedSeedGToRandomScalar
  realize_ppt

/-- **Single-side G-type shared-seed ROM hybrid advantage bound**: for each challenge mode `isReal`
and security parameter `n`, the distinguishing advantage between `sharedSeedROMCCA2Game` and
expanded-key `hybridROMCCA2RealGame` / `hybridROMCCA2IdealGame` is bounded by the sum of the PRG,
PQ `DeriveKeyPair`, and reduced-modulo-`F.order d` `RandomScalar` distinguishing advantages of
`sharedSeedGToPRG`, `sharedSeedGToPQDerive`, and `sharedSeedGToRandomScalar`. -/
theorem advantage_sharedSeedG_single_side_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (prg : List Bool → List Bool) (seedPQLen seedTradLen : ℕ → ℕ)
    (derivePQ : ℕ → List Bool → Option (List Bool × List Bool))
    (randomScalar : ℕ → F.Desc → List Bool → Option ℕ) (isReal : Bool)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage
        (sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
          randomScalar isReal A n)
        (if isReal then hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n
         else hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) ≤
      Game.advantage
        (distinguishingGame (generatorEnsemble prg n)
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar isReal A n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n))
          (sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
            derivePQ randomScalar isReal A n)) +
      Game.advantage
        (distinguishingGame ((BitString.uniformList (seedPQLen n)).map fun s =>
          encOptWordPair (derivePQ n s))
          (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
            randomScalar isReal A n))
        (distinguishingGame ((ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptWordPair (some k))
          (sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
            randomScalar isReal A n)) +
      Game.advantage
        ((setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
          ProbComp.eval (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A
            (n, d, (randomScalar n d s).map (· % F.order d))))
        ((setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          ProbComp.eval (sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A
            (n, d, some b))) := by
  let body d pq? b? := (sharedSeedGGameBody F elemToSS kemPQ ctx outLen isReal A n d pq? b?).eval
  let dPRG := sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
    derivePQ randomScalar isReal A n
  let dPQ := sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
    randomScalar isReal A n
  let dSc := sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen isReal A
  let g1 := distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) dPRG
  let g2 := distinguishingGame ((kemPQ.keyGen n).eval.map fun k => encOptWordPair (some k)) dPQ
  have hPQDist {α} (μ : PMF α) (f : α → Option (List Bool × List Bool)) :
      distinguishingGame (μ.map fun x => encOptWordPair (f x)) dPQ = (setup n).bind fun d =>
        μ.bind fun x => (BitString.uniformList (seedTradLen n)).bind fun s₂ =>
          body d (f x) (randomScalar n d s₂) := by
    simp only [distinguishingGame_eq_bind, dPQ, sharedSeedGToPQDerive, encOptWordPair, body,
      pmf_norm, hsetupEq, BitString.eval_sampleList, Function.comp_def, Decoder.decode_enc]
    pmf_swap
  have e0 : sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
        randomScalar isReal A n = distinguishingGame (generatorEnsemble prg n) dPRG := by
    simp only [sharedSeedROMCCA2Game, distinguishingGame_eq_bind, generatorEnsemble, dPRG,
      sharedSeedGToPRG, pmf_norm, hsetupEq, Function.comp_def]
    rw [PMF.bind_comm (setup n)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun d _ => by
        cases hsp : splitSeedBits (seedPQLen n) (seedTradLen n) (prg seed) with
        | none => simp
        | some s => cases h1 : derivePQ n s.1 <;> cases h2 : randomScalar n d s.2 <;>
            simp [eval_sharedSeedGGameBody_eq helem_eq, h1, h2]
  have e1 : g1 = distinguishingGame
      ((BitString.uniformList (seedPQLen n)).map fun s => encOptWordPair (derivePQ n s)) dPQ := by
    have hsplit := congrArg (·.bind fun seeds? => (setup n).bind fun d =>
        seeds?.elim (PMF.pure false) fun s => body d (derivePQ n s.1) (randomScalar n d s.2))
      (map_splitSeedBits_uniformList (seedPQLen n) (seedTradLen n))
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, pmf_norm,
      Option.elim_some, Function.comp_def] at hsplit
    rw [hPQDist _ (derivePQ n)]
    refine Eq.trans ?_ (hsplit.trans (by pmf_swap))
    simp only [g1, distinguishingGame_eq_bind, dPRG, sharedSeedGToPRG, body, pmf_norm, hsetupEq]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun d _ => by
        cases splitSeedBits (seedPQLen n) (seedTradLen n) w <;> simp
  have e2 : g2 = (setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
      ProbComp.eval (dSc (n, d, (randomScalar n d s).map (· % F.order d))) := by
    simp only [g2, hPQDist _ some, body, dSc, sharedSeedGToRandomScalar, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
      (PMF.bind_comm _ _ _).trans <| Probability.PMF.bind_congr_on_support _ _ _ fun s _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun k _ => by
          cases randomScalar n d s <;>
            simp [eval_sharedSeedGGameBody_eq helem_eq, ZMod.natCast_mod]
  have e3 :
      ((setup n).bind fun d => (F.sampleExp n d).eval.bind fun b => (dSc (n, d, some b)).eval) =
      if isReal then hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n
      else hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n := by
    cases isReal <;> simp only [Bool.false_eq_true, ↓reduceIte, hybridROMCCA2RealGame,
      hybridROMCCA2IdealGame, dSc, sharedSeedGToRandomScalar, ProbComp.eval_bind,
      eval_sharedSeedGGameBody_eq helem_eq] <;>
      exact Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
        (Probability.PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _).trans
          (PMF.bind_comm _ _ _)
  rw [e0, ← e3]
  game_trans [g1, g2] using [le_rfl,
    le_of_eq (congrArg (Game.advantage · _) e1), le_of_eq (congrArg (Game.advantage · _) e2)]

/-- **Shared-seed `SharedSeedROMINDCCA2` transfer (`UG` / `CG`)**
([ConnollyBarnesGrubbs2026], Sections 4.2, 5.1.1, 5.2, and 6.2.1, and PR `#130` Section 6.4.1):
if `prg` is a `PseudorandomGenerator`, `derivePQ` is computationally indistinguishable from
`kemPQ.keyGen`, `(randomScalar n d s).map (· % F.order d)` is computationally indistinguishable from
`F.sampleExp n d`, and the expanded-key nominal-group combiner satisfies `HybridROMINDCCA2`, then
the shared-seed combiner satisfies `SharedSeedROMINDCCA2`.

Formal-setting notes: derives static `bNat` via closed standard-model `prg`, `derivePQ`, and
`randomScalar` (no KDF random-oracle access) from a fixed `n`-bit seed (strict stretch
`∀ n, n < seedPQLen n + seedTradLen n` including `n = 0`) while sampling ephemeral `aNat` via
`F.sampleExp n d`; coerces `bNat` into `ZMod (F.order d)` without rejecting `0` unless
`randomScalar` or `E.toSharedSecret` rejects it; requires a PPT `setupProb` realizing `setup` and
polytime `elemToSS` realizing `E.toSharedSecret`, comparing
`(randomScalar n d s).map (· % F.order d)` against `F.sampleExp n d` (not `RandomScalarDistEq` /
uniform nonzero scalars); returns `false` on
`splitSeedBits`/`derivePQ`/`randomScalar`/`E.toSharedSecret = none` with unbundled correctness,
non-failure, and efficiency; and inherits all `HybridROMINDCCA2` deviations (classical lazy ROM,
prime-order `DecodablePrimeOrderGroupFamily`, approximate `F.sampleExp` within `1 / 2 ^ n`
including `0`, framed bit-string encodings, infallible closed `kemPQ.keyGen`/`kemPQ.encaps`,
two-experiment `Adv_CCA' = 2 * Adv_CCA`, and no bridge to `Frameworks.lean` / `expandDecapsKeyG`).
-/
theorem sharedSeedROMINDCCA2_of_expanded {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc} {setupProb : ℕ → ProbComp F.Desc}
    (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    (hsetupEq : ∀ n, ProbComp.eval (setupProb n) = setup n)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {prg : List Bool → List Bool} {seedPQLen seedTradLen : ℕ → ℕ}
    (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    (hseedTrad : ComputableInPolyTime seedTradLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptWordPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hrand : ComputableInPolyTime (fun p : ℕ × F.Desc × List Bool => randomScalar p.1 p.2.1 p.2.2)
      (encRandomScalarInput F.toPrimeOrderGroupFamily) (encSilentOption encNat))
    (hPRG : PseudorandomGenerator prg (fun n => seedPQLen n + seedTradLen n))
    (hPQDerive : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (seedPQLen n)).map fun s => encOptWordPair (derivePQ n s))
      (fun n => (ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptWordPair (some k)))
    (hRandScalar : Game.Indistinguishable
      (fun (D : ℕ × F.Desc × Option ℕ → ProbComp Bool) n =>
        (setup n).bind fun d => (BitString.uniformList (seedTradLen n)).bind fun s =>
          ProbComp.eval (D (n, d, (randomScalar n d s).map (· % F.order d))))
      (fun (D : ℕ × F.Desc × Option ℕ → ProbComp Bool) n =>
        (setup n).bind fun d => (ProbComp.eval (F.sampleExp n d)).bind fun b =>
          ProbComp.eval (D (n, d, some b)))
      (IsPPTOn (encRandomScalarDistInput F.toPrimeOrderGroupFamily) encBool))
    (hExpanded : HybridROMINDCCA2 F E setup kemPQ ctx outLen) :
    SharedSeedROMINDCCA2 F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
      randomScalar := by
  intro A hA
  let D_prg b := sharedSeedGToPRG F setupProb elemToSS kemPQ ctx outLen seedPQLen seedTradLen
    derivePQ randomScalar b A
  let D_pq b := sharedSeedGToPQDerive F setupProb elemToSS kemPQ ctx outLen seedTradLen
    randomScalar b A
  let D_sc b := sharedSeedGToRandomScalar F elemToSS kemPQ ctx outLen b A
  have hPRG_r := hPRG.indistinguishable (D_prg true) (isPPT_sharedSeedGToPRG hsetup helem hEffPQ
    hctx houtLen hseedPQ hseedTrad hderivePQ hrand true hA)
  have hPRG_i := hPRG.indistinguishable (D_prg false) (isPPT_sharedSeedGToPRG hsetup helem hEffPQ
    hctx houtLen hseedPQ hseedTrad hderivePQ hrand false hA)
  have hPQ_r := hPQDerive (D_pq true) (isPPT_sharedSeedGToPQDerive hsetup helem hEffPQ hctx houtLen
    hseedTrad hrand true hA)
  have hPQ_i := hPQDerive (D_pq false) (isPPT_sharedSeedGToPQDerive hsetup helem hEffPQ hctx houtLen
    hseedTrad hrand false hA)
  have hSc_r := hRandScalar (D_sc true)
    (isPPTOn_sharedSeedGToRandomScalar helem hEffPQ hctx houtLen true hA)
  have hSc_i := hRandScalar (D_sc false)
    (isPPTOn_sharedSeedGToRandomScalar helem hEffPQ hctx houtLen false hA)
  have hExp := hExpanded A hA
  let dPQ₀ n := (BitString.uniformList (seedPQLen n)).map fun s => encOptWordPair (derivePQ n s)
  let dPQ₁ n := (ProbComp.eval (kemPQ.keyGen n)).map fun k => encOptWordPair (some k)
  let gSc₀ (flag : Bool) n := (setup n).bind fun d =>
    (BitString.uniformList (seedTradLen n)).bind fun s =>
      ProbComp.eval (D_sc flag (n, d, (randomScalar n d s).map (· % F.order d)))
  let gSc₁ (flag : Bool) n := (setup n).bind fun d =>
    (ProbComp.eval (F.sampleExp n d)).bind fun b => ProbComp.eval (D_sc flag (n, d, some b))
  have hle : ∀ n, Game.advantage
      (sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
        randomScalar A n)
      (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg seedPQLen seedTradLen derivePQ
        randomScalar A n) ≤
      (Game.advantage (distinguishingGame (generatorEnsemble prg n) (D_prg true n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) (D_prg true n)) +
      Game.advantage (distinguishingGame (dPQ₀ n) (D_pq true n))
        (distinguishingGame (dPQ₁ n) (D_pq true n)) +
      Game.advantage (gSc₀ true n) (gSc₁ true n)) +
      Game.advantage (hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n)
        (hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) +
      (Game.advantage (distinguishingGame (generatorEnsemble prg n) (D_prg false n))
        (distinguishingGame (BitString.uniformList (seedPQLen n + seedTradLen n)) (D_prg false n)) +
      Game.advantage (distinguishingGame (dPQ₀ n) (D_pq false n))
        (distinguishingGame (dPQ₁ n) (D_pq false n)) +
      Game.advantage (gSc₀ false n) (gSc₁ false n)) := fun n => by
    have hr := advantage_sharedSeedG_single_side_le hsetupEq helem_eq kemPQ ctx outLen prg
      seedPQLen seedTradLen derivePQ randomScalar true A n
    have hi := advantage_sharedSeedG_single_side_le hsetupEq helem_eq kemPQ ctx outLen prg
      seedPQLen seedTradLen derivePQ randomScalar false A n
    simp only [↓reduceIte, Bool.false_eq_true] at hr hi
    game_trans [hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n,
      hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n]
      using [hr, le_rfl, (Game.advantage_comm _ _).trans_le hi]
  negligible using hle

/-! ### Section 4: Checked Negative Witness (Constant-PRG Attack) -/

/-- Uniform strict-PPT attack breaking `SharedSeedROMINDCCA2` when `prg` is constant (`false` bits)
and `randomScalar` returns `some 1`: recovers `ssPQ` via the fixed `skPQ`, recovers `ssT` via
`elemToSS (d, ctT)` (since `b = 1`), queries the `.kdf` random oracle on `q*`, and compares with
`challenge.key`. -/
private def constPRGSharedSeedGAttack (F : PrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (seedPQLen : ℕ → ℕ) (derivePQ : ℕ → List Bool → Option (List Bool × List Bool)) :
    HybridROMCCA2Adversary F where
  phase1 _ := pure []
  phase2 input :=
    let s₁ := List.replicate (seedPQLen input.secParam) false
    match derivePQ input.secParam s₁ with
    | none => pure false
    | some (_, skPQ) =>
      match kemPQ.decaps input.secParam skPQ input.challenge.ctPQ,
          elemToSS (input.challenge.groupParameters, input.challenge.ctTrad) with
      | some ssPQ, some ssT => do
        let q := encKDFInput ⟨ssPQ, ssT,
          ctx ⟨input.secParam, input.challenge.ctPQ, input.challenge.ctTrad,
            input.challenge.pkPQ, input.challenge.pkTrad⟩⟩
        let k ← List.take input.challenge.key.length <$> ProbOracleComp.query (HybridROMOp.kdf, q)
        return (input.challenge.key == k)
      | _, _ => pure false

private theorem isPPT_constPRGSharedSeedGAttack {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {seedPQLen : ℕ → ℕ} (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptWordPair) :
    (constPRGSharedSeedGAttack F.toPrimeOrderGroupFamily elemToSS kemPQ ctx seedPQLen
      derivePQ).IsPPT where
  phase1 := (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
  phase2 := by
    have _ := hEffPQ.decaps_poly
    have _ : ComputableInPolyTime (fun n : ℕ => List.replicate (seedPQLen n) false)
        encUnary encBits := by realize_ppt
    unfold constPRGSharedSeedGAttack
    dsimp only
    realize_oracle_ppt

/-- **Checked negative witness for `SharedSeedROMINDCCA2`**: replacing the PRG by a constant
all-zero bit string breaks `SharedSeedROMINDCCA2` with advantage at least `1 / 2` (whenever
`1 ≤ outLen n` eventually, `E.toSharedSecret` is total via `hTotal`, and `randomScalar` returns
`some 1` on the all-`false` seed via `hScalarOne`), showing the `PseudorandomGenerator` hypothesis
cannot be dropped. -/
theorem not_sharedSeedROMINDCCA2_constPRG {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hTotal : ∀ d (P : F.Carrier d), (E.toSharedSecret d P).isSome)
    {kemPQ : WordKEM} (hEffPQ : kemPQ.Efficient)
    {ctx : ContextInput → List Bool} (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {outLen : ℕ → ℕ} (houtLen : ∀ᶠ n in Filter.atTop, 1 ≤ outLen n)
    {seedPQLen seedTradLen : ℕ → ℕ} (hseedPQ : ComputableInPolyTime seedPQLen encUnary encUnary)
    {derivePQ : ℕ → List Bool → Option (List Bool × List Bool)}
    (hderivePQ : ComputableInPolyTime (fun p : ℕ × List Bool => derivePQ p.1 p.2)
      (encProd encUnary encBits) encOptWordPair)
    {randomScalar : ℕ → F.Desc → List Bool → Option ℕ}
    (hDeriveOK : ∀ n, ∃ pq,
      derivePQ n (List.replicate (seedPQLen n) false) = some pq ∧
      ∀ e ∈ (ProbComp.eval (kemPQ.encaps n pq.1)).support, kemPQ.decaps n pq.2 e.2 = some e.1)
    (hScalarOne : ∀ n d, d ∈ (setup n).support →
      randomScalar n d (List.replicate (seedTradLen n) false) = some 1) :
    ¬ SharedSeedROMINDCCA2 F E setup kemPQ ctx outLen
        (fun s => List.replicate (seedPQLen s.length + seedTradLen s.length) false)
        seedPQLen seedTradLen derivePQ randomScalar := by
  intro hSec
  let prg0 (s : List Bool) := List.replicate (seedPQLen s.length + seedTradLen s.length) false
  let A := constPRGSharedSeedGAttack F.toPrimeOrderGroupFamily elemToSS kemPQ ctx seedPQLen derivePQ
  refine not_negligible_of_eventually_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
    (hSec A (isPPT_constPRGSharedSeedGAttack helem hEffPQ hctx hseedPQ hderivePQ))
  filter_upwards [houtLen] with n hn
  obtain ⟨pq, hpq, hcpq⟩ := hDeriveOK n
  have hGame (isReal : Bool) : sharedSeedROMCCA2Game F E setup kemPQ ctx outLen prg0
      seedPQLen seedTradLen derivePQ randomScalar isReal A n =
      if isReal then PMF.pure true
      else (BitString.uniformList (outLen n)).bind fun kStar =>
        (BitString.uniformList (outLen n)).bind fun k => PMF.pure (kStar == k) := by
    simp only [sharedSeedROMCCA2Game]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun d hd =>
      (Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    simp only [prg0, splitSeedBits, BitString.length_of_mem_support_uniformList hseed,
      List.length_replicate, beq_self_eq_true, ↓reduceIte, List.take_replicate,
      List.drop_replicate, Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      hpq, hScalarOne n d hd, Option.bind_some, Option.map_some, hybridROMCCA2WithKey, A,
      constPRGSharedSeedGAttack, ProbOracleComp.runWith_pure, PMF.pure_bind, Nat.cast_one,
      mul_one]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun aNat _ =>
      (Probability.PMF.bind_congr_on_support _ _ _ fun ePQ hePQ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    obtain ⟨_, hss⟩ := Option.isSome_iff_exists.mp
      (hTotal d ((aNat : ZMod (F.order d)) • F.generator d))
    cases isReal
    all_goals simp only [hss, hcpq ePQ hePQ, helem_eq, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, hybridROMOracleHandler, routeHybridROMQuery,
      RandomOracle.answer_of_none _ (fun _ => none) _ rfl, PMF.map_bind, PMF.bind_map,
      Function.comp_def, PMF.pure_map, Prod.map_apply]
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun kStar hkStar =>
        Probability.PMF.bind_congr_on_support _ _ _ fun k hk => by
          simp only [BitString.length_of_mem_support_uniformList hkStar,
            ← BitString.length_of_mem_support_uniformList hk, List.take_length]
    · simp only [RandomOracle.answer_of_some _ _ _ _ (Function.update_self _ _ _),
        PMF.pure_bind, Prod.map_apply, List.take_length, beq_self_eq_true, PMF.bind_const]
  have hIdeal : Game.succProbability (sharedSeedROMCCA2IdealGame F E setup kemPQ ctx outLen prg0
      seedPQLen seedTradLen derivePQ randomScalar A n) ≤ 1 / 2 := by
    rw [sharedSeedROMCCA2IdealGame, hGame false]
    exact Game.succProbability_bind_le_of_support _ _ fun kStar _ =>
      Game.succProbability_uniformList_beq_le_half hn kStar
  have hReal : sharedSeedROMCCA2RealGame F E setup kemPQ ctx outLen prg0 seedPQLen seedTradLen
      derivePQ randomScalar A n = PMF.pure true := by
    simpa only [sharedSeedROMCCA2RealGame, ↓reduceIte] using hGame true
  rw [hReal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact le_tsub_of_add_le_left
    ((add_le_add_left hIdeal (1 / 2)).trans (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 ≤ 1))

end Cslib.Crypto.Protocols.KEM.HybridCombiner
