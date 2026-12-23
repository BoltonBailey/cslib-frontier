/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CCA2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Full Pre+Post-Challenge IND-CCA2 Security for Hybrid KEM Combiners (PQ Leg and Universal Combiner)

This module proves full pre- and post-challenge `WordKEM.INDCCA2` security
([ConnollyBarnesGrubbs2026], Sections 6.2.1 and 6.4.1, commit `7f5e2c605c22` and PR `#130`
`f66e61012992`; [CramerShoup2003], Section 7.1.2) for expanded-key hybrid KEM combiners built
on `hybridWordKEM` (`CslibFrontier/Crypto/Protocols/KEM/HybridCombiner.lean`):

1. **General PQ / left-component IND-CCA2 leg (`hybridWordKEM_indCCA2_of_left`)**: whenever
   `kem₁` is pre+post-challenge `WordKEM.INDCCA2`-secure with exact (`δ = 0`) correctness
   (`WordKEM.Correct`), `kdfLeft kdf` is a `PseudorandomFunctionOver`, and
   `CombinerDistinct kem₁ kem₂ ctx` holds, `hybridWordKEM` is `WordKEM.INDCCA2`-secure with `kem₂`
   completely arbitrary (neither security nor correctness required, covering UG, UK/QSF, CG, CK,
   and two-KEM X-Wing on the post-quantum leg). Explicit uniform strict oracle-PPT reductions
   `hybridToLeftKEMCCA2` and `hybridToLeftPRF2` carry both Phase 1 (pre-challenge decapsulation)
   and Phase 2 (post-challenge decapsulation with explicit rejection on either component).
2. **Component-swap symmetry (`hybridWordKEM_indCCA2_of_right`,
   `qsfWordKEM_bestOfBothWorlds_indCCA2`)**: full pre+post-challenge best-of-both-worlds IND-CCA2
   for universal combiners (`qsfWordKEM` / UK) under exact (`δ = 0`) correctness on the secure leg,
   without any binding hypothesis on either component.

See `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CKINDCCA2` for the computational `C2PRI`
puncturing hop completing the traditional leg of CK and two-KEM X-Wing; the random-oracle
Encoded-Gap-DH traditional leg (UG and CG) and PR `#130` Section 6.4.1 shared-seed transfer are
split into follow-up modules of `#20918`.

## Model boundaries and formal-setting differences

Compared with the draft specification ([ConnollyBarnesGrubbs2026], Sections 5.4, 5.6, 6.2.1, and
PR `#130` Section 6.4.1):

* **Expanded-key format**: `hybridWordKEM` stores expanded component secret keys rather than the
  Section 5.2 shared-seed `DeriveKeyPair` representation (the shared-seed transfer is in a
  follow-up module of `#20918`).
* **Exact (`δ = 0`) correctness**: `hybridWordKEM_indCCA2_of_left`,
  `hybridWordKEM_indCCA2_of_right`, and `qsfWordKEM_bestOfBothWorlds_indCCA2` require exact
  zero-failure `WordKEM.Correct` on the secure component; nonzero decryption-failure
  `δ`-correctness (such as ML-KEM's `δ > 0`) is outside this module and tracked under `#20918`.
* **Equal `n`-bit shared secrets and infallible `keyGen`/`encaps`**: `WordKEM.WellFormed` fixes
  both component shared-secret lengths to `n` bits (with arbitrary KDF output length `outLen n`),
  and `WordKEM.keyGen` / `WordKEM.encaps` are total (`ProbComp` without `Option`), while `decaps`
  returns `Option` with explicit `none` rejection.
* **Framed bit-string encodings**: keys and ciphertexts are encoded as `List Bool` words via
  `encHybridPublicKey` / `encHybridCiphertext` rather than fixed-width byte strings, with no formal
  bridge yet to `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks`.
* **Classical uniform strict-PPT & standard-model dual-PRF**: adversaries are classical uniform
  strict oracle-PPT (`KEMCCA2Adversary.IsPPT`, not QPT), `kdfLeft` / `kdfRight` use standard-model
  `PseudorandomFunctionOver`, and `WordKEM.INDCCA2` uses the two-experiment `AdvCCA'` formulation
  (`kemCCA2RealGame` vs `kemCCA2IdealGame`, equivalent up to factor 2 to single-bit guessing).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.c2priWordContext`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ckWordKEM`: parameterized C2PRI-combiner context
  (`ct₂ ++ pk₂ ++ label n`, generalizing `xWingWordContext`) and word-level CK combiner.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridToLeftKEMCCA2`: two-stage pre+post-challenge
  left-component IND-CCA2 reduction.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Phase1KeyInput`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.encPhase1KeyInput`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridLocalPhase1`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridToLeftPRF2`: local Phase-1 simulator and
  two-stage left-keyed PRF reduction making zero PRF queries in Phase 1.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.swapHybridCCA2Adversary`: certified two-stage
  component-swap symmetry adapter.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_hybridToLeftKEMCCA2`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_hybridLocalPhase1`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isOraclePPT_hybridToLeftPRF2`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPT_swapHybridCCA2Adversary`: uniform strict
  (oracle-)PPT certificates for every reduction.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_hybridWordKEM_cca2_le_left`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridWordKEM_indCCA2_of_left`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridWordKEM_indCCA2_of_right`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.qsfWordKEM_bestOfBothWorlds_indCCA2`: concrete bounds
  and asymptotic full pre+post-challenge `WordKEM.INDCCA2` security.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.not_wordINDCCA2_naiveCombiner`: checked negative
  witness refuting `WordKEM.INDCCA2` for ciphertext-dropping combiners.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.4, 5.6, 6.1.1, 6.2.1, and PR `#130`
  Section 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`).
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Parameterized C2PRI Combiner (`ckWordKEM`) -/

/-- Context serialization `ct₂ ++ pk₂ ++ label n` for CFRG C2PRI combiners (CG / CK,
[ConnollyBarnesGrubbs2026], Sections 5.5–5.6), generalizing `xWingWordContext`. -/
@[expose] def c2priWordContext (label : ℕ → List Bool) (c : ContextInput) : List Bool :=
  c.ct₂ ++ c.pk₂ ++ label c.secParam

/-- Word-level CK hybrid KEM combiner ([ConnollyBarnesGrubbs2026], Section 5.6) using
`c2priWordContext label`. -/
@[expose] def ckWordKEM (kemPQ kemTrad : WordKEM) (kdf : KDFInput → List Bool)
    (label : ℕ → List Bool) : WordKEM :=
  hybridWordKEM kemPQ kemTrad kdf (c2priWordContext label)

/-- Setting `label := fun _ => xWingLabelBits` recovers `xWingWordContext` definitionally. -/
@[simp, scoped grind =] theorem c2priWordContext_xWing :
    c2priWordContext (fun _ => xWingLabelBits) = xWingWordContext := rfl

/-- `c2priWordContext label` unconditionally satisfies `CombinerDistinct` on the PQ-secure leg
for every well-formed traditional component `kemTrad`. -/
theorem combinerDistinct_c2pri_pq {kemPQ kemTrad : WordKEM} (label : ℕ → List Bool)
    (hWF2 : kemTrad.WellFormed) :
    CombinerDistinct kemPQ kemTrad (c2priWordContext label) := by
  intro n k1 k2 _ hk2 e1 e2 _ he2 ct₂ ss₂ hsp2 hne hdec2 heq
  obtain ⟨hss2Star, hct2Star⟩ := hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 hk2) he2
  simp only [c2priWordContext, List.append_assoc] at heq
  obtain ⟨_, h1⟩ := List.append_inj heq
    ((hWF2.decaps_length n k2.2 ct₂ ss₂ hdec2).trans hss2Star.symm)
  exact hne (List.append_inj h1 ((hWF2.ctSpace_length n ct₂ hsp2).trans hct2Star.symm)).1

/-! ### Section 2: Pre+Post-Challenge Left-Component Reductions & Certificates -/

/-- State passed from Phase 1 to Phase 2 inside `hybridToLeftKEMCCA2`: the inner adversary's
saved state word together with the freshly sampled second-component key pair `(pk₂, sk₂)`. -/
private structure HybridCCA2State where
  /-- Saved state word emitted by `A.phase1`. -/
  advState : List Bool
  /-- Second-component encapsulation key `pk₂`. -/
  pk₂ : List Bool
  /-- Second-component decapsulation key `sk₂`. -/
  sk₂ : List Bool
  deriving DecidableEq

/-- Framing encoding and total polynomial-time decoder for `HybridCCA2State`. -/
private dec_structure encHybridCCA2State decHybridCCA2State : HybridCCA2State where
  advState : Decoder.bits, pk₂ : Decoder.bits, sk₂ : Decoder.bits

/-- Bundled input `(n, pk₁, sk₁, pk₂, sk₂)` to local Phase-1 simulation `hybridLocalPhase1`. -/
structure Phase1KeyInput where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- First-component encapsulation key `pk₁`. -/
  pk₁ : List Bool
  /-- First-component decapsulation key `sk₁`. -/
  sk₁ : List Bool
  /-- Second-component encapsulation key `pk₂`. -/
  pk₂ : List Bool
  /-- Second-component decapsulation key `sk₂`. -/
  sk₂ : List Bool
  deriving DecidableEq

/-- Framed encoding of `Phase1KeyInput`. -/
enc_structure encPhase1KeyInput : Phase1KeyInput where
  secParam : encUnary, pk₁ : encBits, sk₁ : encBits, pk₂ : encBits, sk₂ : encBits

/-- Stateless Phase-1 decapsulation handler for the left-component (`kem₁`) CCA2 reduction:
validates canonical framing and both component ciphertext spaces, queries `kem₁`'s Phase-1 oracle
on `ct.pq`, decapsulates `ct.trad` locally with `sk₂`, and explicitly rejects (`[]`) if either
component fails. -/
private def hybridLeftCCA2Phase1Handler (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (n : ℕ) (pk₁ pk₂ sk₂ : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let ct := decHybridCiphertext.decode req.2
  if !(isCanonicalHybridCT req.2 && kem₁.ctSpace n ct.pq && kem₂.ctSpace n ct.trad) then
    pure []
  else do
    let reply ← List.take (n + 1) <$> ProbOracleComp.query ((), ct.pq)
    return encSilentOption encBits
      (((Decoder.option Decoder.bits).decode reply).elim none fun ss₁ =>
        (kem₂.decaps n sk₂ ct.trad).elim none fun ss₂ =>
          some (kdf ⟨ss₁, ss₂, ctx ⟨n, ct.pq, ct.trad, pk₁, pk₂⟩⟩))

/-- Explicit two-stage `kem₁` IND-CCA2 reduction for `hybridWordKEM kem₁ kem₂ kdf ctx`, reusing
`hybridLeftCCAHandler` in Phase 2. -/
noncomputable def hybridToLeftKEMCCA2 (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (showReal : Bool)
    (A : KEMCCA2Adversary) : KEMCCA2Adversary where
  phase1 n pk₁ := do
    let k2 ← ProbOracleComp.sample (kem₂.keyGen n)
    let stA ← ProbOracleComp.simulate
      (hybridLeftCCA2Phase1Handler kem₁ kem₂ kdf ctx n pk₁ k2.1 k2.2)
      (A.phase1 n (encHybridPublicKey ⟨pk₁, k2.1⟩))
    return encHybridCCA2State ⟨stA, k2.1, k2.2⟩
  phase2 n state input := do
    let st := decHybridCCA2State.decode state
    let (pk₁, ss₁Chal, ct₁Star) := decKEMChallenge.decode input
    let e2 ← ProbOracleComp.sample (kem₂.encaps n st.pk₂)
    let kStar ← ProbOracleComp.sample
      (if showReal then pure (kdf ⟨ss₁Chal, e2.1, ctx ⟨n, ct₁Star, e2.2, pk₁, st.pk₂⟩⟩)
       else BitString.sampleList (outLen n))
    let chal := encKEMChallenge (encHybridPublicKey ⟨pk₁, st.pk₂⟩,
      (kStar, encHybridCiphertext ⟨ct₁Star, e2.2⟩))
    ProbOracleComp.simulate
      (hybridLeftCCAHandler kem₁ kem₂ kdf ctx n pk₁ ss₁Chal ct₁Star st.pk₂ st.sk₂ e2.2)
      (A.phase2 n st.advState chal)

/-- Run `A.phase1` locally against the expanded-key Phase-1 decapsulation oracle of
`hybridWordKEM kem₁ kem₂ kdf ctx` (closed `ProbComp`, zero external PRF oracle queries). -/
def hybridLocalPhase1 (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (A : KEMCCA2Adversary)
    (p : Phase1KeyInput) : ProbComp (List Bool) :=
  let H := hybridWordKEM kem₁ kem₂ kdf ctx
  let pkH := encHybridPublicKey ⟨p.pk₁, p.pk₂⟩
  let skH := encHybridSecretKey ⟨p.sk₁, p.sk₂, p.pk₁, p.pk₂⟩
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (cca2Phase1Oracle encBits
        (fun n sk q => if H.ctSpace n q then H.decaps n sk q else none) p.secParam skH))
    (A.phase1 p.secParam pkH)).run ()

/-- Explicit two-stage left-PRF (`kdfLeft kdf`) distinguisher for `hybridWordKEM`: runs Phase 1
locally via `hybridLocalPhase1` (making zero PRF queries) and then runs `hybridToLeftPRFBody`
on `A.phase2 n stA`. -/
@[expose] noncomputable def hybridToLeftPRF2 (kem₁ kem₂ : WordKEM) (kdf : KDFInput → List Bool)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ) (showReal : Bool)
    (A : KEMCCA2Adversary) : OracleDistinguisher :=
  fun n _ => do
    let k1 ← ProbOracleComp.sample (kem₁.keyGen n)
    let k2 ← ProbOracleComp.sample (kem₂.keyGen n)
    let stA ← ProbOracleComp.sample
      (hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨n, k1.1, k1.2, k2.1, k2.2⟩)
    let e1 ← ProbOracleComp.sample (kem₁.encaps n k1.1)
    let e2 ← ProbOracleComp.sample (kem₂.encaps n k2.1)
    hybridToLeftPRFBody kem₁ kem₂ kdf ctx outLen showReal (fun m ch => A.phase2 m stA ch) n
      k1.1 k1.2 e1.2 k2.1 k2.2 e2.1 e2.2

/-- Certified two-stage symmetry adapter swapping the two hybrid KEM components in both
Phase 1 and Phase 2, reusing `swapHybridAdversary` for Phase 2. -/
def swapHybridCCA2Adversary (outLen : ℕ → ℕ) (A : KEMCCA2Adversary) : KEMCCA2Adversary where
  phase1 n pkWord :=
    let pk := decHybridPublicKey.decode pkWord
    ProbOracleComp.simulate
      (fun (req : Unit × List Bool) =>
        List.take (outLen n + 1) <$> ProbOracleComp.query ((), swapHybridCTWord req.2))
      (A.phase1 n (encHybridPublicKey ⟨pk.trad, pk.pq⟩))
  phase2 n state input :=
    swapHybridAdversary outLen (fun m ch => A.phase2 m state ch) n input

/-- **Uniform strict oracle-PPT certificate** for `hybridToLeftKEMCCA2`. -/
theorem isPPT_hybridToLeftKEMCCA2 {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen showReal A).IsPPT where
  phase1 := by
    have _ := hEff1.ctSpace_poly
    have _ := hEff2.ctSpace_poly
    have _ := hEff2.keyGen_ppt
    have _ := hEff2.decaps_poly
    have _ := hA.phase1
    have _ := (Decoder.option Decoder.bits).computableInPolyTime
    unfold hybridToLeftKEMCCA2
    dsimp only
    realize_oracle_ppt [hybridLeftCCA2Phase1Handler]
  phase2 := by
    have _ := hEff1.ctSpace_poly
    have _ := hEff2.ctSpace_poly
    have _ := hEff2.encaps_ppt
    have _ := hEff2.decaps_poly
    have _ := hA.phase2
    have _ := (Decoder.option Decoder.bits).computableInPolyTime
    unfold hybridToLeftKEMCCA2
    dsimp only
    realize_oracle_ppt [hybridLeftCCAHandler]

/-- **Uniform strict-PPT certificate** for `hybridLocalPhase1`. -/
theorem isPPTOn_hybridLocalPhase1 {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn encPhase1KeyInput encBits (hybridLocalPhase1 kem₁ kem₂ kdf ctx A) := by
  have _ := hEff1.ctSpace_poly
  have _ := hEff2.ctSpace_poly
  have _ := hEff1.decaps_poly
  have _ := hEff2.decaps_poly
  let H := hybridWordKEM kem₁ kem₂ kdf ctx
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        if H.ctSpace p.1 p.2.2 then H.decaps p.1 p.2.1 p.2.2 else none)
      (encKeyedInput encBits) (encSilentOption encBits) := by
    realize_ppt [H, hybridWordKEM]
  have hrun := hA.phase1.on.run_interpret_preprocess_of_finite (input := encPhase1KeyInput)
    (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
    (prepare := fun p : Phase1KeyInput => (p.secParam, encHybridPublicKey ⟨p.pk₁, p.pk₂⟩))
    (handler := fun p req state =>
      cca2Phase1Oracle encBits
        (fun n sk q => if H.ctSpace n q then H.decaps n sk q else none)
        p.secParam (encHybridSecretKey ⟨p.sk₁, p.sk₂, p.pk₁, p.pk₂⟩) req state)
    (initial := fun _ => ())
    (by realize_ppt)
    (by realize_ppt [cca2Phase1Oracle, encHandlerCall])
    (by realize_ppt)
  exact hrun.map (ComputableInPolyTime.fst encBits (encFinEnum Unit))

/-- **Uniform strict oracle-PPT certificate** for `hybridToLeftPRF2`. -/
theorem isOraclePPT_hybridToLeftPRF2 {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (showReal : Bool) {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    IsOraclePPT encBool (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen showReal A) := by
  have _ := hEff1.ctSpace_poly
  have _ := hEff1.keyGen_ppt
  have _ := hEff1.encaps_ppt
  have _ := hEff1.decaps_poly
  have _ := hEff2.ctSpace_poly
  have _ := hEff2.keyGen_ppt
  have _ := hEff2.encaps_ppt
  have _ := hEff2.decaps_poly
  have _ := hA.phase2
  have _ := isPPTOn_hybridLocalPhase1 hEff1 hEff2 hkdf hctx hA
  unfold hybridToLeftPRF2 hybridToLeftPRFBody
  realize_oracle_ppt [hybridLeftPRFHandler]

/-- **Uniform strict oracle-PPT certificate** for `swapHybridCCA2Adversary`. -/
theorem isPPT_swapHybridCCA2Adversary {outLen : ℕ → ℕ}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : KEMCCA2Adversary} (hA : A.IsPPT) :
    (swapHybridCCA2Adversary outLen A).IsPPT where
  phase1 := by
    have _ := hA.phase1
    unfold swapHybridCCA2Adversary
    dsimp only
    realize_oracle_ppt [swapHybridCTWord]
  phase2 := by
    have _ := hA.phase2
    unfold swapHybridCCA2Adversary swapHybridAdversary
    dsimp only
    realize_oracle_ppt [swapHybridCTWord]

/-! ### Section 3: Evaluation Helpers & Left-Leg Game Hops -/

section TwoStageHelpers

variable {kem₁ kem₂ : WordKEM} {kdf : KDFInput → List Bool} {ctx : ContextInput → List Bool}
variable {inLen outLen : ℕ → ℕ}

/-- Direct `ProbOracleComp.run` evaluation law for `hybridLocalPhase1`. -/
private theorem eval_hybridLocalPhase1_eq_run (kem₁ kem₂ : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool)
    (A : KEMCCA2Adversary) (p : Phase1KeyInput) :
    ProbComp.eval (hybridLocalPhase1 kem₁ kem₂ kdf ctx A p) =
      ProbComp.eval ((A.phase1 p.secParam (encHybridPublicKey ⟨p.pk₁, p.pk₂⟩)).run fun req =>
        pure (encSilentOption encBits
          (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace p.secParam req.2 then
            (hybridWordKEM kem₁ kem₂ kdf ctx).decaps p.secParam
              (encHybridSecretKey ⟨p.sk₁, p.sk₂, p.pk₁, p.pk₂⟩) req.2
          else none))) := by
  simp only [hybridLocalPhase1, cca2Phase1Oracle, runWith_norm, pmf_norm,
    ProbOracleComp.runWith_pure_state, PMF.map_comp, Function.comp_def]

/-- Direct `ProbOracleComp.run` evaluation law for `hybridWordKEM` in real and ideal CCA2 games. -/
private theorem eval_hybridWordKEM_cca2Game_eq_run (kem₁ kem₂ : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (isReal : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (if isReal then kemCCA2RealGame (hybridWordKEM kem₁ kem₂ kdf ctx) A n
      else kemCCA2IdealGame (hybridWordKEM kem₁ kem₂ kdf ctx) outLen A n) =
      ProbComp.eval (do
        let k1 ← kem₁.keyGen n
        let k2 ← kem₂.keyGen n
        let stA ← hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨n, k1.1, k1.2, k2.1, k2.2⟩
        let e1 ← kem₁.encaps n k1.1
        let e2 ← kem₂.encaps n k2.1
        (if isReal then pure (kdf ⟨e1.1, e2.1, ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩⟩)
          else BitString.sampleList (outLen n)) >>= fun kStar =>
          (A.phase2 n stA (encKEMChallenge (encHybridPublicKey ⟨k1.1, k2.1⟩,
            (kStar, encHybridCiphertext ⟨e1.2, e2.2⟩)))).run fun req =>
            pure (if req.2 == encHybridCiphertext ⟨e1.2, e2.2⟩ then []
              else encSilentOption encBits
                (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
                  (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
                    (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) req.2
                else none))) := by
  cases isReal with
  | true =>
    simp only [↓reduceIte, eval_kemCCA2RealGame_eq_run, ProbComp.eval_bind,
      eval_hybridLocalPhase1_eq_run, pure_bind]
    conv_lhs => arg 1; simp only [hybridWordKEM]
    simp only [pmf_norm]
    peel_binds k1 k2 stA
    conv_lhs => arg 1; simp only [hybridWordKEM, Decoder.decode_enc]
    simp only [pmf_norm]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, eval_kemCCA2IdealGame_eq_run, ProbComp.eval_bind,
      eval_hybridLocalPhase1_eq_run]
    conv_lhs => arg 1; simp only [hybridWordKEM]
    simp only [pmf_norm]
    peel_binds k1 k2 stA
    conv_lhs => arg 1; simp only [hybridWordKEM, Decoder.decode_enc]
    simp only [pmf_norm]

private theorem run_hybridLeftCCA2Phase1Handler (hWF1 : kem₁.WellFormed) (n : ℕ)
    (pk₁ sk₁ pk₂ sk₂ : List Bool) (req : Unit × List Bool) :
    (hybridLeftCCA2Phase1Handler kem₁ kem₂ kdf ctx n pk₁ pk₂ sk₂ req).run
        (fun q => pure (encSilentOption encBits
          (if kem₁.ctSpace n q.2 then kem₁.decaps n sk₁ q.2 else none))) =
      pure (encSilentOption encBits
        (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
          (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
            (encHybridSecretKey ⟨sk₁, sk₂, pk₁, pk₂⟩) req.2
        else none)) := by
  simp only [hybridLeftCCA2Phase1Handler, hybridWordKEM, Decoder.decode_enc]
  by_cases hvalid : (isCanonicalHybridCT req.2 &&
      kem₁.ctSpace n (decHybridCiphertext.decode req.2).pq &&
      kem₂.ctSpace n (decHybridCiphertext.decode req.2).trad) = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure,
      pure_bind]
    have hsp1 : kem₁.ctSpace n (decHybridCiphertext.decode req.2).pq = true := by
      cases h1 : isCanonicalHybridCT req.2 <;>
        cases h2 : kem₁.ctSpace n (decHybridCiphertext.decode req.2).pq <;>
        cases h3 : kem₂.ctSpace n (decHybridCiphertext.decode req.2).trad <;> simp_all
    simp only [hsp1, ↓reduceIte]
    have hlen : (encSilentOption encBits
        (kem₁.decaps n sk₁ (decHybridCiphertext.decode req.2).pq)).length ≤ n + 1 := by
      cases hd : kem₁.decaps n sk₁ (decHybridCiphertext.decode req.2).pq with
      | none => simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
      | some k =>
        simp only [encSilentOption_some, encBits_apply, List.length_cons,
          hWF1.decaps_length n sk₁ _ k hd, le_rfl]
    rw [List.take_of_length_le hlen, Decoder.decode_enc]
  · simp only [hvalid, Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, Bool.false_eq_true,
      encSilentOption_none]

/-- Exact game equality for `hybridToLeftKEMCCA2` in `kem₁`'s real CCA2 game. -/
theorem eval_kemCCA2RealGame_hybridToLeftKEMCCA2 (kem₂ : WordKEM)
    (kdf : KDFInput → List Bool) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (hWF1 : kem₁.WellFormed) (hCorr1 : kem₁.Correct) (showReal : Bool) (A : KEMCCA2Adversary)
    (n : ℕ) :
    ProbComp.eval (kemCCA2RealGame kem₁
      (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen showReal A) n) =
      ProbComp.eval (if showReal then kemCCA2RealGame (hybridWordKEM kem₁ kem₂ kdf ctx) A n
        else kemCCA2IdealGame (hybridWordKEM kem₁ kem₂ kdf ctx) outLen A n) := by
  rw [eval_kemCCA2RealGame_eq_run, eval_hybridWordKEM_cca2Game_eq_run]
  simp only [hybridToLeftKEMCCA2, eval_hybridLocalPhase1_eq_run, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbOracleComp.run_simulate, pmf_norm]
  peel_binds k1 k2
  simp_rw [run_hybridLeftCCA2Phase1Handler hWF1]
  peel_binds stA e1
  simp only [Decoder.decode_enc, pmf_norm]
  peel_binds e2 kStar
  congr 2
  exact funext (run_hybridLeftCCAHandler_eq_real hWF1 hCorr1 k1_mem e1_mem k2.1 k2.2 e2.2)

/-- Exact game equality bridging `kem₁`'s ideal CCA2 game to `kdfLeft`'s real PRF game. -/
theorem eval_kemCCA2IdealGame_hybridToLeftKEMCCA2_eq_prfReal
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (showReal : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (kemCCA2IdealGame kem₁ id
      (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen showReal A) n) =
      ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
        (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen showReal A) n) := by
  rw [eval_kemCCA2IdealGame_eq_run]
  simp only [prfRealGame, hybridToLeftKEMCCA2, hybridToLeftPRF2, hybridToLeftPRFBody,
    eval_hybridLocalPhase1_eq_run, id_eq, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pure, ProbOracleComp.run_simulate, pmf_norm]
  peel_binds k1
  pmf_hoist (ProbComp.eval (kem₂.keyGen n))
  peel_binds k2
  simp_rw [run_hybridLeftCCA2Phase1Handler hWF1]
  pmf_hoist (ProbComp.eval ((A.phase1 n (encHybridPublicKey ⟨k1.1, k2.1⟩)).run fun req =>
    pure (encSilentOption encBits
      (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
        (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
          (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) req.2
      else none))))
  peel_binds stA
  pmf_hoist (ProbComp.eval (kem₁.encaps n k1.1))
  peel_binds e1
  simp only [Decoder.decode_enc, pmf_norm]
  pmf_hoist (ProbComp.eval (kem₂.encaps n k2.1))
  peel_binds e2 ss₁
  have hss₁Len : ss₁.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ ss₁_mem)
  have hHandler := funext (run_hybridLeftCCAHandler_eq_prf (kdf := kdf) (outLen := outLen)
    hWF1 hWF2 hctxLen hkdfLen k1_mem k2_mem e1_mem hss₁Len e2.2)
  cases showReal with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_simulate, ProbComp.eval_bind, hHandler]
  | true =>
    have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
    have hss2Star := (hWF2.encaps_length n k2.1 e2 (hWF2.pk_length n k2 k2_mem) e2_mem).1
    have hout := kdf_length_of_kdfLeft hkdfLen hss₁Len hss2Star hqLenStar
    simp only [↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
      ProbOracleComp.run_query, ProbOracleComp.run_simulate, ProbComp.eval_pure, PMF.pure_bind,
      map_pure, pure_bind, prfOracle, hqLenStar, kdfLeft_append kdf (hss2Star.trans hss₁Len.symm),
      List.take_of_length_le hout.le, hHandler]

private theorem eval_prfIdealGame_hybridToLeftPRF2_eq
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) (A : KEMCCA2Adversary) (n : ℕ) :
    ProbComp.eval (prfIdealGame inLen outLen
        (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n) =
      ProbComp.eval (prfIdealGame inLen outLen
        (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen false A) n) := by
  simp only [prfIdealGame, hybridToLeftPRF2, hybridToLeftPRFBody, ↓reduceIte,
    Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  pmf_hoist (ProbComp.eval (kem₁.keyGen n))
  pmf_hoist (ProbComp.eval (kem₂.keyGen n))
  peel_binds k2 k1
  pmf_hoist (ProbComp.eval (hybridLocalPhase1 kem₁ kem₂ kdf ctx A ⟨n, k1.1, k1.2, k2.1, k2.2⟩))
  peel_binds stA
  pmf_hoist (ProbComp.eval (kem₁.encaps n k1.1))
  pmf_hoist (ProbComp.eval (kem₂.encaps n k2.1))
  peel_binds e2 e1
  have hqLenStar := challenge_query_length hWF1 hWF2 hctxLen k1_mem k2_mem e1_mem e2_mem
  let xStar := BitString.ofList (inLen n) (e2.1 ++ ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩)
  simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_uniform,
    BitString.eval_sampleList, BitString.uniformList, map_pure, pmf_norm, randomFunctionOracle,
    hqLenStar, ↓reduceIte, List.take_of_length_le (List.length_ofFn.le)]
  rw [← PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => xStar) (fun _ _ => rfl)]
  peel_binds table y
  rw [Function.update_self, ProbOracleComp.run_simulate, ProbOracleComp.run_simulate]
  congr 2
  exact funext (run_hybridLeftPRFHandler_update_eq (kdf := kdf) hWF1 hWF2 hctxLen hDist
    k1_mem k2_mem e1_mem e2_mem table y)

/-- **Concrete per-parameter pre+post-challenge IND-CCA2 bound (left/PQ-secure leg)** for
`hybridWordKEM` under `CombinerDistinct`. -/
theorem advantage_hybridWordKEM_cca2_le_left
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr1 : kem₁.Correct)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hkdfLen : ∀ k q, q.length = inLen k.length → (kdfLeft kdf k q).length = outLen k.length)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) (A : KEMCCA2Adversary) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCA2RealGame (hybridWordKEM kem₁ kem₂ kdf ctx) A n))
        (ProbComp.eval (kemCCA2IdealGame (hybridWordKEM kem₁ kem₂ kdf ctx) outLen A n)) ≤
      Game.advantage
          (ProbComp.eval (kemCCA2RealGame kem₁
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen true A) n))
          (ProbComp.eval (kemCCA2IdealGame kem₁ id
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen true A) n)) +
      Game.advantage
          (ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n)) +
      Game.advantage
          (ProbComp.eval (prfRealGame inLen (kdfLeft kdf)
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen false A) n))
          (ProbComp.eval (prfIdealGame inLen outLen
            (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen false A) n)) +
      Game.advantage
          (ProbComp.eval (kemCCA2RealGame kem₁
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen false A) n))
          (ProbComp.eval (kemCCA2IdealGame kem₁ id
            (hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen false A) n)) := by
  let f := hybridToLeftKEMCCA2 kem₁ kem₂ kdf ctx outLen
  have h0 := eval_kemCCA2RealGame_hybridToLeftKEMCCA2 kem₂ kdf ctx outLen hWF1 hCorr1 true A n
  have h7 := eval_kemCCA2RealGame_hybridToLeftKEMCCA2 kem₂ kdf ctx outLen hWF1 hCorr1 false A n
  simp only [↓reduceIte, Bool.false_eq_true] at h0 h7
  have h12 := eval_kemCCA2IdealGame_hybridToLeftKEMCCA2_eq_prfReal hWF1 hWF2 hctxLen hkdfLen
    true A n
  have h65 := eval_kemCCA2IdealGame_hybridToLeftKEMCCA2_eq_prfReal hWF1 hWF2 hctxLen hkdfLen
    false A n
  have h34 := eval_prfIdealGame_hybridToLeftPRF2_eq (kdf := kdf) (outLen := outLen) hWF1 hWF2
    hctxLen hDist A n
  rw [← h0, ← h7, ← h12, ← h34, ← h65]
  game_trans [ProbComp.eval (kemCCA2IdealGame kem₁ id (f true A) n),
    ProbComp.eval (prfIdealGame inLen outLen
      (hybridToLeftPRF2 kem₁ kem₂ kdf ctx outLen true A) n),
    ProbComp.eval (kemCCA2IdealGame kem₁ id (f false A) n)] using [le_rfl, le_rfl, le_rfl, le_rfl]

/-- **Asymptotic full pre+post-challenge IND-CCA2 security (left/PQ-secure leg)** for
`hybridWordKEM` ([ConnollyBarnesGrubbs2026], Section 6.2.1): with `kem₂` completely arbitrary
(neither security nor correctness required), `kem₁.INDCCA2 id`, exact (`δ = 0`) correctness
`kem₁.Correct`, `PseudorandomFunctionOver inLen outLen (kdfLeft kdf)`, and
`CombinerDistinct kem₁ kem₂ ctx` imply `(hybridWordKEM kem₁ kem₂ kdf ctx).INDCCA2 outLen`. -/
theorem hybridWordKEM_indCCA2_of_left
    (hCCA₁ : kem₁.INDCCA2 id)
    (hPRF : PseudorandomFunctionOver inLen outLen (kdfLeft kdf))
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr1 : kem₁.Correct)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hDist : CombinerDistinct kem₁ kem₂ ctx) :
    (hybridWordKEM kem₁ kem₂ kdf ctx).INDCCA2 outLen := by
  have houtLen := hPRF.outLen_polyTime
    (computableInPolyTime_inLen_of_ctxLenSpec hEff1 hEff2 hctx hctxLen)
  intro A hA
  have hB1 := hCCA₁ _ (isPPT_hybridToLeftKEMCCA2 hEff1 hEff2 hkdf hctx houtLen true hA)
  have hB2 := hCCA₁ _ (isPPT_hybridToLeftKEMCCA2 hEff1 hEff2 hkdf hctx houtLen false hA)
  have hD1 := hPRF.secure _ (isOraclePPT_hybridToLeftPRF2 hEff1 hEff2 hkdf hctx houtLen true hA)
  have hD2 := hPRF.secure _ (isOraclePPT_hybridToLeftPRF2 hEff1 hEff2 hkdf hctx houtLen false hA)
  negligible using
    advantage_hybridWordKEM_cca2_le_left hWF1 hWF2 hCorr1 hctxLen hPRF.length_eq hDist A

/-! ### Section 4: Exact Two-Stage Component-Swap Symmetry -/

/-- Exact game-level swap symmetry between `hybridWordKEM` and its component-swapped twin in
both real and ideal full pre+post-challenge CCA2 experiments. -/
theorem eval_kemCCA2Game_swapHybridCCA2Adversary
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed)
    (hctxLen : CtxLenSpec kem₁ kem₂ ctx inLen)
    (hkdfLen : ∀ k q, q.length = inLen k.length →
      (kdfRight kdf k q).length = outLen k.length)
    (isReal : Bool) (A : KEMCCA2Adversary) (n : ℕ) :
    let H := hybridWordKEM kem₁ kem₂ kdf ctx
    let H' := hybridWordKEM kem₂ kem₁ (kdf ∘ swapKDFInput) (ctx ∘ swapContextInput)
    ProbComp.eval (if isReal then kemCCA2RealGame H A n else kemCCA2IdealGame H outLen A n) =
      ProbComp.eval (if isReal then kemCCA2RealGame H' (swapHybridCCA2Adversary outLen A) n
        else kemCCA2IdealGame H' outLen (swapHybridCCA2Adversary outLen A) n) := by
  dsimp only
  rw [eval_hybridWordKEM_cca2Game_eq_run, eval_hybridWordKEM_cca2Game_eq_run]
  simp only [eval_hybridLocalPhase1_eq_run, swapHybridCCA2Adversary, swapHybridAdversary,
    Decoder.decode_enc, ProbOracleComp.run_simulate, pmf_norm]
  peel_binds k1 k2
  have hP1 : (fun req : Unit × List Bool =>
      (List.take (outLen n + 1) <$>
        (ProbOracleComp.query ((), swapHybridCTWord req.2) :
          FunctionOracleComp Unit (List Bool))).run
        fun q => pure (encSilentOption encBits
          (if (hybridWordKEM kem₂ kem₁ (fun x => kdf (swapKDFInput x))
                (fun x => ctx (swapContextInput x))).ctSpace n q.2
           then (hybridWordKEM kem₂ kem₁ (fun x => kdf (swapKDFInput x))
                (fun x => ctx (swapContextInput x))).decaps n
             (encHybridSecretKey ⟨k2.2, k1.2, k2.1, k1.1⟩) q.2 else none))) =
      fun req => pure (encSilentOption encBits
        (if (hybridWordKEM kem₁ kem₂ kdf ctx).ctSpace n req.2 then
          (hybridWordKEM kem₁ kem₂ kdf ctx).decaps n
            (encHybridSecretKey ⟨k1.2, k2.2, k1.1, k2.1⟩) req.2 else none)) := by
    funext req
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
    exact congrArg pure (swap_hybrid_decaps_reply hWF1 hWF2 hctxLen hkdfLen k1_mem k2_mem req.2)
  rw [hP1]
  peel_binds stA e1 e2
  rw [show swapKDFInput ⟨e2.1, e1.1, ctx (swapContextInput ⟨n, e2.2, e1.2, k2.1, k1.1⟩)⟩ =
      ⟨e1.1, e2.1, ctx ⟨n, e1.2, e2.2, k1.1, k2.1⟩⟩ from rfl]
  peel_binds kStar
  congr 2
  funext req
  simp only [ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
  exact congrArg pure (swap_hybrid_phase2_reply (kdf := kdf) hWF1 hWF2 hctxLen hkdfLen
    k1_mem k2_mem e1.2 e2.2 req.2).symm

/-- **Asymptotic full pre+post-challenge IND-CCA2 security (right/classical-secure leg)** under
`CombinerDistinct` and exact (`δ = 0`) correctness `kem₂.Correct`, derived by component-swap
symmetry from `hybridWordKEM_indCCA2_of_left`. -/
theorem hybridWordKEM_indCCA2_of_right
    (hCCA₂ : kem₂.INDCCA2 id)
    (hPRFRight : PseudorandomFunctionOver inLen outLen (kdfRight kdf))
    (hEff1 : kem₁.Efficient) (hEff2 : kem₂.Efficient)
    (hWF1 : kem₁.WellFormed) (hWF2 : kem₂.WellFormed) (hCorr2 : kem₂.Correct)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (hctxLen : ∀ c : ContextInput, c.ct₁.length = kem₁.ctLen c.secParam →
      c.ct₂.length = kem₂.ctLen c.secParam → c.pk₁.length = kem₁.pkLen c.secParam →
      c.pk₂.length = kem₂.pkLen c.secParam → (ctx c).length + c.secParam = inLen c.secParam)
    (hDistRight : CombinerDistinct kem₂ kem₁ (ctx ∘ swapContextInput)) :
    (hybridWordKEM kem₁ kem₂ kdf ctx).INDCCA2 outLen := by
  have houtLen := hPRFRight.outLen_polyTime
    (computableInPolyTime_inLen_of_ctxLenSpec hEff1 hEff2 hctx hctxLen)
  have hSwapSec := hybridWordKEM_indCCA2_of_left (kem₁ := kem₂) (kem₂ := kem₁)
    (kdf := kdf ∘ swapKDFInput) (ctx := ctx ∘ swapContextInput)
    hCCA₂ hPRFRight hEff2 hEff1 hWF2 hWF1 hCorr2
    (hkdf.comp (by realize_ppt [swapKDFInput]))
    (hctx.comp (by realize_ppt [swapContextInput]))
    (fun c hc2 hc1 hp2 hp1 => hctxLen (swapContextInput c) hc1 hc2 hp1 hp2) hDistRight
  intro A hA
  refine (hSwapSec _ (isPPT_swapHybridCCA2Adversary houtLen hA)).congr fun n => ?_
  have hT := eval_kemCCA2Game_swapHybridCCA2Adversary (kdf := kdf) hWF1 hWF2 hctxLen
    hPRFRight.length_eq true A n
  have hF := eval_kemCCA2Game_swapHybridCCA2Adversary (kdf := kdf) hWF1 hWF2 hctxLen
    hPRFRight.length_eq false A n
  simp only [↓reduceIte, Bool.false_eq_true] at hT hF
  exact congrArg₂ Game.advantage hT.symm hF.symm

end TwoStageHelpers

/-! ### Section 5: Universal Combiner Headline & Checked Negative Witness -/

/-- **Best-of-Both-Worlds Full Pre+Post-Challenge IND-CCA2 Security for Universal Combiners
(`qsfWordKEM` / UK)** ([ConnollyBarnesGrubbs2026], Sections 5.4, 6.2.1, and PR `#130`
Section 6.4.1): `qsfWordKEM kemPQ kemTrad kdf label` achieves `WordKEM.INDCCA2 outLen` whenever
**either** `kemPQ` is `WordKEM.INDCCA2`-secure with exact (`δ = 0`) correctness (`kemPQ.Correct`)
and `kdfLeft kdf` is a PRF (even if `kemTrad` is broken), **or** `kemTrad` is
`WordKEM.INDCCA2`-secure with exact (`δ = 0`) correctness (`kemTrad.Correct`) and `kdfRight kdf`
is a PRF (even if `kemPQ` is broken). No `C2PRI` or binding assumption on either component KEM is
required; nonzero decryption-failure `δ`-correctness is outside this module (`#20918`). -/
theorem qsfWordKEM_bestOfBothWorlds_indCCA2
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool} {label : ℕ → List Bool}
    {outLen : ℕ → ℕ}
    (hEff1 : kemPQ.Efficient) (hEff2 : kemTrad.Efficient)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdf : ComputableInPolyTime kdf encKDFInput encBits)
    (hlabel : ComputableInPolyTime label encUnary encBits)
    (hBest :
      (kemPQ.INDCCA2 id ∧ kemPQ.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemPQ.ctLen n + kemTrad.ctLen n + kemPQ.pkLen n + kemTrad.pkLen n +
            (label n).length + n) outLen (kdfLeft kdf)) ∨
      (kemTrad.INDCCA2 id ∧ kemTrad.Correct ∧
        PseudorandomFunctionOver
          (fun n => kemPQ.ctLen n + kemTrad.ctLen n + kemPQ.pkLen n + kemTrad.pkLen n +
            (label n).length + n) outLen (kdfRight kdf))) :
    (qsfWordKEM kemPQ kemTrad kdf label).INDCCA2 outLen := by
  have hctx : ComputableInPolyTime (qsfWordContext label) encContextInput encBits := by
    realize_ppt [qsfWordContext]
  have hctxLen : ∀ c : ContextInput, c.ct₁.length = kemPQ.ctLen c.secParam →
      c.ct₂.length = kemTrad.ctLen c.secParam → c.pk₁.length = kemPQ.pkLen c.secParam →
      c.pk₂.length = kemTrad.pkLen c.secParam →
      (qsfWordContext label c).length + c.secParam =
        kemPQ.ctLen c.secParam + kemTrad.ctLen c.secParam + kemPQ.pkLen c.secParam +
          kemTrad.pkLen c.secParam + (label c.secParam).length + c.secParam :=
    fun c h1 h2 h3 h4 => by simp only [qsfWordContext, List.length_append, h1, h2, h3, h4]
  rcases hBest with ⟨hCCA, hCorr, hPRF⟩ | ⟨hCCA, hCorr, hPRF⟩
  · exact hybridWordKEM_indCCA2_of_left hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_qsf_pq label hWF2)
  · exact hybridWordKEM_indCCA2_of_right hCCA hPRF hEff1 hEff2 hWF1 hWF2 hCorr hkdf hctx
      hctxLen (combinerDistinct_qsf_trad label hWF1)

/-- **Checked negative witness**: dropping ciphertexts (`ctx := fun _ => []`) against a malleable
traditional component breaks full pre+post-challenge `WordKEM.INDCCA2` via
`brokenCombinerWordAttack` lifted with zero Phase-1 queries. -/
theorem not_wordINDCCA2_naiveCombiner
    {kemPQ kemTrad : WordKEM} {kdf : KDFInput → List Bool}
    (hCorr1 : kemPQ.Correct) (hCorr2 : kemTrad.Correct)
    (hWF1 : kemPQ.WellFormed) (hWF2 : kemTrad.WellFormed)
    (hkdfLen : ∀ s1 s2, s1.length = s2.length → (kdf ⟨s1, s2, []⟩).length = s1.length) :
    ¬ (hybridWordKEM kemPQ (addMalleableTagWord kemTrad) kdf (fun _ => [])).INDCCA2 id :=
  fun hCCA2 => not_wordINDCCA_naiveCombiner hCorr1 hCorr2 hWF1 hWF2 hkdfLen
    hCCA2.postChallengeINDCCA

end Cslib.Crypto.Protocols.KEM.HybridCombiner
