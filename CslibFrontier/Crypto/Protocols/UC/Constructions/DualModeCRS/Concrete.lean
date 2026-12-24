/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Call-Budget, Asymptotic DDH Transfer, and Dummy-Adversary `RuntimeBudget` Separation

This module gives concrete call-budget bounds, exact-uniform closeness, a pointwise DDH advantage
reduction, asymptotic `Computational.EmulatesOn` recovery (from both `F.DDH` and
`PrimeOrderGroupFamily.WithinDDHControl`), a non-explicit post-adversary polynomial-profile bridge
step, and separation/sharpness witnesses in a standalone leaf module for the dual-mode DDH CRS
samplers over `CRSTriple`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/DualModeCRS.lean`, via `fcrs` in
`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`). Its `dualModeDDHSample` and
`dualModeMessySample` samplers match the `PrimeOrderGroupFamily.smul_encode` image of downstream
samplers such as `CRSCommitment.Core.crsSample` and `UCObliviousTransfer.DualMode.pvwCRS`.

## Scope and model boundary

* **Single-session local `fcrs` model**: static corruption `C : Finset (Fin n)`, eager single-shot
  CRS sampling in `init`, pullable party and backdoor ports, and approximate exponent sampling via
  `PrimeOrderGroupFamily.sampleExp` (`1 / 2 ^ κ` statistical error per draw).
* **Asymptotic DDH transfer with no constructed-reduction premises**:
  `dualModeCRS_emulatesOn_of_ddh` takes standard `F.DDH` security directly, and
  `dualModeCRS_emulatesOn_of_ddhControlWithin` (with its symmetric sibling) recovers full asymptotic
  `Computational.EmulatesOn` from finite-control `PrimeOrderGroupFamily.WithinDDHControl` bounds
  whose error is negligible on polynomial profiles.
* **No pre-adversary concrete finite-control budget map**:
  `exists_polyControlProfile_dualModeCRS_advantage_of_isPPT` takes only asymptotic strict-PPT
  certificates (`hA`, `hZ`, `hdraw`) rather than concrete `RuntimeBudget` or `ControlProfile`
  bounds, and quantifies a non-explicit post-adversary `(A, C, Z, draw)`-dependent polynomial
  `ControlProfile` `B` witnessing `WithinDDHControl` for `dualModeCRSDistinguisher`. Because `B` is
  chosen existentially after `(A, C, Z, draw)` with no explicit relation to a caller-supplied
  budget, it gives no finite-`κ` concrete bound; pre-adversary `RuntimeBudget`-to-`ControlProfile`
  lifting for interactive oracle-PTM UC environments remains open.
* **Dummy-adversary `RuntimeBudget` source profile**: `dualModeCRSDummyRuntimeSource` restricts
  both `adversary` and `tester` to `dummyAdversary` on `dualModeCRSRoutedNetPort n`, where
  `dualModeCRSReplyCap F (d κ) = 5 * F.elemLenBound (d κ) + 4` bounds every reachable encoded
  `fcrs` reply; non-dummy adversaries on arbitrary control ports can emit longer replies and are
  excluded from this `RuntimeBudget` source profile.
* **Sharpness and non-vacuity**:
  * `dualModeCRSSepEnv` is a `1`-call (`ucWithinCalls ... 1`) honest-party environment separating
    DDH and messy modes by `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)` against every unbounded simulator
    `S`, showing that mode-switching cannot hold statistically under `ucWithinCalls` for any
    `n ≥ 1` (`[NeZero n]`).
  * `dualModeZeroEnv` is a uniform strict-PPT environment witnessing `RuntimeBudget` separation on
    any constant prime-order group schedule `fun _ => desc` whenever an honest party `i ∉ C`
    exists, achieving advantage at least `((q - 1) : ℝ≥0) / q ^ 2 - 3 / 2 ^ κ` against every
    simulator `S` and refuting `ConcreteWitness` and `ConcreteEmulates` on
    `dualModeCRSDummyRuntimeSource`, as well as `Witness`, `EmulatesOn`, and `F.DDH` on
    `fun _ => PMF.pure desc`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dualModeDDHSample`, `Cslib.Crypto.Protocols.UC.dualModeMessySample`:
  approximate exponent-sampled DDH (`(x • g, s • g, (x * s) • g)`) and messy
  (`(x • g, s • g, t • g)`) CRS samplers over `CRSTriple`.
* `Cslib.Crypto.Protocols.UC.dualModeDDHUniform`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyUniform`: exact-uniform DDH and messy distributions over
  `CRSTriple`.
* `Cslib.Crypto.Protocols.UC.dualModeDDHCRSProtocol`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyCRSProtocol`: `fcrs` protocols in DDH and messy modes.
* `Cslib.Crypto.Protocols.UC.dualModeCRSRoutedNetPort`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSReplyCap`: routed network word port and reachable reply
  cap `5 * F.elemLenBound desc + 4`.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSource`, `Cslib.Crypto.Protocols.UC.dualModeCRSTarget`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSDummyProfile`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSDummyRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSRuntimeTarget`: asymptotic UC profiles and
  dummy-adversary-restricted `RuntimeBudget`-indexed source/target profiles for dual-mode `fcrs`.
* `Cslib.Crypto.Protocols.UC.fixedFcrsMachine`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSDistinguisher`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSConcreteBound`: explicit fixed-CRS execution machine,
  DDH distinguisher (over `DualModeCRS.ddhCRS`), and additive DDH-plus-`sampleExp` error expression
  `εDDH κ B + 5 / 2 ^ κ` evaluated at a `ControlProfile` `B`.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSepEnv`, `Cslib.Crypto.Protocols.UC.dualModeZeroEnv`:
  `1`-call statistical and uniform strict-PPT `RuntimeBudget` separation environments.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_dualModeDDHSample`,
  `Cslib.Crypto.Protocols.UC.closeTo_dualModeMessySample`: statistical closeness (`2 / 2 ^ κ` and
  `3 / 2 ^ κ`) to exact uniform distributions.
* `Cslib.Crypto.Protocols.UC.dualModeDDHCRSProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyCRSProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.dualModeDDHFcrs_isPPT`,
  `Cslib.Crypto.Protocols.UC.dualModeMessyFcrs_isPPT`: concrete coin-query budgets and uniform
  strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.dualModeCRSDummyRuntimeSource_adversary_iff`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSDummyRuntimeSource_tester_iff`: characterization of
  dummy-adversary admission and reply-cap enforcement on `dualModeCRSDummyRuntimeSource`.
* `Cslib.Crypto.Protocols.UC.advantage_dualModeCRS_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_dualModeCRS_le`,
  `Cslib.Crypto.Protocols.UC.isPPT_dualModeCRSDistinguisher`: pointwise DDH advantage reduction
  (`+ 5 / 2 ^ κ`) and uniform strict-PPT certificate for `dualModeCRSDistinguisher`.
* `Cslib.Crypto.Protocols.UC.exists_polyControlProfile_dualModeCRS_advantage_of_isPPT`:
  intermediate post-adversary `(A, C, Z, draw)`-dependent polynomial-profile step (falling short of
  a pre-adversary concrete finite-`κ` budget map).
* `Cslib.Crypto.Protocols.UC.dualModeCRS_emulatesOn_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_emulatesOn_dualModeDDH_of_ddh`,
  `Cslib.Crypto.Protocols.UC.dualModeCRS_emulatesOn_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.UC.dualModeMessy_emulatesOn_dualModeDDH_of_ddhControlWithin`:
  bidirectional asymptotic `Computational.EmulatesOn` recovery from `F.DDH` and `WithinDDHControl`.
* `Cslib.Crypto.Protocols.UC.dualModeCRSSep_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.dualModeCRSSep_not_ucWithinCalls`: `1`-call statistical separation
  under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.isPPT_dualModeZeroEnv`,
  `Cslib.Crypto.Protocols.UC.dualModeZero_advantage_ge`,
  `Cslib.Crypto.Protocols.UC.dualModeZero_runtime_separation`: polynomial-time `RuntimeBudget`
  separation and DDH-failure witness for any fixed prime-order group descriptor `desc : F.Desc`.

## References

* [CanettiFischlin2001] R. Canetti, M. Fischlin, *Universally Composable Commitments*.
* [PeikertVaikuntanathanWaters2008] C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for
  Efficient and Composable Oblivious Transfer*.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Dual-mode CRS samplers, protocols, call budgets, and strict-PPT certificates -/

/-- Decryption (DDH) mode CRS sampler over `CRSTriple`: draws `x, s ← F.sampleExp κ (d κ)` and
returns `(x • g, s • g, (x * s) • g)`. -/
@[expose] noncomputable def dualModeDDHSample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) : ProbComp CRSTriple := do
  let x ← F.sampleExp κ (d κ)
  let s ← F.sampleExp κ (d κ)
  return crsOfExponents F (d κ) x s (x * s)

/-- Messy (random) mode CRS sampler over `CRSTriple`: draws independent exponents
`x, s, t ← F.sampleExp κ (d κ)` and returns `(x • g, s • g, t • g)`. -/
@[expose] noncomputable def dualModeMessySample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) : ProbComp CRSTriple := do
  let x ← F.sampleExp κ (d κ)
  let s ← F.sampleExp κ (d κ)
  let t ← F.sampleExp κ (d κ)
  return crsOfExponents F (d κ) x s t

/-- Exact-uniform decryption (DDH) mode CRS distribution over `CRSTriple`. -/
@[expose] noncomputable def dualModeDDHUniform (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    PMF CRSTriple :=
  (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
      PMF.pure (crsOfExponents F desc x s (x * s))

/-- Exact-uniform messy (random) mode CRS distribution over `CRSTriple`. -/
@[expose] noncomputable def dualModeMessyUniform (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    PMF CRSTriple :=
  (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun s =>
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun t =>
        PMF.pure (crsOfExponents F desc x s t)

/-- `fcrs` protocol in DDH mode (`dualModeDDHSample`). -/
noncomputable abbrev dualModeDDHCRSProtocol (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) : Protocol n Unit CRSTriple Unit CRSTriple :=
  (fcrs n (dualModeDDHSample F d)).toProtocol

/-- `fcrs` protocol in messy mode (`dualModeMessySample`). -/
noncomputable abbrev dualModeMessyCRSProtocol (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) : Protocol n Unit CRSTriple Unit CRSTriple :=
  (fcrs n (dualModeMessySample F d)).toProtocol

/-- Standard routed control word port for `fcrs` over `CRSTriple` with `n ≥ 1` parties. -/
abbrev dualModeCRSRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  WordPort.sum (crsPartyPort n crsTripleDecoder) (crsBackPort crsTripleDecoder)

private abbrev CRSEnv (n : ℕ) :=
  Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)

private abbrev CRSAdv (n : ℕ) :=
  ExecAdversary n Unit CRSTriple Unit CRSTriple
    (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)

private abbrev crsDummy (n : ℕ) :=
  dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)

private abbrev dualModeCRSWire (n : ℕ) [NeZero n] :
    WordInterface (execSpec n Unit CRSTriple (RoutedNetQ n Unit Unit)
      (RoutedNetR CRSTriple CRSTriple)) :=
  WordInterface.exec (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)

/-- Reachable reply length cap for `fcrs` over canonical `CRSTriple` values at `desc`. -/
@[expose] noncomputable def dualModeCRSReplyCap (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  5 * F.elemLenBound desc + 4

private theorem length_encCRSTriple_ddhCRS_le (F : PrimeOrderGroupFamily) (x : F.DDHInput) :
    (encCRSTriple (ddhCRS F x)).length ≤ 5 * F.elemLenBound x.groupParameters + 2 := by
  rw [ddhCRS, length_encCRSTriple]
  have h1 := F.length_encode_le_elemLenBound x.groupParameters x.leftPublic
  have h2 := F.length_encode_le_elemLenBound x.groupParameters x.rightPublic
  have h3 := F.length_encode_le_elemLenBound x.groupParameters x.candidateShared
  dsimp only
  omega

/-- When `d` is computable in polynomial time from the unary security parameter,
`fun κ => dualModeCRSReplyCap F (d κ)` is polynomially bounded. -/
theorem polynomiallyBounded_dualModeCRSReplyCap (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    PolynomiallyBounded fun κ => dualModeCRSReplyCap F (d κ) := by
  obtain ⟨c, e, hle⟩ := (F.computableInPolyTime_elemLenBound hd).polyBounded_length.exists_le
  have hel : PolynomiallyBounded fun κ => F.elemLenBound (d κ) :=
    PolynomiallyBounded.of_forall_le c e fun κ => by
      simpa only [encUnary_apply, List.length_replicate] using hle κ
  exact ((PolynomiallyBounded.const 5).mul hel).add (.const 4)

/-- `dualModeDDHSample F d κ` is within statistical distance `2 / 2 ^ κ` of
`dualModeDDHUniform`. -/
theorem closeTo_dualModeDDHSample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    CloseTo (dualModeDDHUniform F (d κ)) (dualModeDDHSample F d κ).eval (2 / 2 ^ κ : ℝ≥0) :=
  (Game.closeTo_iff_forall_advantage_bind_le.2 fun test => by
    simpa only [dualModeDDHSample, dualModeDDHUniform, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_pure, PMF.bind_bind, PMF.pure_bind, Nat.cast_mul] using
      F.advantage_bind_sampleExp_pair_le κ (d κ) fun x s =>
        test (crsOfExponents F (d κ) x s (x * s))).symm

/-- `dualModeMessySample F d κ` is within statistical distance `3 / 2 ^ κ` of
`dualModeMessyUniform`. -/
theorem closeTo_dualModeMessySample (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    CloseTo (dualModeMessyUniform F (d κ)) (dualModeMessySample F d κ).eval (3 / 2 ^ κ : ℝ≥0) :=
  (Game.closeTo_iff_forall_advantage_bind_le.2 fun test => by
    simpa only [dualModeMessySample, dualModeMessyUniform, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_pure, PMF.bind_bind, PMF.pure_bind] using
      F.advantage_bind_sampleExp_triple_le κ (d κ) fun x s t =>
        test (crsOfExponents F (d κ) x s t)).symm

/-- `dualModeDDHSample F d κ` uses at most `2 * (κ + |encNat (F.order (d κ))|)` coin queries. -/
theorem dualModeDDHSample_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (dualModeDDHSample F d κ).IsQueryBounded (2 * (κ + (encNat (F.order (d κ))).length)) :=
  have h1 := F.sampleExp_isQueryBounded κ (d κ)
  (h1.bind fun _ => h1.bind fun _ => .pure _ 0).mono (by omega)

/-- `dualModeMessySample F d κ` uses at most `3 * (κ + |encNat (F.order (d κ))|)` coin
queries. -/
theorem dualModeMessySample_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (dualModeMessySample F d κ).IsQueryBounded (3 * (κ + (encNat (F.order (d κ))).length)) :=
  have h1 := F.sampleExp_isQueryBounded κ (d κ)
  (h1.bind fun _ => h1.bind fun _ => h1.bind fun _ => .pure _ 0).mono (by omega)

/-- `dualModeDDHCRSProtocol F d n` is `IsBounded` at `κ` with call budget
`2 * (κ + |encNat (F.order (d κ))|)`. -/
theorem dualModeDDHCRSProtocol_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n κ : ℕ) (C : Finset (Fin n)) :
    (dualModeDDHCRSProtocol F d n κ C).IsBounded
      (2 * (κ + (encNat (F.order (d κ))).length)) :=
  fcrs_isBounded (dualModeDDHSample_isQueryBounded F d κ) C

/-- `dualModeMessyCRSProtocol F d n` is `IsBounded` at `κ` with call budget
`3 * (κ + |encNat (F.order (d κ))|)`. -/
theorem dualModeMessyCRSProtocol_isBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n κ : ℕ) (C : Finset (Fin n)) :
    (dualModeMessyCRSProtocol F d n κ C).IsBounded
      (3 * (κ + (encNat (F.order (d κ))).length)) :=
  fcrs_isBounded (dualModeMessySample_isQueryBounded F d κ) C

private theorem computableInPolyTime_crsOfExponents_nat (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {x s t : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat)
    (hs : ComputableInPolyTime s enc encNat)
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => crsOfExponents F (d a) (x a) (s a) (t a)) enc
      encCRSTriple := by
  have hgen := F.computableInPolyTime_encode_generator hd
  have h1 := F.computableInPolyTime_encode_natCast_smul hd hx hgen
  have h2 := F.computableInPolyTime_encode_natCast_smul hd hs hgen
  have h3 := F.computableInPolyTime_encode_natCast_smul hd ht hgen
  exact (encCRSTriple_mk_polyTime h1 h2 h3).of_enc_eq fun a => by
    simp only [crsOfExponents]

/-- `dualModeDDHSample F d` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_dualModeDDHSample (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary encCRSTriple (dualModeDDHSample F d) := by
  have hs : IsPPTOn encUnary encNat (fun κ => F.sampleExp κ (d κ)) :=
    F.isPPTOn_sampleExp .id' hd
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => crsOfExponents F (d p.1.1) p.1.2 p.2 (p.1.2 * p.2))
      (encProd (encProd encUnary encNat) encNat) encCRSTriple := by
    have hmul : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 * p.2)
        (encProd (encProd encUnary encNat) encNat) encNat :=
      (by fun_prop : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) _ encNat).binary_mul'
        (by fun_prop)
    exact (computableInPolyTime_crsOfExponents_nat F (d := fun p : (ℕ × ℕ) × ℕ => d p.1.1)
      (x := fun p => p.1.2) (s := fun p => p.2) (t := fun p => p.1.2 * p.2)
      (by fun_prop) (by fun_prop) (by fun_prop) hmul).of_enc_eq fun p => by
        simp only [Nat.cast_mul]
  unfold dualModeDDHSample
  realize_ppt

/-- `dualModeMessySample F d` is uniform strict PPT whenever `d` is computable in polynomial
time. -/
theorem isPPTOn_dualModeMessySample (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary encCRSTriple (dualModeMessySample F d) := by
  have hs : IsPPTOn encUnary encNat (fun κ => F.sampleExp κ (d κ)) :=
    F.isPPTOn_sampleExp .id' hd
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => crsOfExponents F (d p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encNat) encNat) encNat) encCRSTriple :=
    computableInPolyTime_crsOfExponents_nat F (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  unfold dualModeMessySample
  realize_ppt

/-- DDH-mode `fcrs` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem dualModeDDHFcrs_isPPT (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n] {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (fcrs n (dualModeDDHSample F d)).IsPPT (crsPartyPort n crsTripleDecoder)
      (crsBackPort crsTripleDecoder) :=
  fcrs_isPPT crsTripleDecoder (isPPTOn_dualModeDDHSample F hd)

/-- Messy-mode `fcrs` is uniform strict PPT whenever `d` is computable in polynomial time. -/
theorem dualModeMessyFcrs_isPPT (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n] {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (fcrs n (dualModeMessySample F d)).IsPPT (crsPartyPort n crsTripleDecoder)
      (crsBackPort crsTripleDecoder) :=
  fcrs_isPPT crsTripleDecoder (isPPTOn_dualModeMessySample F hd)

/-! ### 2. Computational UC profiles and exact-uniform transfer -/

/-- Source computational UC profile for dual-mode `fcrs` over `CRSTriple` with control port
`control`. -/
@[expose] def dualModeCRSSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR :=
  (Computational.Profile.all (dualModeCRSRoutedNetPort n)).withAdversaryCap
    (crsPartyPort n crsTripleDecoder) control

/-- Target computational UC profile for `fcrs` over arbitrary control port types. -/
@[expose] def dualModeCRSTarget (n : ℕ) [NeZero n] (AdvQ AdvR : Type) :
    Computational.Profile n Unit CRSTriple Unit CRSTriple AdvQ AdvR :=
  Computational.Profile.all (dualModeCRSRoutedNetPort n)

/-- Dummy-adversary computational UC profile for dual-mode `fcrs` over
`dualModeCRSRoutedNetPort n`: admits only `dummyAdversary` in both `adversary` and `tester`, where
`dualModeCRSReplyCap F (d κ)` upper-bounds every reachable encoded `fcrs` reply. -/
@[expose] def dualModeCRSDummyProfile (n : ℕ) [NeZero n] :
    Computational.Profile n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) where
  network := dualModeCRSRoutedNetPort n
  adversary A := A = dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)
  tester A _ _ := A = dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)

/-- Concrete `RuntimeBudget`-indexed dummy-adversary source profile for dual-mode `fcrs` over
`dualModeCRSRoutedNetPort n` with minimum reply-cap schedule
`fun κ => dualModeCRSReplyCap F (d κ)`.

Because `ConcreteProfile.ofRuntime` bounds only `(Z, draw)` (not `A`) and enforces only the
`dummyAdversary` reply-cap floor `dualModeCRSReplyCap F (d κ)`, both `adversary` and `tester` are
restricted to `dummyAdversary` on `dualModeCRSRoutedNetPort n`, where every reachable `fcrs` reply
fits within `5 * F.elemLenBound (d κ) + 4` bits. Non-dummy adversaries over arbitrary control ports
can emit longer replies and are excluded. -/
@[expose] noncomputable def dualModeCRSDummyRuntimeSource (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (n : ℕ) [NeZero n] :
    Computational.ConcreteProfile n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (crsPartyPort n crsTripleDecoder)
    (dualModeCRSRoutedNetPort n) (dualModeCRSDummyProfile n)
    (fun κ => dualModeCRSReplyCap F (d κ))

/-- Adversary admission under `dualModeCRSDummyRuntimeSource` holds iff `A` is `dummyAdversary`. -/
theorem dualModeCRSDummyRuntimeSource_adversary_iff (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) [NeZero n]
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) :
    (dualModeCRSDummyRuntimeSource F d n).adversary A ↔
      A = dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  ⟨fun h => h.2, fun h => h ▸ ⟨Adversary.isPPT_dummyAdversary n _, rfl⟩⟩

/-- Test admission under `dualModeCRSDummyRuntimeSource` holds iff `A` is `dummyAdversary`,
`b.replyCap` covers `dualModeCRSReplyCap F (d κ)`, and `(Z, draw)` satisfies `WithinRuntime`. -/
theorem dualModeCRSDummyRuntimeSource_tester_iff (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) [NeZero n] (κ : ℕ) (b : Computational.RuntimeBudget)
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : Computational.Sampler) :
    (dualModeCRSDummyRuntimeSource F d n).tester κ b A C Z draw ↔
      A = dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) ∧
        dualModeCRSReplyCap F (d κ) ≤ b.replyCap ∧
        Computational.WithinRuntime (crsPartyPort n crsTripleDecoder)
          (dualModeCRSRoutedNetPort n) κ b Z draw :=
  Iff.rfl

/-- Concrete `RuntimeBudget`-indexed target profile for `fcrs` over `control`. -/
@[expose] noncomputable def dualModeCRSRuntimeTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n Unit CRSTriple Unit CRSTriple AdvQ AdvR
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (crsPartyPort n crsTripleDecoder) control
    (dualModeCRSTarget n AdvQ AdvR) (fun _ => 0)

/-- The dummy adversary is unconditionally eligible under `dualModeCRSSource`. -/
theorem dualModeCRSSource_eligible_dummy (n : ℕ) [NeZero n] :
    (dualModeCRSSource n (dualModeCRSRoutedNetPort n)).Eligible (dualModeCRSRoutedNetPort n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) :=
  ⟨Adversary.isPPT_dummyAdversary n (dualModeCRSRoutedNetPort n), trivial⟩

private theorem dualModeCRSSource_adversaryCap_dummy (n : ℕ) [NeZero n] (C : Finset (Fin n))
    (Z : CRSEnv n) :
    Computational.AdversaryCap (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
      (dualModeCRSRoutedNetPort n) (crsDummy n) C Z :=
  Computational.ReplyCap.of_global Z C <| by
    simpa only [crsDummy, dummyAdversary, liftAdversary, Machine.liftRight_id] using
      Machine.isReplyBounded_id (n := n) (dualModeCRSWire n)

/-- Every strict-PPT environment is admitted by `dualModeCRSSource` against `dummyAdversary`. -/
theorem dualModeCRSSource_tests_dummy (n : ℕ) [NeZero n] (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)}
    (hZ : Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)) :
    (dualModeCRSSource n (dualModeCRSRoutedNetPort n)).Tests (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n)
      (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) C Z :=
  ⟨hZ, trivial, dualModeCRSSource_adversaryCap_dummy n C Z⟩

/-- Closed pure `fcrs` execution machine for a fixed `CRSTriple`. -/
@[expose] def fixedFcrsMachine (n : ℕ) (crs : CRSTriple) (C : Finset (Fin n)) :
    Machine OracleSpec.empty
      (execSpec n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) where
  State := Unit
  init := pure ()
  handle q _ :=
    match q with
    | .inl (i, ()) => pure (if i ∈ C then none else some crs, ())
    | .inr (.inl (i, ())) => pure (.inl (if i ∈ C then some crs else none), ())
    | .inr (.inr ()) => pure (.inr crs, ())

private theorem closeEval_fcrs_handle {n : ℕ} {CRS : Type} (sample : ℕ → ProbComp CRS)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit) (crs : CRS) :
    Machine.closeEval
        (((corruptRouter C ((fcrs n sample).toProtocol κ C)).handle q).run crs) =
      PMF.pure (match q with
        | .inl (i, ()) => (if i ∈ C then none else some crs, crs)
        | .inr (.inl (i, ())) => (.inl (if i ∈ C then some crs else none), crs)
        | .inr (.inr ()) => (.inr crs, crs)) := by
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inl_of_mem _ _ hi, hi, ↓reduceIte]
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
      uc_norm [IdealFunctionality.toProtocol, fcrs, StateT.run, hi, ↓reduceIte]
  · by_cases hi : i ∈ C
    · refine (closeEval_corruptRouter_inr_inl_mem C
        ((fcrs n sample).toProtocol κ C) hi () crs).trans ?_
      uc_norm [IdealFunctionality.toProtocol, fcrs, StateT.run, hi, ↓reduceIte]
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem _ _ hi, hi, ↓reduceIte]
  · refine (closeEval_corruptRouter_inr_inr C ((fcrs n sample).toProtocol κ C) () crs).trans ?_
    uc_norm [IdealFunctionality.toProtocol, fcrs, StateT.run]

private theorem eval_exec_fcrs_dummy {n : ℕ} (sample : ℕ → ProbComp CRSTriple)
    (C : Finset (Fin n)) (Z : CRSEnv n) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol (crsDummy n) C Z κ z).eval =
      (sample κ).eval.bind fun crs => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change (sample κ).eval.bind _ = _
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  rw [SSP.eval_run_eq_runWith_of_pure_init (fixedFcrsMachine n crs C) () (ProbComp.eval_pure _)]
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ (fun _ => ()) (· = crs)
    (fun q c hc _ _ ha => ?_) (fun q c hc => ?_) (Z κ z) crs rfl
  · subst hc
    rw [closeEval_fcrs_handle sample κ C q c, PMF.mem_support_pure_iff] at ha
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;> exact (Prod.mk.inj ha).2
  · subst hc
    refine (congrArg (PMF.map _) (closeEval_fcrs_handle sample κ C q c)).trans ?_
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;> uc_norm [fixedFcrsMachine, StateT.run]

/-! ### 3. Pointwise DDH reduction, post-adversary profile step, and asymptotic transfer -/

/-- Explicit DDH distinguisher running `Z` against `fixedFcrsMachine` with `ddhCRS` and
auxiliary-input sampler `draw`. -/
@[expose] noncomputable def dualModeCRSDistinguisher (F : PrimeOrderGroupFamily) {n : ℕ}
    (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : ℕ → ProbComp (List Bool)) : F.DDHDistinguisher :=
  fun κ desc h u v => do
    let z ← draw κ
    (fixedFcrsMachine n (ddhCRS F ⟨⟨κ, desc, h, u⟩, v⟩) C).run (Z κ z)

private theorem ddhCRS_exponents (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (a b c : ZMod (F.order desc)) :
    ddhCRS F ⟨⟨κ, desc, a • F.generator desc, b • F.generator desc⟩, c • F.generator desc⟩ =
      crsOfExponents F desc a b c :=
  rfl

private theorem eval_dualModeCRSDistinguisher_ddhReal (F : PrimeOrderGroupFamily) {n : ℕ}
    (d : ℕ → F.Desc) (C : Finset (Fin n)) (Z : CRSEnv n)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    F.ddhRealGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ =
      (dualModeDDHUniform F (d κ)).bind fun crs =>
        (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  simp only [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup_pure, eval_ddhRealExperiment,
    dualModeCRSDistinguisher, ProbComp.eval_bind, dualModeDDHUniform, PMF.bind_bind,
    PMF.pure_bind, ddhCRS_exponents]

private theorem eval_dualModeCRSDistinguisher_ddhRandom (F : PrimeOrderGroupFamily) {n : ℕ}
    (d : ℕ → F.Desc) (C : Finset (Fin n)) (Z : CRSEnv n)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    F.ddhRandomGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ =
      (dualModeMessyUniform F (d κ)).bind fun crs =>
        (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup_pure, eval_ddhRandomExperiment,
    dualModeCRSDistinguisher, ProbComp.eval_bind, dualModeMessyUniform, PMF.bind_bind,
    PMF.pure_bind, ddhCRS_exponents]

private theorem eval_sampled_fcrs_dummy (sample : ℕ → ProbComp CRSTriple)
    {n : ℕ} (C : Finset (Fin n)) (Z : CRSEnv n) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    ((draw κ).eval.bind fun z =>
      (exec (fcrs n sample).toProtocol (crsDummy n) C Z κ z).eval) =
      (sample κ).eval.bind fun crs =>
        (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval := by
  simp only [eval_exec_fcrs_dummy]
  rw [PMF.bind_comm ((draw κ).eval)]

/-- **Concrete DDH advantage reduction (dummy adversary, arbitrary environment)**: bounds the mode
switching advantage between `dualModeDDHCRSProtocol` and `dualModeMessyCRSProtocol` by the DDH
advantage of `dualModeCRSDistinguisher` plus `5 / 2 ^ κ`. -/
theorem advantage_dualModeCRS_dummy_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} (C : Finset (Fin n))
    (Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (exec (dualModeDDHCRSProtocol F d n)
            (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
            C Z κ z).eval)
        ((draw κ).eval.bind fun z =>
          (exec (dualModeMessyCRSProtocol F d n)
            (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
            C Z κ z).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ)
        (F.ddhRandomGame (fun k => PMF.pure (d k)) (dualModeCRSDistinguisher F C Z draw) κ) +
      5 / (2 : ℝ≥0) ^ κ := by
  let test : CRSTriple → Game := fun crs =>
    (draw κ).eval.bind fun z => ((fixedFcrsMachine n crs C).run (Z κ z)).eval
  rw [eval_sampled_fcrs_dummy (dualModeDDHSample F d),
    eval_sampled_fcrs_dummy (dualModeMessySample F d),
    eval_dualModeCRSDistinguisher_ddhReal, eval_dualModeCRSDistinguisher_ddhRandom]
  have h1 : Game.advantage ((dualModeDDHSample F d κ).eval.bind test)
      ((dualModeDDHUniform F (d κ)).bind test) ≤ 2 / (2 : ℝ≥0) ^ κ :=
    ENNReal.coe_le_coe.mp
      (Game.coe_advantage_bind_le_of_closeTo (closeTo_dualModeDDHSample F d κ).symm test)
  have h2 : Game.advantage ((dualModeMessyUniform F (d κ)).bind test)
      ((dualModeMessySample F d κ).eval.bind test) ≤ 3 / (2 : ℝ≥0) ^ κ :=
    ENNReal.coe_le_coe.mp
      (Game.coe_advantage_bind_le_of_closeTo (closeTo_dualModeMessySample F d κ) test)
  game_trans [(dualModeDDHUniform F (d κ)).bind test, (dualModeMessyUniform F (d κ)).bind test]
    using [h1, le_rfl, h2]

/-- **Concrete DDH advantage reduction (arbitrary adversary `A`)**: absorbs `A` into `Z` via
`absorbAdversary C A Z` and transfers the mode-switch advantage directly with `S = A`. -/
theorem advantage_dualModeCRS_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {AdvQ AdvR : Type}
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
        ((draw κ).eval.bind fun z => (exec (dualModeDDHCRSProtocol F d n) A C Z κ z).eval)
        ((draw κ).eval.bind fun z => (exec (dualModeMessyCRSProtocol F d n) A C Z κ z).eval) ≤
      Game.advantage
        (F.ddhRealGame (fun k => PMF.pure (d k))
          (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw) κ)
        (F.ddhRandomGame (fun k => PMF.pure (d k))
          (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw) κ) +
      5 / (2 : ℝ≥0) ^ κ := by
  simpa only [exec_eq_exec_dummy _ A C Z] using
    advantage_dualModeCRS_dummy_le F d C (absorbAdversary C A Z) draw κ

private noncomputable def dualModeCRSOracleReply (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (x : F.DDHInput)
    (req : (dualModeCRSWire n).Channel × List Bool) : List Bool :=
  let crs := ddhCRS F x
  match req.1 with
  | .inl () =>
      let q := (crsPartyPort n crsTripleDecoder).queryDecoder.decode req.2
      (crsPartyPort n crsTripleDecoder).reply (if q.1 ∈ C then none else some crs)
  | .inr () =>
      match (dualModeCRSRoutedNetPort n).queryDecoder.decode req.2 with
      | .inl q => (dualModeCRSRoutedNetPort n).reply (.inl (if q.1 ∈ C then some crs else none))
      | .inr () => (dualModeCRSRoutedNetPort n).reply (.inr crs)

private noncomputable def dualModeCRSOracle (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (a : F.DDHInput × List Bool)
    (req : (dualModeCRSWire n).Channel × List Bool) (_ : Unit) :
    ProbComp (List Bool × Unit) :=
  pure (dualModeCRSOracleReply F C a.1 req, ())

private theorem length_dualModeCRSOracle_le (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (x : F.DDHInput) (req : (dualModeCRSWire n).Channel × List Bool) :
    (dualModeCRSOracleReply F C x req).length ≤ dualModeCRSReplyCap F x.groupParameters := by
  have hcrs := length_encCRSTriple_ddhCRS_le F x
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
  · dsimp only [dualModeCRSOracleReply, dualModeCRSReplyCap]
    split_ifs
    · change (encSilentOption encCRSTriple none).length ≤ _
      enc_len
    · change (encSilentOption encCRSTriple (some (ddhCRS F x))).length ≤ _
      enc_len
  · dsimp only [dualModeCRSOracleReply, dualModeCRSReplyCap]
    rcases (dualModeCRSRoutedNetPort n).queryDecoder.decode w with ⟨i, ⟨⟩⟩ | ⟨⟩
    · dsimp only
      split_ifs
      · change (encSum (encSilentOption encCRSTriple) encCRSTriple
            (Sum.inl (some (ddhCRS F x)))).length ≤ _
        enc_len
      · change (encSum (encSilentOption encCRSTriple) encCRSTriple (Sum.inl none)).length ≤ _
        enc_len
    · change (encSum (encSilentOption encCRSTriple) encCRSTriple (Sum.inr (ddhCRS F x))).length ≤ _
      enc_len

private theorem runWith_dualModeCRSOracle_lowerQuery (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) (x : F.DDHInput) (z : List Bool)
    (q : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit) :
    ProbOracleComp.runWith (fun cw g => ProbComp.eval (dualModeCRSOracle F C (x, z) cw g))
        ((dualModeCRSWire n).lowerQuery (dualModeCRSReplyCap F x.groupParameters) q) () =
      (Machine.closeEval (((fixedFcrsMachine n (ddhCRS F x) C).handle q).run ())).map
        (Prod.map id (fun _ => ())) := by
  have hrep : dualModeCRSOracleReply F C x
      ((dualModeCRSWire n).channel q, (dualModeCRSWire n).request q) = (dualModeCRSWire n).reply q
      (match q with
        | .inl (i, ()) => if i ∈ C then none else some (ddhCRS F x)
        | .inr (.inl (i, ())) => .inl (if i ∈ C then some (ddhCRS F x) else none)
        | .inr (.inr ()) => .inr (ddhCRS F x)) := by
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;> simp only [dualModeCRSWire, WordInterface.exec,
      WordInterface.sum, WordInterface.net, dualModeCRSOracleReply, Sum.map_inl, Sum.map_inr,
      Sum.elim_inl, Sum.elim_inr, Decoder.decode_enc]
  have hfit := hrep ▸ length_dualModeCRSOracle_le F C x
    ((dualModeCRSWire n).channel q, (dualModeCRSWire n).request q)
  rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, dualModeCRSOracle, ProbComp.eval_pure, hrep]
  simp only [PMF.pure_map, Prod.map_apply, id_eq, List.take_of_length_le hfit,
    (dualModeCRSWire n).decodeReply_reply]
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩ <;> uc_norm [fixedFcrsMachine, StateT.run]

private theorem isPPTOn_dualModeCRSOracle (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n)) :
    IsPPTOn
      (encHandlerCall (encProd F.encDDHInput encBits)
        (encFinite (dualModeCRSWire n).Channel) encUnit)
      (encProd encBits encUnit)
      (fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) × Unit =>
        dualModeCRSOracle F C p.1 p.2.1 p.2.2) := by
  have _ := (crsPartyPort n crsTripleDecoder).queryDecoder.computableInPolyTime
  have _ := (dualModeCRSRoutedNetPort n).queryDecoder.computableInPolyTime
  refine ComputableInPolyTime.isPPTOn (ComputableInPolyTime.finite_cases
    (tag := fun p : (F.DDHInput × List Bool) × ((dualModeCRSWire n).Channel × List Bool) ×
        Unit => p.2.1.1)
    (branch := fun c p => (dualModeCRSOracleReply F C p.1.1 (c, p.2.1.2), ()))
    (by realize_ppt [encHandlerCall]) fun c => ?_)
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> realize_ppt [dualModeCRSOracleReply, encHandlerCall]

/-- `dualModeCRSDistinguisher F C Z draw` is uniform strict PPT whenever `Z` is strict PPT over
`crsPartyPort` / `dualModeCRSRoutedNetPort` and `draw` is uniform strict PPT. -/
theorem isPPT_dualModeCRSDistinguisher (F : PrimeOrderGroupFamily) {n : ℕ} [NeZero n]
    (C : Finset (Fin n))
    {Z : Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)}
    {draw : ℕ → ProbComp (List Bool)}
    (hZ : Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n))
    (hdraw : IsPPTOn encUnary encBits draw) :
    (dualModeCRSDistinguisher F C Z draw).IsPPT := by
  let pairEnc := encProd F.encDDHInput encBits
  have hfst : ComputableInPolyTime (Prod.fst : F.DDHInput × List Bool → F.DDHInput)
      pairEnc F.encDDHInput := by polytime
  have hsec := F.encDDHInput_secParam_polyTime hfst
  have hdesc := F.encDDHInput_groupParameters_polyTime hfst
  have hB := F.computableInPolyTime_elemLenBound hdesc
  have hprep : ComputableInPolyTime
      (fun a : F.DDHInput × List Bool =>
        ({ secParam := a.1.secParam
           replyBound := dualModeCRSReplyCap F a.1.groupParameters
           aux := a.2 } : EnvParam)) pairEnc encEnvParam := by
    polytime [dualModeCRSReplyCap]
  have hres : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool =>
        dualModeCRSReplyCap F p.1.1.groupParameters)
      (encProd pairEnc encBits) encUnary := by
    have hB' : ComputableInPolyTime
        (fun p : (F.DDHInput × List Bool) × List Bool => F.elemLenBound p.1.1.groupParameters)
        (encProd pairEnc encBits) encUnary := by polytime
    polytime [dualModeCRSReplyCap]
  have hrun := IsOraclePPTOn.isPPTOn_runState hZ (oracle := dualModeCRSOracle F C)
    (initial := fun _ => ())
    (resources := fun a _ => dualModeCRSReplyCap F a.1.groupParameters)
    hprep (isPPTOn_dualModeCRSOracle F C) (.const ()) (fun _ _ => True) (fun _ => trivial) hres
    (fun a req _ _ y hy => by
      simp only [dualModeCRSOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      refine ⟨trivial, length_dualModeCRSOracle_le F C a.1 req, by simp⟩)
  have hclosed : IsPPTOn pairEnc encBool (fun a : F.DDHInput × List Bool =>
      (fixedFcrsMachine n (ddhCRS F a.1) C).run (Z a.1.secParam a.2)) :=
    (hrun.map (f := Prod.fst) (by polytime)).congr fun a =>
      (dualModeCRSWire n).eval_map_fst_runState_eq_eval_run
        (dualModeCRSReplyCap F a.1.groupParameters) (dualModeCRSOracle F C a)
        (fixedFcrsMachine n (ddhCRS F a.1) C) (fun _ => ()) () rfl
        (fun q _ => runWith_dualModeCRSOracle_lowerQuery F C a.1 a.2 q) (Z a.1.secParam a.2)
  exact (hdraw.preprocess (F.encDDHInput_secParam_polyTime .id')).bind_with hclosed

/-- Additive DDH-plus-`sampleExp` error expression `εDDH κ B + 5 / 2 ^ κ` evaluated at a
`ControlProfile` `B`. When paired with `exists_polyControlProfile_dualModeCRS_advantage_of_isPPT`,
`B` is chosen existentially after `(A, C, Z, draw)` and therefore yields no finite-`κ` concrete
bound. -/
@[expose] noncomputable def dualModeCRSConcreteBound (εDDH : ℕ → ControlProfile → ℝ≥0)
    (κ : ℕ) (B : ControlProfile) : ℝ≥0 :=
  εDDH κ B + 5 / (2 : ℝ≥0) ^ κ

/-- Intermediate step (falls short of a concrete finite-`κ` resource-mapping bound): from
asymptotic strict-PPT certificates `(hA, hZ, hdraw)` (not a concrete `RuntimeBudget` or
`ControlProfile` bound), extracts a non-explicit post-adversary `(A, C, Z, draw)`-dependent
polynomial `ControlProfile` `B` witnessing `WithinDDHControl F κ B` for the absorbed
`dualModeCRSDistinguisher` and bounding the mode-switching advantage by
`dualModeCRSConcreteBound εDDH κ B` at every `κ`. Because `B` is chosen existentially after
`(A, C, Z, draw)` with no explicit relation to a caller-supplied budget, this yields no finite-`κ`
concrete bound; pre-adversary `RuntimeBudget`-to-`ControlProfile` lifting for interactive
oracle-PTM UC environments remains open (asymptotic UC realization is recovered directly by
`dualModeCRS_emulatesOn_of_ddhControlWithin`). -/
theorem exists_polyControlProfile_dualModeCRS_advantage_of_isPPT (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (hA : (dualModeCRSSource n control).Eligible control A)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z)
    {draw : ℕ → ProbComp (List Bool)} (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ κ, PrimeOrderGroupFamily.WithinDDHControl F κ B
        (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw)) ∧
      ∀ κ, Game.advantage
        (Computational.sampled (exec (dualModeDDHCRSProtocol F d n) A C Z) draw κ)
        (Computational.sampled (exec (dualModeMessyCRSProtocol F d n) A C Z) draw κ) ≤
        dualModeCRSConcreteBound εDDH κ B := by
  have hZ' : (absorbAdversary C A Z).IsPPT (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) :=
    hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2.2
  obtain ⟨B, hB_poly, hB_ctrl⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dualModeCRSDistinguisher F C hZ' hdraw)
  refine ⟨B, hB_poly, hB_ctrl, fun κ => ?_⟩
  exact (advantage_dualModeCRS_le F d A C Z draw κ).trans
    (add_le_add (hDDH κ B (dualModeCRSDistinguisher F C (absorbAdversary C A Z) draw)
      (hB_ctrl κ)) le_rfl)

private theorem negligible_dualModeCRS_of_ddh (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k)))
    (A : ExecAdversary n Unit CRSTriple Unit CRSTriple AdvQ AdvR)
    (hA : (dualModeCRSSource n control).Eligible control A)
    (C : Finset (Fin n)) (Z : Environment n Unit CRSTriple AdvQ AdvR)
    (hZ : (dualModeCRSSource n control).Tests (crsPartyPort n crsTripleDecoder) control A C Z)
    {draw : ℕ → ProbComp (List Bool)} (hdraw : IsPPTOn encUnary encBits draw) :
    Negligible fun κ =>
      Game.advantage
        (Computational.sampled (exec (dualModeDDHCRSProtocol F d n) A C Z) draw κ)
        (Computational.sampled (exec (dualModeMessyCRSProtocol F d n) A C Z) draw κ) := by
  have hZ' : (absorbAdversary C A Z).IsPPT (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) :=
    hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2.2
  have hε := hDDH _ (isPPT_dualModeCRSDistinguisher F C hZ' hdraw)
  negligible using fun κ => advantage_dualModeCRS_le F d A C Z draw κ

/-- **Full asymptotic UC mode-switch recovery from standard `F.DDH`**
(`Computational.EmulatesOn`): given `F.DDH (fun k => PMF.pure (d k))`, `dualModeDDHCRSProtocol`
realizes `dualModeMessyCRSProtocol` across all admissible adversaries (`S = A`) and all corruption
sets `C ⊆ Fin n` (with no constructed-reduction premise). -/
theorem dualModeCRS_emulatesOn_of_ddh (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeCRSTarget n AdvQ AdvR)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) :=
  fun A hA => ⟨A, ⟨hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z hZ _ hdraw => negligible_dualModeCRS_of_ddh F d control hDDH A hA C Z hZ hdraw⟩

/-- Symmetric asymptotic UC mode-switch recovery (`dualModeMessyCRSProtocol` realizing
`dualModeDDHCRSProtocol`) from standard `F.DDH`. -/
theorem dualModeMessy_emulatesOn_dualModeDDH_of_ddh (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hDDH : F.DDH (fun k => PMF.pure (d k))) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeCRSTarget n AdvQ AdvR)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) :=
  fun A hA => ⟨A, ⟨hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ _ hdraw => by
    simpa only [Game.advantage_comm] using
      negligible_dualModeCRS_of_ddh F d control hDDH A hA C Z hZ hdraw⟩

/-- **Full asymptotic UC mode-switch recovery from finite-control DDH**
(`Computational.EmulatesOn`): given any finite-control DDH bound `hDDH` whose concrete error
`εDDH κ B` is negligible along polynomial `ControlProfile`s, `dualModeDDHCRSProtocol` realizes
`dualModeMessyCRSProtocol` across all admissible adversaries (`S = A`) and all corruption sets
`C ⊆ Fin n` (with no constructed-reduction premise). -/
theorem dualModeCRS_emulatesOn_of_ddhControlWithin (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeCRSTarget n AdvQ AdvR)
      (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) :=
  fun A hA => ⟨A, ⟨hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ _ hdraw => by
    obtain ⟨B, hB_poly, _, hbd⟩ :=
      exists_polyControlProfile_dualModeCRS_advantage_of_isPPT F d control hDDH A hA C Z hZ hdraw
    exact negligible_of_le ((hneg B hB_poly).add (negligible_const_div_two_pow 5)) hbd⟩

/-- Symmetric asymptotic UC mode-switch recovery (`dualModeMessyCRSProtocol` realizing
`dualModeDDHCRSProtocol`) from finite-control DDH. -/
theorem dualModeMessy_emulatesOn_dualModeDDH_of_ddhControlWithin (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {n : ℕ} [NeZero n] {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun k => PMF.pure (d k)))
      (F.ddhRandomGame (fun k => PMF.pure (d k)))
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) control
      (dualModeCRSSource n control) (dualModeCRSTarget n AdvQ AdvR)
      (dualModeMessyCRSProtocol F d n) (dualModeDDHCRSProtocol F d n) :=
  dualModeMessy_emulatesOn_dualModeDDH_of_ddh F d control
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)

/-! ### 4. Concrete separation and sharpness witnesses (`ucWithinCalls` and `RuntimeBudget`) -/

open Classical in
/-- `1`-query honest-party separation environment: queries honest party `i` once and tests whether
the returned `CRSTriple` lies in the DDH relation `{ crsOfExponents F (d κ) x s (x * s) }`. -/
@[expose] noncomputable def dualModeCRSSepEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} (i : Fin n) :
    Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  fun κ _ => do
    let r ← queryParty i ()
    match r with
    | some crs =>
        return decide (∃ x s : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) x s (x * s))
    | none => return false

/-- `dualModeCRSSepEnv` makes at most `1` oracle query on every security parameter and auxiliary
word (`ucWithinCalls κ 1`). -/
theorem dualModeCRSSepEnv_isQueryBounded (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} (i : Fin n) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (dualModeCRSSepEnv F d i κ z) 1 := by
  dsimp only [dualModeCRSSepEnv, queryParty]
  have hq : OracleComp.IsQueryBounded (ProbOracleComp.query
      (spec := execSpec n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
      (.inl (i, ()))) 1 :=
    OracleComp.IsCostBounded.query _
  exact (hq.bind fun r => by rcases r with _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0).mono
    (by decide)

private theorem eval_exec_fcrs_queryParty {n : ℕ} {CRS : Type} (sample : ℕ → ProbComp CRS)
    {AdvQ AdvR : Type} (S : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (pred : ℕ → CRS → Bool) (κ : ℕ)
    (z : List Bool) :
    (exec (fcrs n sample).toProtocol S C (fun k _ => do
        let r ← queryParty i ()
        match r with
        | some crs => return pred k crs
        | none => return false) κ z).eval =
      (sample κ).eval.map (pred κ) := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : ∀ (k : (liftAdversary (S κ C)).State × CRS → PMF Bool),
      (execMachine (fcrs n sample).toProtocol S κ C).init.eval.bind k =
        (sample κ).eval.bind fun crs => ((liftAdversary (S κ C)).init).eval.bind fun u =>
          k (u, crs) := fun k => by
    uc_norm [execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol, fcrs]
  refine (hinit _).trans ?_
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  rw [Function.comp_apply,
    ← PMF.bind_const ((liftAdversary (S κ C)).init).eval (PMF.pure (pred κ crs))]
  refine congrArg _ (funext fun u => ?_)
  have hstep : Machine.closeEval ((execMachine (fcrs n sample).toProtocol S κ C).runFrom
      (do
        let r ← queryParty i ()
        match r with
        | some crs => return pred κ crs
        | none => return false) (u, crs)) = PMF.pure (pred κ crs, (u, crs)) :=
    (closeEval_execMachine_ideal_queryParty (fcrs n sample) S κ hi () _ u crs).trans
      (by uc_norm [fcrs, StateT.run])
  exact (congrArg (PMF.map Prod.fst) hstep).trans (PMF.pure_map _ _)

private theorem eval_exec_fcrs_dualModeCRSSepEnv {n : ℕ} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (sample : ℕ → ProbComp CRSTriple) (S : CRSAdv n)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol S C (dualModeCRSSepEnv F d i) κ z).eval =
      (sample κ).eval.map fun crs =>
        @decide (∃ x s : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) x s (x * s))
          (Classical.propDecidable _) := by
  unfold dualModeCRSSepEnv
  convert eval_exec_fcrs_queryParty sample S hi
    (fun k crs => @decide (∃ x s : ZMod (F.order (d k)), crs = crsOfExponents F (d k) x s (x * s))
      (Classical.propDecidable _)) κ z
  rename_i k opt
  cases opt with
  | none => rfl
  | some crs => exact congrArg _ (congrArg _ (Subsingleton.elim _ _))

private theorem crsOfExponents_eq_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {x s t x' s' t' : ZMod (F.order desc)} :
    crsOfExponents F desc x s t = crsOfExponents F desc x' s' t' ↔
      x = x' ∧ s = s' ∧ t = t' := by
  refine ⟨fun h => ?_, fun ⟨hx, hs, ht⟩ => hx ▸ hs ▸ ht ▸ rfl⟩
  have hinj {a b : ZMod (F.order desc)}
      (he : F.encode desc (a • F.generator desc) = F.encode desc (b • F.generator desc)) : a = b :=
    F.smul_generator_injective desc (F.encode_injective desc he)
  exact ⟨hinj (congrArg CRSTriple.h h), hinj (congrArg CRSTriple.u h),
    hinj (congrArg CRSTriple.v h)⟩

private theorem eval_ucDummy_dualModeCRSSepEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) (aux : List Bool) :
    ucDummyGame (dualModeDDHCRSProtocol F d n) ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ =
      PMF.pure true := by
  dsimp only [ucDummyGame, ucGame]
  rw [eval_exec_fcrs_dualModeCRSSepEnv F d (dualModeDDHSample F d) _ hi κ aux]
  simp only [dualModeDDHSample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hconst (a b : ℕ) :
      @decide (∃ x s : ZMod (F.order (d κ)),
          crsOfExponents F (d κ) a b (a * b) = crsOfExponents F (d κ) x s (x * s))
        (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨a, b, rfl⟩
  simp only [hconst, PMF.bind_const]

private theorem succProb_ucMessy_dualModeCRSSepEnv_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (S : CRSAdv n) (κ : ℕ) (aux : List Bool) :
    Game.succProbability
        (ucGame (dualModeMessyCRSProtocol F d n) S ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ) ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  dsimp only [ucGame]
  rw [eval_exec_fcrs_dualModeCRSSepEnv F d (dualModeMessySample F d) S hi κ aux]
  simp only [dualModeMessySample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  rw [← Game.advantage_pure_false, show PMF.pure false = (F.sampleExp κ (d κ)).eval.bind fun _ =>
      (F.sampleExp κ (d κ)).eval.bind fun _ => PMF.pure false by simp only [PMF.bind_const]]
  peel_binds x s
  simpa only [PMF.bind_const] using F.advantage_bind_sampleExp_of_eq_of_ne κ (d κ)
    ((x : ZMod (F.order (d κ))) * (s : ZMod (F.order (d κ))))
    (fun t => PMF.pure (@decide (∃ x' s' : ZMod (F.order (d κ)),
      crsOfExponents F (d κ) x s t = crsOfExponents F (d κ) x' s' (x' * s'))
      (Classical.propDecidable _)))
    (fun _ => PMF.pure false) fun t ht => by
      congr 1
      rw [decide_eq_false_iff_not]
      rintro ⟨x', s', h⟩
      rcases (crsOfExponents_eq_iff F (d κ)).mp h with ⟨rfl, rfl, hteq⟩
      exact ht hteq

/-- **`1`-call (`ucWithinCalls ... 1`) honest-party separation and sharpness witness**:
for every prime-order group family `F`, descriptor schedule `d`, party count `n ≥ 1`, honest party
`i ∉ C`, and **every** unbounded simulator `S`, the `1`-call environment `dualModeCRSSepEnv`
separates `dualModeDDHCRSProtocol` (accepting with probability `1`) from `dualModeMessyCRSProtocol`
with distinguishing advantage at least `1 - ((F.order (d κ))⁻¹ + 1 / 2 ^ κ)`. In particular, no
statistical `ucWithinCalls` realization holds whenever `q ≥ 2, κ ≥ 2`. -/
theorem dualModeCRSSep_advantage_ge (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (κ : ℕ) (aux : List Bool) :
    1 - ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) ≤
      Game.advantage
        (ucDummyGame (dualModeDDHCRSProtocol F d n) ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ)
        (ucGame (dualModeMessyCRSProtocol F d n) S ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ) := by
  have h2 : Game.succProbability
      (ucGame (dualModeMessyCRSProtocol F d n) S ⟨C, dualModeCRSSepEnv F d i, aux⟩ κ) ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ :=
    succProb_ucMessy_dualModeCRSSepEnv_le F d hi S κ aux
  rw [eval_ucDummy_dualModeCRSSepEnv F d hi κ aux, Game.advantage, NNReal.nnDist_eq,
    show Game.succProbability (PMF.pure true) = 1 by simp [Game.succProbability]]
  exact (tsub_le_tsub_left h2 1).trans (le_max_left _ _)

/-- Refutes every `ucWithinCalls` mode-switching claim with error `< 1 - (1 / q + 1 / 2 ^ κ)`
against **every** unbounded simulator `S` when `n ≥ 1` (`[NeZero n]`) and `1 ≤ qZ`. -/
theorem dualModeCRSSep_not_ucWithinCalls (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {n : ℕ} [NeZero n]
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
    (ε : ℕ → ℕ → ℝ≥0)
    (hκ : ∃ κ qZ, 1 ≤ qZ ∧ ε κ qZ < 1 - ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ)) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dualModeDDHCRSProtocol F d n))
      (ucGame (dualModeMessyCRSProtocol F d n) S)
      ucWithinCalls ε := by
  intro hInd
  obtain ⟨κ, qZ, hq, hlt⟩ := hκ
  have hwithin : ucWithinCalls κ qZ ⟨∅, dualModeCRSSepEnv F d (0 : Fin n), []⟩ :=
    (dualModeCRSSepEnv_isQueryBounded F d 0 κ []).mono hq
  have hbd := hInd κ qZ ⟨∅, dualModeCRSSepEnv F d (0 : Fin n), []⟩ hwithin
  have hge := dualModeCRSSep_advantage_ge F d (Finset.notMem_empty (0 : Fin n)) S κ []
  exact (hge.trans hbd).not_gt hlt

/-- Uniform strict-PPT honest-party separation environment for any fixed prime-order group
descriptor `desc : F.Desc`: queries honest party `i` once and accepts iff
`crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0`. -/
@[expose] noncomputable def dualModeZeroEnv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} (i : Fin n) :
    Environment n Unit CRSTriple (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple) :=
  fun _ _ => do
    let r ← queryParty i ()
    match r with
    | some crs =>
        return decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)
    | none => return false

/-- `dualModeZeroEnv F desc i` is uniform strict PPT over `crsPartyPort n crsTripleDecoder` and
`dualModeCRSRoutedNetPort n`. -/
theorem isPPT_dualModeZeroEnv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] (i : Fin n) :
    (dualModeZeroEnv F desc i).IsPPT (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) := by
  let iface := dualModeCRSWire n
  have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by polytime
  have hq := iface.isOraclePPTOn_lowerWith_query
    (query := fun _ : EnvParam => (Sum.inl (i, ()) : (Fin n × Unit) ⊕ RoutedNetQ n Unit Unit))
    (limit := EnvParam.replyBound) (.const _) (.const _) hb
  let h0 : List Bool := F.encode desc 0
  have hcheck : ComputableInPolyTime
      (fun opt : Option CRSTriple => match opt with
        | some crs => decide (crs.h = h0 ∧ crs.v = h0)
        | none => false)
      (crsPartyPort n crsTripleDecoder).reply encBool := by
    have hsome : ComputableInPolyTime
        (fun p : Option CRSTriple × CRSTriple => decide (p.2.h = h0) && decide (p.2.v = h0))
        (encProd (encSilentOption encCRSTriple) encCRSTriple) encBool := by
      polytime
    refine (ComputableInPolyTime.optionElimWithInput
      (value := _root_.id) (fallback := fun _ => false)
      (body := fun _ crs => decide (crs.h = h0) && decide (crs.v = h0))
      (by polytime) (by polytime) hsome).of_enc_eq fun opt => ?_
    cases opt with
    | none => rfl
    | some crs => simp only [Option.elim, _root_.id, Bool.decide_and]
  refine ((IsOraclePPTOn.iff_encoded.mpr hq).map hcheck).congr fun e _ o s => ?_
  apply congrArg (fun p => ProbOracleComp.runWith o p s)
  simp only [dualModeZeroEnv, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, h0]
  rw [map_eq_bind_pure_comp]
  congr 1
  funext a
  cases a <;> rfl

private theorem eval_exec_fcrs_dualModeZeroEnv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} (sample : ℕ → ProbComp CRSTriple) (S : CRSAdv n)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol S C (dualModeZeroEnv F desc i) κ z).eval =
      (sample κ).eval.map fun crs =>
        decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0) := by
  unfold dualModeZeroEnv
  convert eval_exec_fcrs_queryParty sample S hi
    (fun _ crs => decide (crs.h = F.encode desc 0 ∧ crs.v = F.encode desc 0)) κ z
  rename_i opt
  cases opt <;> rfl

private theorem smul_gen_encode_eq_zero_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (a : ZMod (F.order desc)) :
    F.encode desc (a • F.generator desc) = F.encode desc 0 ↔ a = 0 := by
  rw [(F.encode_injective desc).eq_iff, ← zero_smul (ZMod (F.order desc)) (F.generator desc)]
  exact (F.smul_generator_injective desc).eq_iff

private theorem crs_ddh_zero_iff (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s : ZMod (F.order desc)) :
    ((crsOfExponents F desc x s (x * s)).h = F.encode desc 0 ∧
      (crsOfExponents F desc x s (x * s)).v = F.encode desc 0) ↔ x = 0 := by
  simp only [crsOfExponents, smul_gen_encode_eq_zero_iff]
  exact ⟨And.left, fun hx => ⟨hx, by simp [hx]⟩⟩

/-- Concrete distinguishing advantage lower bound for `dualModeZeroEnv F desc i` on a constant
group schedule `fun _ => desc` against **every** simulator `S`. -/
theorem dualModeZero_advantage_ge (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    (S : ExecAdversary n Unit CRSTriple Unit CRSTriple
      (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) (κ : ℕ) :
    ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ ≤
      Game.advantage
        (Computational.sampled (exec (dualModeDDHCRSProtocol F (fun _ => desc) n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
          C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ)
        (Computational.sampled (exec (dualModeMessyCRSProtocol F (fun _ => desc) n)
          S C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ) := by
  have : NeZero (F.order desc) := ⟨(F.prime_order desc).ne_zero⟩
  let u := PMF.uniformOfFintype (ZMod (F.order desc))
  let pD : Game := (F.sampleExp κ desc).eval.bind fun x =>
    PMF.pure (decide ((x : ZMod (F.order desc)) = 0))
  let pM : Game := (F.sampleExp κ desc).eval.bind fun x =>
    (F.sampleExp κ desc).eval.bind fun t =>
      PMF.pure (decide ((x : ZMod (F.order desc)) = 0) && decide ((t : ZMod (F.order desc)) = 0))
  let uD : Game := u.bind fun x => PMF.pure (decide (x = 0))
  let uM : Game := u.bind fun x => u.bind fun t => PMF.pure (decide (x = 0) && decide (t = 0))
  have hD_exec : Computational.sampled
      (exec (dualModeDDHCRSProtocol F (fun _ => desc) n)
        (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ = pD := by
    simp only [Computational.sampled, ProbComp.eval_pure,
      eval_exec_fcrs_dualModeZeroEnv F desc _ _ hi, dualModeDDHSample, ProbComp.eval_bind,
      PMF.map_bind, PMF.pure_map, crs_ddh_zero_iff, PMF.bind_const, pD]
  have hM_exec : Computational.sampled
      (exec (dualModeMessyCRSProtocol F (fun _ => desc) n)
        S C (dualModeZeroEnv F desc i)) (fun _ => pure []) κ = pM := by
    simp only [Computational.sampled, ProbComp.eval_pure,
      eval_exec_fcrs_dualModeZeroEnv F desc _ _ hi, dualModeMessySample, ProbComp.eval_bind,
      PMF.map_bind, PMF.pure_map, crsOfExponents, smul_gen_encode_eq_zero_iff, PMF.bind_const,
      Bool.decide_and, pM]
  have hD_bd : Game.advantage uD pD ≤ 1 / (2 : ℝ≥0) ^ κ := by
    rw [Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le κ desc fun x : ZMod _ => PMF.pure (decide (x = 0))
  have hM_bd : Game.advantage pM uM ≤ 2 / (2 : ℝ≥0) ^ κ :=
    F.advantage_bind_sampleExp_pair_le κ desc fun x t : ZMod _ =>
      PMF.pure (decide (x = 0) && decide (t = 0))
  have huD : Game.succProbability uD = (F.order desc : ℝ≥0)⁻¹ := by
    have h := PMF.bind_pure_decide_eq_apply_true' u 0
    rw [PMF.uniformOfFintype_apply, ZMod.card] at h
    ennreal_to_nnreal at h
    exact h
  have huM : Game.succProbability uM = (F.order desc : ℝ≥0)⁻¹ * (F.order desc : ℝ≥0)⁻¹ := by
    have h := PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true u u 0 0
    rw [PMF.uniformOfFintype_apply, ZMod.card] at h
    ennreal_to_nnreal at h
    exact h
  have hsum : ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 +
      (F.order desc : ℝ≥0)⁻¹ * (F.order desc : ℝ≥0)⁻¹ = (F.order desc : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_inj]
    have hqne : (F.order desc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order desc).ne_zero
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_inv,
      NNReal.coe_natCast, Nat.cast_sub (F.prime_order desc).one_le, Nat.cast_one]
    field_simp
    ring
  have hgap : ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 ≤ Game.advantage uD uM := by
    rw [Game.advantage, NNReal.nnDist_eq, huD, huM, tsub_eq_of_eq_add hsum.symm]
    exact le_max_left _ _
  rw [hD_exec, hM_exec]
  refine tsub_le_iff_right.mpr (hgap.trans ?_)
  game_trans [pD, pM] using [hD_bd, le_rfl, hM_bd]

private theorem dualModeZero_gap_pos (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    (0 : ℝ≥0) < ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 := by
  have h2 := (F.prime_order desc).two_le
  have hpos := (F.prime_order desc).pos
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt h2) (by positivity)

private theorem dualModeZero_eventually_ge_half (F : PrimeOrderGroupFamily) (desc : F.Desc) :
    ∃ K : ℕ, ∀ κ ≥ K,
      (((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2) / 2 ≤
        ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ := by
  set δ : ℝ≥0 := ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2
  have hlim := (negligible_const_div_two_pow 3) 0
  simp only [pow_zero, one_mul, Nat.cast_ofNat] at hlim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (half_pos (dualModeZero_gap_pos F desc))))
  refine ⟨K, fun κ hκ => (le_tsub_iff_right ((hK κ hκ).le.trans (half_le_self (by positivity)))).mpr
    ((add_le_add le_rfl (hK κ hκ).le).trans_eq (add_halves δ))⟩

private theorem dualModeZero_not_concreteWitness (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C)
    {budget : ℕ → Computational.RuntimeBudget}
    (hcap : ∀ κ, dualModeCRSReplyCap F desc ≤ (budget κ).replyCap)
    (hrun : ∀ κ, Computational.WithinRuntime (crsPartyPort n crsTripleDecoder)
      (dualModeCRSRoutedNetPort n) κ (budget κ) (dualModeZeroEnv F desc i) (fun _ => pure []))
    (S : CRSAdv n) (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
    (ε : ℕ → Computational.RuntimeBudget → ℝ≥0)
    (hlt : ∃ κ, ε κ (budget κ) <
      ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ) :
    ¬ Computational.ConcreteWitness
      (dualModeCRSDummyRuntimeSource F (fun _ => desc) n)
      (dualModeCRSRuntimeTarget n (dualModeCRSRoutedNetPort n))
      (dualModeDDHCRSProtocol F (fun _ => desc) n) (dualModeMessyCRSProtocol F (fun _ => desc) n)
      (crsDummy n) S Φ ε := fun hw =>
  let ⟨κ, hlt⟩ := hlt
  ((dualModeZero_advantage_ge F desc hi S κ).trans
    (hw.bound κ (budget κ) C (dualModeZeroEnv F desc i) (fun _ => pure [])
      ((dualModeCRSDummyRuntimeSource_tester_iff F (fun _ => desc) n κ (budget κ) (crsDummy n) C
        (dualModeZeroEnv F desc i) (fun _ => pure [])).mpr ⟨rfl, hcap κ, hrun κ⟩))).not_gt hlt

private theorem dualModeZero_not_witness (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (S : CRSAdv n) :
    ¬ Computational.Witness (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
      (dualModeCRSSource n (dualModeCRSRoutedNetPort n))
      (dualModeCRSTarget n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
      (dualModeDDHCRSProtocol F (fun _ => desc) n) (dualModeMessyCRSProtocol F (fun _ => desc) n)
      (crsDummy n) S := by
  intro hW
  obtain ⟨K1, hK1⟩ := dualModeZero_eventually_ge_half F desc
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hlim := hW.close C (dualModeZeroEnv F desc i)
    (dualModeCRSSource_tests_dummy n C (isPPT_dualModeZeroEnv F desc i)) _ hdraw 0
  simp only [pow_zero, one_mul] at hlim
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (half_pos (dualModeZero_gap_pos F desc))))
  exact (hK2 (max K1 K2) (le_max_right _ _)).not_ge
    ((hK1 (max K1 K2) (le_max_left _ _)).trans
      (dualModeZero_advantage_ge F desc hi S (max K1 K2)))

/-- **Concrete polynomial-time `RuntimeBudget` separation, non-vacuity, and DDH-failure witness**:
for any prime-order group family `F`, any fixed descriptor `desc : F.Desc`, any `n ≥ 1`, and any
honest party `i ∉ C`, `dualModeZeroEnv F desc i` runs in `WithinRuntime` along a
`RuntimeBudget.IsPolynomial` schedule `budget` covering `dualModeCRSReplyCap`, attains advantage at
least `((F.order desc - 1) : ℝ≥0) / (F.order desc) ^ 2 - 3 / 2 ^ κ` against every simulator `S`,
and refutes `ConcreteWitness` and `ConcreteEmulates` on `dualModeCRSDummyRuntimeSource`, as well as
`Witness`, `EmulatesOn`, and `F.DDH (fun _ => PMF.pure desc)`. -/
theorem dualModeZero_runtime_separation (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {n : ℕ} [NeZero n] {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) :
    let d : ℕ → F.Desc := fun _ => desc
    let draw : Computational.Sampler := fun _ => pure []
    let Z := dualModeZeroEnv F desc i
    let gap : ℕ → ℝ≥0 := fun κ =>
      ((F.order desc - 1 : ℕ) : ℝ≥0) / (F.order desc : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ κ
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Z.IsPPT (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n) ∧
      IsPPTOn encUnary encBits draw ∧
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, dualModeCRSReplyCap F (d κ) ≤ (budget κ).replyCap) ∧
      (∀ κ, Computational.WithinRuntime (crsPartyPort n crsTripleDecoder)
        (dualModeCRSRoutedNetPort n) κ (budget κ) Z draw) ∧
      (∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple)) (κ : ℕ),
        gap κ ≤
          Game.advantage
            (Computational.sampled (exec (dualModeDDHCRSProtocol F d n)
              (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
              C Z) draw κ)
            (Computational.sampled (exec (dualModeMessyCRSProtocol F d n) S C Z) draw κ)) ∧
      (∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple))
          (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.RuntimeBudget → ℝ≥0),
        (∃ κ, ε κ (budget κ) < gap κ) →
        ¬ Computational.ConcreteWitness
          (dualModeCRSDummyRuntimeSource F d n)
          (dualModeCRSRuntimeTarget n (dualModeCRSRoutedNetPort n))
          (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) S Φ ε) ∧
      (∀ (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.RuntimeBudget → ℝ≥0),
        (∃ κ, ε κ (budget κ) < gap κ) →
        ¬ Computational.ConcreteEmulates
          (dualModeCRSDummyRuntimeSource F d n)
          (dualModeCRSRuntimeTarget n (dualModeCRSRoutedNetPort n))
          (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) Φ ε) ∧
      (∀ (S : ExecAdversary n Unit CRSTriple Unit CRSTriple (RoutedNetQ n Unit Unit)
          (RoutedNetR CRSTriple CRSTriple)),
        ¬ Computational.Witness (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
          (dualModeCRSSource n (dualModeCRSRoutedNetPort n))
          (dualModeCRSTarget n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
          (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n)
          (dummyAdversary n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple)) S) ∧
      ¬ Computational.EmulatesOn (crsPartyPort n crsTripleDecoder) (dualModeCRSRoutedNetPort n)
        (dualModeCRSSource n (dualModeCRSRoutedNetPort n))
        (dualModeCRSTarget n (RoutedNetQ n Unit Unit) (RoutedNetR CRSTriple CRSTriple))
        (dualModeDDHCRSProtocol F d n) (dualModeMessyCRSProtocol F d n) ∧
      ¬ F.DDH (fun _ => PMF.pure desc) := by
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hZ := isPPT_dualModeZeroEnv F desc i
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ hdraw _
    (polynomiallyBounded_dualModeCRSReplyCap F (.const desc))
  refine ⟨budget, hZ, hdraw, hpoly, hcap, hrun, dualModeZero_advantage_ge F desc hi,
    fun S Φ ε hlt => dualModeZero_not_concreteWitness F desc hi hcap hrun S Φ ε hlt,
    fun Φ ε hlt hEm =>
      let ⟨S, wS⟩ := hEm _ ((dualModeCRSDummyRuntimeSource_adversary_iff F _ n _).mpr rfl)
      dualModeZero_not_concreteWitness F desc hi hcap hrun S Φ ε hlt wS,
    dualModeZero_not_witness F desc hi,
    fun hEm => let ⟨S, wS⟩ := hEm _ (dualModeCRSSource_eligible_dummy n)
      dualModeZero_not_witness F desc hi S wS,
    fun hddh => not_negligible_const
      (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order desc).pos.ne'))
      (PrimeOrderGroupFamily.DDH.negligible_inv_order hddh)⟩

end Cslib.Crypto.Protocols.UC
