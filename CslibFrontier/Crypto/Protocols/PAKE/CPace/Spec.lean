/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.CPace.Framing
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# CPace protocol specification, wrapper, and algebraic security core

This module formalizes the CPace balanced PAKE protocol over an additive prime-order `ZMod q`-module
`G` following the CFRG CPace specification (`cfrg/draft-irtf-cfrg-cpace`, commit
`8fb4056e1b9201927d9f651b9970d9d5660c7892`, rendered Sections 6–9) and the initiator–responder
CPace wrapper specified as Stage 1 of `CPaceOQUAKE` (`chris-wood/draft-pqpake`,
`draft-vos-cfrg-pqpake.md`, commit `b07674277361`, Sections 5, 7, 11.3, and Appendix B):

1. **Group environment and verification (`CPaceParams`, `calcGenerator`, `scalarMultVfy`):**
   Models prime-order group abstractions (such as Ristretto255/Decaf448 in rendered Section 8.3 and
   Short-Weierstrass prime-order groups in rendered Section 8.4) with explicit public-share wire
   encoding/decoding (`encode`, `decode`, `decode_encode`), separate shared-secret encoding
   (`encodeShared`, matching full-point encoding in Section 8.3 and big-endian x-coordinate
   `FE2OSP(x(P))` in Sections 8.4 and 8.4.3), generator derivation via `generatorString`
   (Section 8.1), and `scalarMultVfy` returning `none` (modeling `G.I` / abort) whenever the peer
   share fails to decode, decodes to the neutral element `0`, or multiplies to `0` (rendered
   Sections 6.1, 7.2, and 9).
2. **Symmetric and initiator–responder modes (`initiate`, `finishSymmetric`, `respond`, `finish`):**
   Formalizes both the role-free symmetric protocol using `transcriptOC` and the
   initiator–responder protocol using `transcriptIR` (rendered Section 7.2), together with the
   PQ-PAKE Appendix B wrapper (`CPaceWrapperParams`, `WrapperInitState`, `cpaceWrapperInit`,
   `cpaceWrapperRespond`, `cpaceWrapperFinish`) binding `CI = dst || secretContext`,
   `sid = publicContext`, structural empty associated data `ADa = ADb = []`, and transcript hash
   `th`.
3. **Key agreement and abort boundaries:** Proves exact honest-run key agreement for
   initiator–responder mode (`respond_eq_some_of_ne_zero`, `finish_eq_some_of_ne_zero`,
   `finish_respond_eq`), symmetric mode (`symmetric_key_agreement`,
   `finishSymmetric_eq_some_of_ne_zero`), and the PQ-PAKE Appendix B wrapper
   (`cpaceWrapper_key_agreement`), together with exact abort characterizations
   (`scalarMultVfy_eq_none_iff`, `respond_eq_none_iff`, `finish_eq_none_iff`,
   `finishSymmetric_eq_none_iff`).
4. **Unconditional public-share and passive-transcript password hiding:** Over a prime-order group
   (`Fact q.Prime`, `Fintype.card G = q`), proves that for any nonzero generator `g ≠ 0` a uniform
   unit scalar `ya ← (ZMod q)ˣ` produces a uniformly distributed public share over `G \ {0}`
   (`publicShareGroup_uniform_nonzero`, `publicShare_uniform_nonzero`), making both the first
   message (`publicShare_distrib_eq_of_ne_zero`) and the full two-message passive transcript
   (`passiveTranscript_uniform_nonzero`, `passiveTranscript_distrib_eq_of_ne_zero`) statistically
   independent of `(PRS, CI, sid)` — the prime-order algebraic core of the unconditional
   password-hiding property used by `CPaceOQUAKE` (conditioned on nonzero derived generators;
   `draft-vos-cfrg-pqpake.md`, Sections 7 and 11.3).

## Scope

This module covers prime-order additive group environments with uniform unit scalars in `(ZMod q)ˣ`,
modeling the uniform `[1, q - 1]` scalar sampler (rendered Section 8.3 alternative and Section
8.4.3; note that Section 8.3's recommended bit-clearing sampler includes `0` with negligible
probability), deterministic protocol correctness, exact abort boundaries, and information-theoretic
passive-transcript password hiding. Single-coordinate Montgomery cofactor ladders (rendered
Section 8.2), random-oracle / sCDH / sSDH computational reductions (Haase–Labrique 2019,
Abdalla–Haase–Hesse, IACR ePrint 2021/114; locators not verified), and UC realization against
`F_PAKE` are left to subsequent milestones.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.CPace.CPaceParams`,
  `Cslib.Crypto.Protocols.PAKE.CPace.CPaceInputs`,
  `Cslib.Crypto.Protocols.PAKE.CPace.CPaceMessage`,
  `Cslib.Crypto.Protocols.PAKE.CPace.InitState`,
  `Cslib.Crypto.Protocols.PAKE.CPace.RespondOutput`: prime-order CPace environment and message
  records.
* `Cslib.Crypto.Protocols.PAKE.CPace.calcGenerator`,
  `Cslib.Crypto.Protocols.PAKE.CPace.publicShareGroup`,
  `Cslib.Crypto.Protocols.PAKE.CPace.publicShare`,
  `Cslib.Crypto.Protocols.PAKE.CPace.scalarMultVfy`: generator derivation, public shares, and
  verified scalar multiplication.
* `Cslib.Crypto.Protocols.PAKE.CPace.initiate`,
  `Cslib.Crypto.Protocols.PAKE.CPace.finishSymmetric`,
  `Cslib.Crypto.Protocols.PAKE.CPace.respond`,
  `Cslib.Crypto.Protocols.PAKE.CPace.finish`: symmetric and initiator–responder CPace protocol
  steps.
* `Cslib.Crypto.Protocols.PAKE.CPace.CPaceWrapperParams`,
  `Cslib.Crypto.Protocols.PAKE.CPace.WrapperInitState`,
  `Cslib.Crypto.Protocols.PAKE.CPace.WrapperRespondOutput`,
  `Cslib.Crypto.Protocols.PAKE.CPace.WrapperResult`,
  `Cslib.Crypto.Protocols.PAKE.CPace.cpaceWrapperInit`,
  `Cslib.Crypto.Protocols.PAKE.CPace.cpaceWrapperRespond`,
  `Cslib.Crypto.Protocols.PAKE.CPace.cpaceWrapperFinish`: PQ-PAKE Appendix B CPace wrapper.
* `Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscriptLaw`: joint distribution of `(Ya, Yb)` under
  independent uniform scalars.

## Main results

* `Cslib.Crypto.Protocols.PAKE.CPace.scalarMultVfy_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPace.respond_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPace.finish_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPace.finishSymmetric_eq_none_iff`: exact neutral-element and
  invalid-encoding abort characterizations.
* `Cslib.Crypto.Protocols.PAKE.CPace.finish_respond_eq`,
  `Cslib.Crypto.Protocols.PAKE.CPace.symmetric_key_agreement`,
  `Cslib.Crypto.Protocols.PAKE.CPace.finishSymmetric_eq_some_of_ne_zero`,
  `Cslib.Crypto.Protocols.PAKE.CPace.cpaceWrapper_key_agreement`: exact honest-run key agreement
  for initiator–responder, symmetric, and PQ-PAKE wrapper modes.
* `Cslib.Crypto.Protocols.PAKE.CPace.publicShare_uniform_nonzero`,
  `Cslib.Crypto.Protocols.PAKE.CPace.publicShare_distrib_eq_of_ne_zero`,
  `Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscript_uniform_nonzero`,
  `Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscript_distrib_eq_of_ne_zero`,
  `Cslib.Crypto.Protocols.PAKE.CPace.passiveTranscriptLaw_swap`: uniformity on `G \ {0}` and
  unconditional password hiding of CPace public shares and passive transcripts.

## References

* M. Abdalla, B. Haase, and J. Hesse, *CPace, a balanced composable PAKE*,
  `cfrg/draft-irtf-cfrg-cpace` (commit `8fb4056e1b9201927d9f651b9970d9d5660c7892`), rendered
  Sections 4.1 ("CPace inputs"), 6 ("Definitions and notation"), 7 ("The CPace protocol"),
  8 ("Implementation of recommended CPace cipher suites"), and 9 ("Implementation verification").
* J. Vos, S. Jarecki, and C. A. Wood, *Hybrid Post-Quantum Password Authenticated Key Exchange*,
  `chris-wood/draft-pqpake` (`draft-vos-cfrg-pqpake.md`, commit `b07674277361`), Sections 5, 7,
  11.3, and Appendix B.
* B. Haase and B. Labrique, *AuCPace: Efficient Verifier-Based PAKE Protocol Tailored for the
  IIoT*, TCHES 2019 (locator not verified).
* M. Abdalla, B. Haase, and J. Hesse, *Security Analysis of CPace*, IACR ePrint 2021/114
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.CPace

open Cslib.Crypto
open Cslib.Probability

/-! ### Prime-order CPace environment, inputs, and messages -/

/-- Prime-order additive CPace group and hash environment (`draft-irtf-cfrg-cpace`, rendered
Sections 6.1, 6.2, 8.1, 8.3, and 8.4). The group carrier `G` is an additive `ZMod q`-module with
neutral element `0`, public wire encoding `encode`, validating decoder `decode`, and shared-secret
encoding `encodeShared` (allowing full-point encoding as in Section 8.3 or x-coordinate-only
`FE2OSP(x(P))` encoding as in Sections 8.4 and 8.4.3). -/
structure CPaceParams (q : ℕ) (G : Type*) [AddCommGroup G] [Module (ZMod q) G] where
  /-- Domain-separation identifier `G.DSI` (rendered Section 6.1). -/
  dsi : List Byte
  /-- Input block size `H.s_in_bytes` of the hash function `H` (rendered Sections 6.2 and 8.1). -/
  sInBytes : ℕ
  /-- Deterministic map from `generatorString` octets to a group element in `G`
  (rendered Sections 8.2–8.4). -/
  mapToGroup : List Byte → G
  /-- Public wire encoding of a group element used by `G.scalar_mult` (rendered Sections 6.1, 8.3,
  and 8.4.3 — e.g., canonical Ristretto255/Decaf448 encodings or SEC1 uncompressed full-point
  encodings for Short-Weierstrass curves). -/
  encode : G → List Byte
  /-- Shared-secret octet-string encoding used by `G.scalar_mult_vfy` (rendered Sections 6.1, 8.3,
  and 8.4.3): equal to `encode` for Ristretto255/Decaf448 (Section 8.3), and the big-endian
  x-coordinate `FE2OSP(x(P))` (which is 2-to-1 since `x(P) = x(-P)`) for Short-Weierstrass
  prime-order curves such as P-256, P-384, and P-521 (Sections 8.4 and 8.4.3). -/
  encodeShared : G → List Byte
  /-- Validating octet-string decoder returning `none` on invalid encodings
  (rendered Sections 8.3–8.4). -/
  decode : List Byte → Option G
  /-- Every encoded group element decodes back to itself. -/
  decode_encode : ∀ x : G, decode (encode x) = some x
  /-- Hash function `H.hash` used to derive `ISK` (rendered Sections 6.2 and 7.2). -/
  hashISK : List Byte → List Byte

/-- Shared session inputs provisioned to each CPace party (`draft-irtf-cfrg-cpace`, rendered
Section 4.1). -/
structure CPaceInputs where
  /-- Password-related string `PRS`. -/
  prs : List Byte
  /-- Channel identifier `CI` (never sent on the wire; defaults to `[]`). -/
  ci : List Byte
  /-- Public session identifier `sid` (defaults to `[]`). -/
  sid : List Byte
  deriving DecidableEq

/-- On-the-wire CPace message `(Y, AD)` sent by a party (`draft-irtf-cfrg-cpace`, rendered
Section 7). -/
structure CPaceMessage where
  /-- Encoded ephemeral public share `Ya` or `Yb`. -/
  share : List Byte
  /-- Clear-text associated data `ADa` or `ADb`. -/
  ad : List Byte
  deriving DecidableEq

/-- Local state stored by a party after sending its CPace message (`draft-irtf-cfrg-cpace`,
rendered Section 7.2). -/
structure InitState (q : ℕ) where
  /-- Ephemeral secret scalar `ya` or `yb` in `(ZMod q)ˣ`. -/
  scalar : (ZMod q)ˣ
  /-- Transmitted message `(Y, AD)` retained for transcript binding. -/
  msg : CPaceMessage

/-- Output of the CPace responder in initiator–responder mode: derived `ISK` and reply message
`(Yb, ADb)` (`draft-irtf-cfrg-cpace`, rendered Section 7.2). -/
structure RespondOutput where
  /-- Established intermediate session key `ISK`. -/
  isk : List Byte
  /-- Responder's message `(Yb, ADb)` to transmit to the initiator. -/
  msg : CPaceMessage
  deriving DecidableEq

section Protocol

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- `encode` is injective because `decode (encode x) = some x`. -/
theorem encode_injective (p : CPaceParams q G) : Function.Injective p.encode := by
  intro x y h
  exact Option.some.inj (by rw [← p.decode_encode x, ← p.decode_encode y, h])

/-- `G.calculate_generator(H, PRS, CI, sid)` (`draft-irtf-cfrg-cpace`, rendered Sections 6.1 and
8.1): hashes `generatorString p.dsi inp.prs inp.ci inp.sid p.sInBytes` into a group element of `G`.
-/
@[expose] def calcGenerator (p : CPaceParams q G) (inp : CPaceInputs) : G :=
  p.mapToGroup (generatorString p.dsi inp.prs inp.ci inp.sid p.sInBytes)

/-- Group-level ephemeral public share `y • g` before wire encoding. -/
@[expose] def publicShareGroup (p : CPaceParams q G) (inp : CPaceInputs) (y : (ZMod q)ˣ) : G :=
  y • calcGenerator p inp

/-- Wire-encoded ephemeral public share `G.scalar_mult(y, g)` (`draft-irtf-cfrg-cpace`,
rendered Sections 6.1 and 7.2). -/
@[expose] def publicShare (p : CPaceParams q G) (inp : CPaceInputs) (y : (ZMod q)ˣ) : List Byte :=
  p.encode (publicShareGroup p inp y)

/-- `G.scalar_mult_vfy(y, X)` with abort check (`draft-irtf-cfrg-cpace`, rendered Sections 6.1,
7.2, 8.3, and 8.4.3): decodes `peerBytes`, computes `k = y • x`, and returns `none` (modeling
`G.I` / abort) whenever decoding fails, `x = 0`, or `k = 0`; otherwise returns `p.encodeShared k`.
-/
@[expose] def scalarMultVfy [DecidableEq G] (p : CPaceParams q G)
    (y : (ZMod q)ˣ) (peerBytes : List Byte) : Option (List Byte) :=
  match p.decode peerBytes with
  | none => none
  | some x =>
    let k := y • x
    if x = 0 ∨ k = 0 then none else some (p.encodeShared k)

/-- Multiplication by a unit in `(ZMod q)ˣ` vanishes iff the group element is `0`. -/
private theorem units_smul_eq_zero_iff (y : (ZMod q)ˣ) (x : G) : y • x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  simpa only [inv_smul_smul, smul_zero] using congrArg (y⁻¹ • ·) h

/-- `scalarMultVfy` aborts with `none` if and only if `peerBytes` fails to decode or decodes to the
neutral element `0`. -/
@[simp, scoped grind =] theorem scalarMultVfy_eq_none_iff [DecidableEq G] (p : CPaceParams q G)
    (y : (ZMod q)ˣ) (peerBytes : List Byte) :
    scalarMultVfy p y peerBytes = none ↔
      p.decode peerBytes = none ∨ p.decode peerBytes = some 0 := by
  simp only [scalarMultVfy]
  cases hdec : p.decode peerBytes with
  | none => simp
  | some x =>
    simp only [units_smul_eq_zero_iff, or_self, ite_eq_left_iff, reduceCtorEq, imp_false,
      not_not, Option.some.injEq, false_or]

/-- `scalarMultVfy` always aborts on the neutral element encoding `p.encode 0`. -/
@[simp, scoped grind =] theorem scalarMultVfy_encode_zero [DecidableEq G] (p : CPaceParams q G)
    (y : (ZMod q)ˣ) :
    scalarMultVfy p y (p.encode 0) = none := by
  simp [scalarMultVfy_eq_none_iff, p.decode_encode]

/-- On the valid encoding of any nonzero element `x ≠ 0`, `scalarMultVfy` returns
`some (p.encodeShared (y • x))`. -/
theorem scalarMultVfy_encode_of_ne_zero [DecidableEq G] (p : CPaceParams q G) (y : (ZMod q)ˣ)
    {x : G} (hx : x ≠ 0) :
    scalarMultVfy p y (p.encode x) = some (p.encodeShared (y • x)) := by
  have hne : y • x ≠ 0 := fun h => hx ((units_smul_eq_zero_iff y x).mp h)
  simp [scalarMultVfy, p.decode_encode, hx, hne]

/-- First protocol step shared by symmetric and initiator–responder CPace (`draft-irtf-cfrg-cpace`,
rendered Section 7.2): computes `g`, `Y = encode (y • g)`, and stores `(y, ⟨Y, ad⟩)`. -/
@[expose] def initiate (p : CPaceParams q G) (inp : CPaceInputs) (ad : List Byte)
    (y : (ZMod q)ˣ) : InitState q :=
  ⟨y, ⟨publicShare p inp y, ad⟩⟩

/-- Symmetric CPace completion (`draft-irtf-cfrg-cpace`, rendered Sections 6.3 and 7.2): verifies
the peer's share and derives `ISK` using the role-free ordered transcript `transcriptOC`. -/
@[expose] def finishSymmetric [DecidableEq G] (p : CPaceParams q G) (st : InitState q)
    (sid : List Byte) (peer : CPaceMessage) : Option (List Byte) :=
  (scalarMultVfy p st.scalar peer.share).map fun k =>
    p.hashISK (iskInput p.dsi sid k (transcriptOC st.msg.share st.msg.ad peer.share peer.ad))

/-- Initiator–responder CPace responder step (`draft-irtf-cfrg-cpace`, rendered Section 7.2):
computes the responder share `Yb = encode (yb • g)`, verifies `Ya`, and derives `ISK` using
`transcriptIR`. -/
@[expose] def respond [DecidableEq G] (p : CPaceParams q G) (inp : CPaceInputs)
    (peer : CPaceMessage) (adb : List Byte) (yb : (ZMod q)ˣ) : Option RespondOutput :=
  let msgB : CPaceMessage := ⟨publicShare p inp yb, adb⟩
  (scalarMultVfy p yb peer.share).map fun k =>
    ⟨p.hashISK (iskInput p.dsi inp.sid k (transcriptIR peer.share peer.ad msgB.share msgB.ad)),
      msgB⟩

/-- Initiator–responder CPace initiator completion (`draft-irtf-cfrg-cpace`, rendered Section 7.2):
verifies the responder's share `Yb` and derives `ISK` using `transcriptIR`. -/
@[expose] def finish [DecidableEq G] (p : CPaceParams q G) (st : InitState q)
    (sid : List Byte) (peer : CPaceMessage) : Option (List Byte) :=
  (scalarMultVfy p st.scalar peer.share).map fun k =>
    p.hashISK (iskInput p.dsi sid k (transcriptIR st.msg.share st.msg.ad peer.share peer.ad))

/-! ### Neutral-element and invalid-share abort characterizations -/

/-- `respond` aborts with `none` if and only if the initiator's share fails to decode or decodes to
the neutral element `0`. -/
@[simp, scoped grind =] theorem respond_eq_none_iff [DecidableEq G] (p : CPaceParams q G)
    (inp : CPaceInputs) (peer : CPaceMessage) (adb : List Byte) (yb : (ZMod q)ˣ) :
    respond p inp peer adb yb = none ↔
      p.decode peer.share = none ∨ p.decode peer.share = some 0 := by
  simp only [respond, Option.map_eq_none_iff, scalarMultVfy_eq_none_iff]

/-- `finish` aborts with `none` if and only if the responder's share fails to decode or decodes to
the neutral element `0`. -/
@[simp, scoped grind =] theorem finish_eq_none_iff [DecidableEq G] (p : CPaceParams q G)
    (st : InitState q) (sid : List Byte) (peer : CPaceMessage) :
    finish p st sid peer = none ↔
      p.decode peer.share = none ∨ p.decode peer.share = some 0 := by
  simp only [finish, Option.map_eq_none_iff, scalarMultVfy_eq_none_iff]

/-- `finishSymmetric` aborts with `none` if and only if the peer's share fails to decode or decodes
to the neutral element `0`. -/
@[simp, scoped grind =] theorem finishSymmetric_eq_none_iff [DecidableEq G] (p : CPaceParams q G)
    (st : InitState q) (sid : List Byte) (peer : CPaceMessage) :
    finishSymmetric p st sid peer = none ↔
      p.decode peer.share = none ∨ p.decode peer.share = some 0 := by
  simp only [finishSymmetric, Option.map_eq_none_iff, scalarMultVfy_eq_none_iff]

/-! ### Exact honest-run key agreement -/

/-- Commutativity of unit scalar actions: `yb • (ya • g) = (ya * yb) • g`. -/
private theorem units_smul_smul_comm (ya yb : (ZMod q)ˣ) (g : G) :
    yb • (ya • g) = (ya * yb) • g := by
  rw [← mul_smul, mul_comm]

/-- Honest responder output in initiator–responder mode whenever `calcGenerator p inp ≠ 0`. -/
theorem respond_eq_some_of_ne_zero [DecidableEq G] (p : CPaceParams q G) (inp : CPaceInputs)
    (ada adb : List Byte) (ya yb : (ZMod q)ˣ) (hg : calcGenerator p inp ≠ 0) :
    respond p inp (initiate p inp ada ya).msg adb yb =
      some ⟨p.hashISK (iskInput p.dsi inp.sid
          (p.encodeShared ((ya * yb) • calcGenerator p inp))
          (transcriptIR (publicShare p inp ya) ada (publicShare p inp yb) adb)),
        ⟨publicShare p inp yb, adb⟩⟩ := by
  have hya : ya • calcGenerator p inp ≠ 0 :=
    fun h => hg ((units_smul_eq_zero_iff ya _).mp h)
  simp only [respond, initiate, publicShare, publicShareGroup,
    scalarMultVfy_encode_of_ne_zero p yb hya, Option.map_some, units_smul_smul_comm]

/-- Honest initiator output in initiator–responder mode whenever `calcGenerator p inp ≠ 0`. -/
theorem finish_eq_some_of_ne_zero [DecidableEq G] (p : CPaceParams q G) (inp : CPaceInputs)
    (ada adb : List Byte) (ya yb : (ZMod q)ˣ) (hg : calcGenerator p inp ≠ 0) :
    finish p (initiate p inp ada ya) inp.sid ⟨publicShare p inp yb, adb⟩ =
      some (p.hashISK (iskInput p.dsi inp.sid
        (p.encodeShared ((ya * yb) • calcGenerator p inp))
        (transcriptIR (publicShare p inp ya) ada (publicShare p inp yb) adb))) := by
  have hyb : yb • calcGenerator p inp ≠ 0 :=
    fun h => hg ((units_smul_eq_zero_iff yb _).mp h)
  simp only [finish, initiate, publicShare, publicShareGroup,
    scalarMultVfy_encode_of_ne_zero p ya hyb, Option.map_some, ← mul_smul]

/-- **Exact honest-run key agreement (initiator–responder mode, `draft-irtf-cfrg-cpace`,
rendered Section 7.2):** whenever `calcGenerator p inp ≠ 0` and both parties hold matching
`(PRS, CI, sid)`, the responder succeeds with `some out` and the initiator's `finish` returns
`some out.isk`. -/
theorem finish_respond_eq [DecidableEq G] (p : CPaceParams q G) (inp : CPaceInputs)
    (ada adb : List Byte) (ya yb : (ZMod q)ˣ) (hg : calcGenerator p inp ≠ 0) :
    ∃ out : RespondOutput,
      respond p inp (initiate p inp ada ya).msg adb yb = some out ∧
        finish p (initiate p inp ada ya) inp.sid out.msg = some out.isk := by
  refine ⟨_, respond_eq_some_of_ne_zero p inp ada adb ya yb hg, ?_⟩
  exact finish_eq_some_of_ne_zero p inp ada adb ya yb hg

/-- Honest party output in symmetric mode whenever `calcGenerator p inp ≠ 0`. -/
theorem finishSymmetric_eq_some_of_ne_zero [DecidableEq G] (p : CPaceParams q G)
    (inp : CPaceInputs) (ada adb : List Byte) (ya yb : (ZMod q)ˣ)
    (hg : calcGenerator p inp ≠ 0) :
    finishSymmetric p (initiate p inp ada ya) inp.sid (initiate p inp adb yb).msg =
      some (p.hashISK (iskInput p.dsi inp.sid
        (p.encodeShared ((ya * yb) • calcGenerator p inp))
        (transcriptOC (publicShare p inp ya) ada (publicShare p inp yb) adb))) := by
  have hyb : yb • calcGenerator p inp ≠ 0 :=
    fun h => hg ((units_smul_eq_zero_iff yb _).mp h)
  simp only [finishSymmetric, initiate, publicShare, publicShareGroup,
    scalarMultVfy_encode_of_ne_zero p ya hyb, Option.map_some, ← mul_smul]

/-- **Exact honest-run key agreement (symmetric mode, `draft-irtf-cfrg-cpace`, rendered
Section 7.2):** with matching `(PRS, CI, sid)`, both parties always produce identical
`Option (List Byte)` outputs (`some isk` when `calcGenerator p inp ≠ 0` by
`finishSymmetric_eq_some_of_ne_zero`, and `none` when `calcGenerator p inp = 0`), by DH
commutativity and `transcriptOC_comm`. -/
theorem symmetric_key_agreement [DecidableEq G] (p : CPaceParams q G) (inp : CPaceInputs)
    (ada adb : List Byte) (ya yb : (ZMod q)ˣ) :
    finishSymmetric p (initiate p inp ada ya) inp.sid (initiate p inp adb yb).msg =
      finishSymmetric p (initiate p inp adb yb) inp.sid (initiate p inp ada ya).msg := by
  by_cases hg : calcGenerator p inp = 0
  · have hA : (initiate p inp ada ya).msg.share = p.encode 0 := by
      simp [initiate, publicShare, publicShareGroup, hg]
    have hB : (initiate p inp adb yb).msg.share = p.encode 0 := by
      simp [initiate, publicShare, publicShareGroup, hg]
    simp [finishSymmetric, hA, hB]
  · rw [finishSymmetric_eq_some_of_ne_zero p inp ada adb ya yb hg,
      finishSymmetric_eq_some_of_ne_zero p inp adb ada yb ya hg, mul_comm yb ya,
      transcriptOC_comm]

/-! ### PQ-PAKE Appendix B CPace wrapper (`CPaceOQUAKE` Stage 1) -/

/-- Configuration parameters for the CPace wrapper of `draft-vos-cfrg-pqpake.md`, Appendix B:
binds `CI = dst || secretContext`, `sid = publicContext`, structural empty associated data
`ADa = ADb = []`, and transcript hash `th = TH("CPace", public_context, Ya, Yb)`. -/
structure CPaceWrapperParams (q : ℕ) (G : Type*) [AddCommGroup G] [Module (ZMod q) G] where
  /-- Underlying CPace group and hash environment. -/
  cpace : CPaceParams q G
  /-- Configuration domain-separation tag `DST` prepended to `secret_context` in `CI`. -/
  dst : List Byte
  /-- Transcript hash `TH("CPace", public_context, Ya, Yb)` (`draft-vos-cfrg-pqpake.md`,
  Section 5 and Appendix B). -/
  transcriptHash : List Byte → List Byte → List Byte → List Byte

/-- Local initiator state `State(ya, Ya)` returned by `CPace.Init` (`draft-vos-cfrg-pqpake.md`,
Appendix B.1). Omitting associated data from the wrapper state makes `ADa = []` structural across
`cpaceWrapperInit` and `cpaceWrapperFinish`. -/
structure WrapperInitState (q : ℕ) where
  /-- Ephemeral secret scalar `ya` in `(ZMod q)ˣ`. -/
  scalar : (ZMod q)ˣ
  /-- Transmitted initiator public share `Ya`. -/
  ya : List Byte

/-- Output of `CPace.Respond` in `draft-vos-cfrg-pqpake.md`, Appendix B.2. -/
structure WrapperRespondOutput where
  /-- Established CPace intermediate session key `ISK`. -/
  isk : List Byte
  /-- Responder's encoded public share `Yb`. -/
  yb : List Byte
  /-- Transcript hash `th = TH("CPace", public_context, Ya, Yb)`. -/
  th : List Byte
  deriving DecidableEq

/-- Output of `CPace.Finish` in `draft-vos-cfrg-pqpake.md`, Appendix B.3. -/
structure WrapperResult where
  /-- Established CPace intermediate session key `ISK`. -/
  isk : List Byte
  /-- Transcript hash `th = TH("CPace", public_context, Ya, Yb)`. -/
  th : List Byte
  deriving DecidableEq

/-- `CPace.Init(PRS, public_context, secret_context)` (`draft-vos-cfrg-pqpake.md`,
Appendix B.1): sets `CI = dst || secretContext`, `sid = publicContext`, and returns
`State(ya, Ya)` with structural `ADa = []`. -/
@[expose] def cpaceWrapperInit (w : CPaceWrapperParams q G)
    (prs publicContext secretContext : List Byte) (ya : (ZMod q)ˣ) : WrapperInitState q :=
  let st := initiate w.cpace ⟨prs, w.dst ++ secretContext, publicContext⟩ [] ya
  ⟨st.scalar, st.msg.share⟩

/-- `CPace.Respond(PRS, public_context, secret_context, Ya)` (`draft-vos-cfrg-pqpake.md`,
Appendix B.2): runs initiator–responder CPace with `CI = dst || secretContext`,
`sid = publicContext`, and `ADa = ADb = []`, outputting `(ISK, Yb, th)` or aborting with `none`. -/
@[expose] def cpaceWrapperRespond [DecidableEq G] (w : CPaceWrapperParams q G)
    (prs publicContext secretContext ya : List Byte) (yb : (ZMod q)ˣ) :
    Option WrapperRespondOutput :=
  (respond w.cpace ⟨prs, w.dst ++ secretContext, publicContext⟩ ⟨ya, []⟩ [] yb).map fun out =>
    ⟨out.isk, out.msg.share, w.transcriptHash publicContext ya out.msg.share⟩

/-- `CPace.Finish(state, public_context, Yb)` (`draft-vos-cfrg-pqpake.md`, Appendix B.3): finishes
initiator–responder CPace with `sid = publicContext` and structural `ADa = ADb = []`, outputting
`(ISK, th)` or aborting with `none`. -/
@[expose] def cpaceWrapperFinish [DecidableEq G] (w : CPaceWrapperParams q G)
    (st : WrapperInitState q) (publicContext yb : List Byte) : Option WrapperResult :=
  (finish w.cpace ⟨st.scalar, ⟨st.ya, []⟩⟩ publicContext ⟨yb, []⟩).map fun isk =>
    ⟨isk, w.transcriptHash publicContext st.ya yb⟩

/-- **Exact honest-run key and transcript-hash agreement for the PQ-PAKE Appendix B CPace wrapper**
(`draft-vos-cfrg-pqpake.md`, Appendix B.1–B.3): whenever the derived generator is nonzero,
`cpaceWrapperRespond` succeeds with `some out` and `cpaceWrapperFinish` returns
`some ⟨out.isk, out.th⟩`. -/
theorem cpaceWrapper_key_agreement [DecidableEq G] (w : CPaceWrapperParams q G)
    (prs publicContext secretContext : List Byte) (ya yb : (ZMod q)ˣ)
    (hg : calcGenerator w.cpace ⟨prs, w.dst ++ secretContext, publicContext⟩ ≠ 0) :
    ∃ out : WrapperRespondOutput,
      cpaceWrapperRespond w prs publicContext secretContext
          (cpaceWrapperInit w prs publicContext secretContext ya).ya yb = some out ∧
        cpaceWrapperFinish w (cpaceWrapperInit w prs publicContext secretContext ya)
          publicContext out.yb = some ⟨out.isk, out.th⟩ := by
  let inp : CPaceInputs := ⟨prs, w.dst ++ secretContext, publicContext⟩
  refine ⟨⟨w.cpace.hashISK (iskInput w.cpace.dsi publicContext
      (w.cpace.encodeShared ((ya * yb) • calcGenerator w.cpace inp))
      (transcriptIR (publicShare w.cpace inp ya) [] (publicShare w.cpace inp yb) [])),
    publicShare w.cpace inp yb,
    w.transcriptHash publicContext (publicShare w.cpace inp ya)
      (publicShare w.cpace inp yb)⟩, ?_, ?_⟩
  · simp only [cpaceWrapperRespond, cpaceWrapperInit]
    rw [show (⟨(initiate w.cpace inp [] ya).msg.share, []⟩ : CPaceMessage) =
      (initiate w.cpace inp [] ya).msg from rfl,
      respond_eq_some_of_ne_zero w.cpace inp [] [] ya yb hg]
    rfl
  · simp only [cpaceWrapperFinish, cpaceWrapperInit]
    rw [show (⟨(initiate w.cpace inp [] ya).scalar,
        ⟨(initiate w.cpace inp [] ya).msg.share, []⟩⟩ : InitState q) =
      initiate w.cpace inp [] ya from rfl,
      finish_eq_some_of_ne_zero w.cpace inp [] [] ya yb hg]
    rfl

/-! ### Uniform public-share and passive-transcript password hiding -/

/-- Joint distribution of an honest passive CPace transcript `(Ya, Yb)` when initiator and
responder draw independent uniform scalars `ya, yb ← (ZMod q)ˣ`. -/
@[expose] noncomputable def passiveTranscriptLaw [NeZero q] (p : CPaceParams q G)
    (inp : CPaceInputs) : PMF (List Byte × List Byte) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun ya =>
    (PMF.uniformOfFintype (ZMod q)ˣ).map fun yb =>
      (publicShare p inp ya, publicShare p inp yb)

/-- The passive CPace transcript law `(Ya, Yb)` is invariant under swapping the two parties'
shares. -/
theorem passiveTranscriptLaw_swap [NeZero q] (p : CPaceParams q G) (inp : CPaceInputs) :
    (passiveTranscriptLaw p inp).map Prod.swap = passiveTranscriptLaw p inp := by
  simp only [passiveTranscriptLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.swap_prod_mk]
  simp only [PMF.map, Function.comp_def]
  pmf_swap

/-- **Exact public-share uniformity over `G \ {0}` (group level):** in a prime-order group `G`
(`Fact q.Prime`, `Fintype.card G = q`), whenever `calcGenerator p inp ≠ 0`, `ya • g` for uniform
`ya ← (ZMod q)ˣ` is uniformly distributed on `{y : G // y ≠ 0}`, independent of `inp`. -/
theorem publicShareGroup_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (p : CPaceParams q G) {inp : CPaceInputs}
    (hg : calcGenerator p inp ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨calcGenerator p inp, hg⟩⟩
    (PMF.uniformOfFintype (ZMod q)ˣ).map (publicShareGroup p inp) =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).map Subtype.val := by
  intro _
  relabel_uniform
    (Equiv.ofBijective _ (ZMod.units_smul_left_bijective_of_card_eq hcard hg)) with ya

/-- **Exact wire-level public-share uniformity:** in a prime-order group `G`, whenever
`calcGenerator p inp ≠ 0`, CPace's first message `Ya = encode (ya • g)` is distributed as
`encode y` for a uniformly random nonzero group element `y ∈ G \ {0}`. -/
theorem publicShare_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (p : CPaceParams q G) {inp : CPaceInputs}
    (hg : calcGenerator p inp ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨calcGenerator p inp, hg⟩⟩
    (PMF.uniformOfFintype (ZMod q)ˣ).map (publicShare p inp) =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y => p.encode y.val := by
  intro _
  have hcomp : publicShare p inp = p.encode ∘ publicShareGroup p inp := rfl
  rw [hcomp, ← PMF.map_comp, publicShareGroup_uniform_nonzero hcard p hg, PMF.map_comp]
  rfl

/-- **Unconditional first-message password hiding (`draft-vos-cfrg-pqpake.md`, Sections 7 and
11.3):** in a prime-order group `G`, any two input tuples `inp₁, inp₂` (in particular, any two
distinct passwords `PRS₁ ≠ PRS₂`) whose derived generators are nonzero induce identical
distributions on CPace's first message `Ya`. -/
theorem publicShare_distrib_eq_of_ne_zero [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (p : CPaceParams q G) {inp₁ inp₂ : CPaceInputs}
    (hg₁ : calcGenerator p inp₁ ≠ 0) (hg₂ : calcGenerator p inp₂ ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)ˣ).map (publicShare p inp₁) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map (publicShare p inp₂) := by
  classical
  rw [publicShare_uniform_nonzero hcard p hg₁, publicShare_uniform_nonzero hcard p hg₂]

/-- **Exact two-message passive-transcript uniformity:** whenever `calcGenerator p inp ≠ 0`, the
passive transcript `(Ya, Yb)` is distributed as two independent encoded uniform elements of
`G \ {0}`. -/
theorem passiveTranscript_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (p : CPaceParams q G) {inp : CPaceInputs}
    (hg : calcGenerator p inp ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨calcGenerator p inp, hg⟩⟩
    passiveTranscriptLaw p inp =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).bind fun y₁ =>
        (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y₂ =>
          (p.encode y₁.val, p.encode y₂.val) := by
  intro _
  let e : (ZMod q)ˣ ≃ {y : G // y ≠ 0} :=
    Equiv.ofBijective _ (ZMod.units_smul_left_bijective_of_card_eq hcard hg)
  have hinner (ya : (ZMod q)ˣ) :
      ((PMF.uniformOfFintype (ZMod q)ˣ).map fun yb =>
          (publicShare p inp ya, publicShare p inp yb)) =
        (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y₂ =>
          (publicShare p inp ya, p.encode y₂.val) := by
    relabel_uniform e with yb
  simp only [passiveTranscriptLaw, hinner]
  relabel_uniform e with ya

/-- **Unconditional passive-transcript password hiding (`draft-vos-cfrg-pqpake.md`, Sections 7
and 11.3):** any two input tuples `inp₁, inp₂` with nonzero generators induce identical passive
transcript distributions `(Ya, Yb)` — even an unbounded adversary observing both CPace messages
obtains zero statistical information about `(PRS, CI, sid)`. -/
theorem passiveTranscript_distrib_eq_of_ne_zero [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) (p : CPaceParams q G) {inp₁ inp₂ : CPaceInputs}
    (hg₁ : calcGenerator p inp₁ ≠ 0) (hg₂ : calcGenerator p inp₂ ≠ 0) :
    passiveTranscriptLaw p inp₁ = passiveTranscriptLaw p inp₂ := by
  classical
  rw [passiveTranscript_uniform_nonzero hcard p hg₁,
    passiveTranscript_uniform_nonzero hcard p hg₂]

end Protocol

/-! ### Concrete `ZMod 7` protocol boundary witnesses -/

private example :
    let encodeZ7 (x : ZMod 7) : List Byte := [⟨x.val, by have := x.val_lt; omega⟩]
    let encodeSharedZ7 (x : ZMod 7) : List Byte :=
      [⟨min x.val (7 - x.val), by have := x.val_lt; omega⟩]
    let decodeZ7 : List Byte → Option (ZMod 7)
      | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
      | _ => none
    let hdec : ∀ x : ZMod 7, decodeZ7 (encodeZ7 x) = some x := fun x => by
      simp [encodeZ7, decodeZ7, x.val_lt]
    let mapZ7 (bs : List Byte) : ZMod 7 :=
      ((bs.foldl (fun acc b => (acc * 3 + b.val) % 7) 1 : ℕ) : ZMod 7)
    let p : CPaceParams 7 (ZMod 7) :=
      { dsi := asciiBytes "CP7"
        sInBytes := 16
        mapToGroup := mapZ7
        encode := encodeZ7
        encodeShared := encodeSharedZ7
        decode := decodeZ7
        decode_encode := hdec
        hashISK := id }
    let inp1 : CPaceInputs := ⟨asciiBytes "pw1", asciiBytes "ci", asciiBytes "sid"⟩
    let inp2 : CPaceInputs := ⟨asciiBytes "pw2", asciiBytes "ci", asciiBytes "sid"⟩
    let ya : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    let yb : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    let stA := initiate p inp1 (asciiBytes "ADa") ya
    let stB := initiate p inp1 (asciiBytes "ADb") yb
    let w : CPaceWrapperParams 7 (ZMod 7) :=
      { cpace := p
        dst := asciiBytes "c"
        transcriptHash := fun pub a b => lvCat [pub, a, b] }
    (calcGenerator p inp1 ≠ 0 ∧ calcGenerator p inp2 ≠ 0 ∧
      calcGenerator p inp1 ≠ calcGenerator p inp2) ∧
    (∃ out, respond p inp1 stA.msg (asciiBytes "ADb") yb = some out ∧
      finish p stA inp1.sid out.msg = some out.isk) ∧
    (∃ wOut, cpaceWrapperRespond w (asciiBytes "pw1") (asciiBytes "sid") (asciiBytes "i")
        (cpaceWrapperInit w (asciiBytes "pw1") (asciiBytes "sid") (asciiBytes "i") ya).ya
        yb = some wOut ∧
      cpaceWrapperFinish w
        (cpaceWrapperInit w (asciiBytes "pw1") (asciiBytes "sid") (asciiBytes "i") ya)
        (asciiBytes "sid") wOut.yb = some ⟨wOut.isk, wOut.th⟩) ∧
    (finishSymmetric p stA inp1.sid stB.msg = finishSymmetric p stB inp1.sid stA.msg ∧
      (finishSymmetric p stA inp1.sid stB.msg).isSome = true) ∧
    (respond p inp1 ⟨p.encode 0, []⟩ [] yb = none ∧
      finish p stA inp1.sid ⟨p.encode 0, []⟩ = none ∧
      finish p stA inp1.sid ⟨[0x07], []⟩ = none ∧
      finishSymmetric p stA inp1.sid ⟨[], []⟩ = none) ∧
    (iskInput p.dsi inp1.sid (p.encodeShared ((ya * yb) • calcGenerator p inp1))
        (transcriptIR stA.msg.share (asciiBytes "ADa") stB.msg.share (asciiBytes "ADb")) ≠
      iskInput p.dsi inp1.sid (p.encodeShared ((ya * yb) • calcGenerator p inp1))
        (transcriptIR stA.msg.share (asciiBytes "ADx") stB.msg.share (asciiBytes "ADb"))) ∧
    (passiveTranscriptLaw p inp1 = passiveTranscriptLaw p inp2) := by
  intro encodeZ7 encodeSharedZ7 decodeZ7 hdec mapZ7 p inp1 inp2 ya yb stA stB w
  have hg1 : calcGenerator p inp1 ≠ 0 := by
    dsimp only [calcGenerator, p, mapZ7, inp1]
    decide
  have hg2 : calcGenerator p inp2 ≠ 0 := by
    dsimp only [calcGenerator, p, mapZ7, inp2]
    decide
  have hgne : calcGenerator p inp1 ≠ calcGenerator p inp2 := by
    dsimp only [calcGenerator, p, mapZ7, inp1, inp2]
    decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨⟨hg1, hg2, hgne⟩, finish_respond_eq p inp1 _ _ ya yb hg1,
    cpaceWrapper_key_agreement w (asciiBytes "pw1") (asciiBytes "sid") (asciiBytes "i") ya yb hg1,
    ⟨symmetric_key_agreement p inp1 _ _ ya yb, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_,
    passiveTranscript_distrib_eq_of_ne_zero (ZMod.card 7) p hg1 hg2⟩
  · rw [finishSymmetric_eq_some_of_ne_zero p inp1 _ _ ya yb hg1]
    rfl
  · simp [respond_eq_none_iff, p.decode_encode]
  · simp [finish_eq_none_iff, p.decode_encode]
  · simp [finish_eq_none_iff, p, decodeZ7]
  · simp [finishSymmetric_eq_none_iff, p, decodeZ7]
  · intro h
    have hbad := (transcriptIR_injective (iskInput_injective h).2.2.2).2.1
    revert hbad
    decide

end Cslib.Crypto.Protocols.PAKE.CPace
