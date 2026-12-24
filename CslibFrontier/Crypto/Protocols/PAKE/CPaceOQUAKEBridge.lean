/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PAKE.CPace.Spec
public import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Spec
public import CslibFrontier.Crypto.Protocols.PAKE.SequentialCombiner
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Appendix B CPace Bridge to `CPaceOQUAKE`, `CPaceOQUAKE+`, and `SequentialCombiner`

Closes the open Stage-1 instantiation and §9 configuration-binding gap left by
`CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Spec` (`#18075`), instantiating the generic §7/§8.3
`PQPAKE.SymmetricPAKEInterface` with the CFRG CPace Appendix B wrapper
(`CslibFrontier.Crypto.Protocols.PAKE.CPace.Spec`) and bridging prime-order CPace directly into
`CslibFrontier.Crypto.Protocols.PAKE.SequentialCombiner` per the CFRG PQ-PAKE draft
(`chris-wood/draft-pqpake`, `draft-vos-cfrg-pqpake.md`, commit
`b07674277361f96b5be278a5f7de30f053f5d5e4`, §§5, 7, 8.3, 9, 11.1–11.3, and Appendix B) and the
CFRG CPace draft (`cfrg/draft-irtf-cfrg-cpace`, commit
`8fb4056e1b9201927d9f651b9970d9d5660c7892`, rendered §§6–9):

1. **Draft §9 structural binding & `SymmetricPAKEInterface` instantiation
   (`cpaceWrapperParams`, `cpaceSymmetricPAKE`, `CPaceOquakeBridgeParams`,
   `CPaceOquakePlusBridgeParams`, `cpaceOquakeConfig`, `cpaceOquakePlusConfig`):**
   Constructs the concrete Appendix B Stage-1 `SymmetricPAKEInterface` whose channel identifier
   `CI = dst ++ secret_context`, Stage-1 transcript hash `TH("CPace", public_context, Ya, Yb)`,
   Stage-2 `OquakeConfig`, and (for `CPaceOQUAKE+`) `PCConfig` share a single outermost `dst`
   and `PAKE-KDF` definitionally (`rfl`).
2. **Stage-1 agreement, exact abort propagation, and constructive end-to-end correctness:**
   Proves exact abort characterizations for `cpaceSymmetricPAKE`
   (`cpaceSymmetricPAKE_respond_eq_none_iff`, `cpaceSymmetricPAKE_finish_eq_none_iff`),
   end-to-end neutral/invalid share abort propagation into `CPaceOQUAKE`
   (`bridgedCPaceOquake_respond_abort`, `bridgedCPaceOquake_initiatorFinish_abort`), Stage-1
   honest-run existence and agreement (`cpaceSymmetricPAKE_honest_agreement`), and constructive
   end-to-end honest-run existence and agreement for concrete 3-message `CPaceOQUAKE`
   (`bridgedCPaceOquake_honest_correctness`) and 5-message `CPaceOQUAKE+`
   (`bridgedCPaceOquakePlus_honest_correctness`) without assuming transition success as a premise.
3. **Draft §9 domain separation and cross-stage disjointness:**
   Proves `cpaceOquake_ci_domain_separation` (for equal-length outermost `DST`s such as §9's
   32-byte tags), `cpaceOquake_th_domain_separation` (unconditional joint `(dst, fields)`
   injectivity of `PQPAKE.transcriptHash` KDF inputs for any fixed label), and
   `cpaceOquake_th_cross_stage_separation` (unconditional pairwise disjointness of Stage-1
   `"CPace"` (3 fields), Stage-2 `"OQUAKE"` (6 fields), and `"PC"` (4 fields) `KDF.Extract` salts
   and `frameFields` IKM byte strings, even for variable-length `DST`s), paired with concrete
   `ZMod 7` witnesses checking positive separation, Stage-1 key/transcript collisions when
   outermost `DST` binding is omitted, and unframed variable-length `DST` collisions in `CI`.
4. **Prime-order `SequentialCombiner` bridge (`CPaceStage1Transcript`, `cpaceStage1`):**
   Instantiates `SequentialCombiner.StagePAKE` with prime-order Appendix B CPace over exact
   `FixedBytes nISK` keys (`|K₁| = 256 ^ nISK`), exposes its full execution law
   (`cpaceStage1_eval_execute`), proves honest correctness (`cpaceStage1_correct`),
   agreement with `cpaceSymmetricPAKE` (`cpaceStage1_matches_cpaceSymmetricPAKE`), exact passive
   transcript law (`cpaceStage1_transcriptLaw_eq`), and unconditional password hiding
   (`cpaceStage1_isUnconditionallyPasswordHiding`, lifted from
   `CPace.publicShare_distrib_eq_of_ne_zero`), then instantiates
   `SequentialCombiner`'s passive transcript password-hiding bound
   (`cpaceStage1_seqCombine_passwordHiding`, discharging Stage-1 password hiding unconditionally)
   with explicit `2 * (q / 256 ^ nISK)` query loss.

## Scope

This module closes the deterministic Appendix B / §9 configuration-binding gap and the passive
single-session classical-ROM `SequentialCombiner` instantiation over prime-order additive CPace
groups (`Fact q.Prime`, `Fintype.card G = q`, nonzero derived generators on the password domain,
and uniform unit scalars in `(ZMod q)ˣ`). Active sessions, multi-session UC realizations against
`fpake`/`fapake`, computational sCDH/sSDH reductions for CPace, and QROM bounds remain open under
`#18075`.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceWrapperParams`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceSymmetricPAKE`: Draft §9 / Appendix B
  CPace wrapper and concrete Stage-1 `SymmetricPAKEInterface`.
* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.CPaceOquakeBridgeParams`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.CPaceOquakeBridgeParams.FramingBounds`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceOquakeConfig`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.CPaceOquakePlusBridgeParams`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.CPaceOquakePlusBridgeParams.FramingBounds`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceOquakePlusConfig`: structurally §9-bound
  `CPaceOQUAKE` and `CPaceOQUAKE+` configuration bundles.
* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.CPaceStage1Transcript`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1`: prime-order Appendix B CPace
  instantiation of `SequentialCombiner.StagePAKE`.

## Main results

* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceSymmetricPAKE_respond_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceSymmetricPAKE_finish_eq_none_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.bridgedCPaceOquake_respond_abort`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.bridgedCPaceOquake_initiatorFinish_abort`:
  exact Stage-1 abort boundaries and propagation into `CPaceOQUAKE`.
* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceSymmetricPAKE_honest_agreement`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.bridgedCPaceOquake_honest_correctness`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.bridgedCPaceOquakePlus_honest_correctness`:
  constructive end-to-end honest-run correctness for Stage-1 CPace, `CPaceOQUAKE`, and
  `CPaceOQUAKE+`.
* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceOquake_ci_domain_separation`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceOquake_th_domain_separation`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceOquake_th_cross_stage_separation`: Draft §9
  `CI`/`TH` domain separation and cross-stage disjointness.
* `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1_eval_execute`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1_correct`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1_matches_cpaceSymmetricPAKE`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1_transcriptLaw_eq`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1_isUnconditionallyPasswordHiding`,
  `Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge.cpaceStage1_seqCombine_passwordHiding`:
  prime-order `SequentialCombiner` execution law, correctness, unconditional Stage-1 password
  hiding, and bridged passive combiner password-hiding bound.

## References

* J. Vos, S. Jarecki, and C. A. Wood, *Hybrid Post-Quantum Password Authenticated Key Exchange*,
  IRTF CFRG draft `draft-vos-cfrg-pqpake.md` (`chris-wood/draft-pqpake`, commit
  `b07674277361f96b5be278a5f7de30f053f5d5e4`), Sections 5, 7, 8.3, 9, 11.1–11.3, and Appendix B.
* M. Abdalla, B. Haase, and J. Hesse, *CPace, a balanced composable PAKE*,
  `cfrg/draft-irtf-cfrg-cpace` (commit `8fb4056e1b9201927d9f651b9970d9d5660c7892`), rendered
  Sections 6–9.
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PAKE.PQPAKE Cslib.Probability
open scoped NNReal

/-! ### 1. Draft §9 Appendix B CPace wrapper and `SymmetricPAKEInterface` instantiation -/

section Stage1Bridge

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Appendix B CPace wrapper parameters bound structurally to the outermost `DST` and `PAKE-KDF`
(`draft-vos-cfrg-pqpake.md`, §9 and Appendix B): sets `CI = dst ++ secret_context` and defines
the wrapper transcript hash from `PQPAKE.transcriptHash kdf dst "CPace"`. When any field exceeds
`65535` bytes, `cpaceSymmetricPAKE` aborts explicitly with `none` rather than returning the
empty fallback list. -/
@[expose] def cpaceWrapperParams (cpace : CPace.CPaceParams q G) (kdf : KDFSpec)
    (dst : List Byte) : CPace.CPaceWrapperParams q G where
  cpace := cpace
  dst := dst
  transcriptHash pubCtx ya yb := (transcriptHash kdf dst "CPace" [pubCtx, ya, yb]).getD []

private theorem cpaceWrapperRespond_eq_some_of_ne_zero [DecidableEq G]
    (w : CPace.CPaceWrapperParams q G) (prsC prsS pubCtx secCtx : List Byte)
    (ya yb : (ZMod q)ˣ)
    (hgC : CPace.calcGenerator w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ≠ 0) :
    CPace.cpaceWrapperRespond w prsS pubCtx secCtx
        (CPace.cpaceWrapperInit w prsC pubCtx secCtx ya).ya yb =
      some ⟨w.cpace.hashISK (CPace.iskInput w.cpace.dsi pubCtx
          (w.cpace.encodeShared (yb • (ya • CPace.calcGenerator w.cpace
            ⟨prsC, w.dst ++ secCtx, pubCtx⟩)))
          (CPace.transcriptIR
            (CPace.publicShare w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ya) []
            (CPace.publicShare w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ yb) [])),
        CPace.publicShare w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ yb,
        w.transcriptHash pubCtx
          (CPace.publicShare w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ya)
          (CPace.publicShare w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ yb)⟩ := by
  have hya : ya • CPace.calcGenerator w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ≠ 0 :=
    (smul_ne_zero_iff_ne ya).mpr hgC
  simp only [CPace.cpaceWrapperRespond, CPace.cpaceWrapperInit, CPace.respond, CPace.initiate,
    CPace.publicShare, CPace.publicShareGroup,
    CPace.scalarMultVfy_encode_of_ne_zero w.cpace yb hya, Option.map_some]

private theorem cpaceWrapperFinish_eq_some_of_ne_zero [DecidableEq G]
    (w : CPace.CPaceWrapperParams q G) (prsC prsS pubCtx secCtx : List Byte)
    (ya yb : (ZMod q)ˣ)
    (hgS : CPace.calcGenerator w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ ≠ 0) :
    CPace.cpaceWrapperFinish w (CPace.cpaceWrapperInit w prsC pubCtx secCtx ya) pubCtx
        (CPace.publicShare w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ yb) =
      some ⟨w.cpace.hashISK (CPace.iskInput w.cpace.dsi pubCtx
          (w.cpace.encodeShared (ya • (yb • CPace.calcGenerator w.cpace
            ⟨prsS, w.dst ++ secCtx, pubCtx⟩)))
          (CPace.transcriptIR
            (CPace.publicShare w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ya) []
            (CPace.publicShare w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ yb) [])),
        w.transcriptHash pubCtx
          (CPace.publicShare w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ya)
          (CPace.publicShare w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ yb)⟩ := by
  have hyb : yb • CPace.calcGenerator w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ ≠ 0 :=
    (smul_ne_zero_iff_ne yb).mpr hgS
  simp only [CPace.cpaceWrapperFinish, CPace.cpaceWrapperInit, CPace.finish, CPace.initiate,
    CPace.publicShare, CPace.publicShareGroup,
    CPace.scalarMultVfy_encode_of_ne_zero w.cpace ya hyb, Option.map_some]

/-- Concrete Stage-1 `SymmetricPAKEInterface` instantiated by the Appendix B CPace wrapper
(`draft-vos-cfrg-pqpake.md`, §7, §9, and Appendix B.1–B.3). Binds Stage-1 CPace's channel
identifier `CI = dst ++ secret_context` to the outermost `DST` and its transcript hash
`TH("CPace", public_context, Ya, Yb)` to the outermost `DST` and `PAKE-KDF`, returning `none` on
invalid/neutral CPace shares or `≥ 65536`-byte `TH` framing overflow. -/
@[expose] def cpaceSymmetricPAKE [DecidableEq G] (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK) (kdf : KDFSpec) (dst : List Byte) :
    SymmetricPAKEInterface where
  InitState := CPace.WrapperInitState q
  InitRand := (ZMod q)ˣ
  RespRand := (ZMod q)ˣ
  nTh := kdf.nx
  nKey := nISK
  init prs pubCtx secCtx ya :=
    let st := CPace.cpaceWrapperInit (cpaceWrapperParams cpace kdf dst) prs pubCtx
      (secCtx.getD []) ya
    (st, st.ya)
  respond prs pubCtx secCtx ya yb := do
    let wOut ← CPace.cpaceWrapperRespond (cpaceWrapperParams cpace kdf dst) prs pubCtx
      (secCtx.getD []) ya yb
    let th ← transcriptHash kdf dst "CPace" [pubCtx, ya, wOut.yb]
    some { key := wOut.isk, msg := wOut.yb, th }
  finish st pubCtx yb := do
    let res ← CPace.cpaceWrapperFinish (cpaceWrapperParams cpace kdf dst) st pubCtx yb
    let th ← transcriptHash kdf dst "CPace" [pubCtx, st.ya, yb]
    some { key := res.isk, th }
  respond_lengths prs pubCtx secCtx ya yb out h := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨wOut, hwOut, th, hth, rfl⟩ := h
    simp only [CPace.cpaceWrapperRespond, CPace.respond, Option.map_eq_some_iff] at hwOut
    obtain ⟨rOut, ⟨k, _, rfl⟩, rfl⟩ := hwOut
    exact ⟨hashISK_length _, transcriptHash_length hth⟩
  honestCorrectness prs pubCtx secCtx ya yb out h := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨wOut, hwOut, th, hth, rfl⟩ := h
    let w := cpaceWrapperParams cpace kdf dst
    have hg : CPace.calcGenerator cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0 := by
      intro hg0
      have hshare0 : (CPace.cpaceWrapperInit w prs pubCtx (secCtx.getD []) ya).ya =
          cpace.encode 0 := by
        simp [w, cpaceWrapperParams, CPace.cpaceWrapperInit, CPace.initiate, CPace.publicShare,
          CPace.publicShareGroup, hg0]
      have hnone : CPace.respond cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩
          ⟨cpace.encode 0, []⟩ [] yb = none :=
        (CPace.respond_eq_none_iff cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩
          ⟨cpace.encode 0, []⟩ [] yb).mpr (.inr (cpace.decode_encode 0))
      change (CPace.respond cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩
        ⟨(CPace.cpaceWrapperInit w prs pubCtx (secCtx.getD []) ya).ya, []⟩ [] yb).map _ =
        some wOut at hwOut
      rw [hshare0, hnone] at hwOut
      cases hwOut
    obtain ⟨wOut', hresp', hfin'⟩ :=
      CPace.cpaceWrapper_key_agreement w prs pubCtx (secCtx.getD []) ya yb hg
    have hwEq : wOut' = wOut := Option.some.inj (hresp'.symm.trans hwOut)
    subst hwEq
    simp only [Option.bind_eq_bind]
    rw [hfin', Option.bind_some, hth, Option.bind_some]

/-- Exact abort characterization for `cpaceSymmetricPAKE.respond`: fails with `none` if and only if
the initiator share fails to decode, decodes to the neutral element `0`, or any Stage-1 `TH` field
(`public_context`, `Ya`, `Yb`) has length `≥ 65536`. -/
@[simp, scoped grind =] theorem cpaceSymmetricPAKE_respond_eq_none_iff [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK) (kdf : KDFSpec)
    (dst prs pubCtx : List Byte) (secCtx : Option (List Byte)) (ya : List Byte) (yb : (ZMod q)ˣ) :
    (cpaceSymmetricPAKE cpace nISK hashISK_length kdf dst).respond prs pubCtx secCtx ya yb = none ↔
      cpace.decode ya = none ∨ cpace.decode ya = some 0 ∨
        65536 ≤ pubCtx.length ∨ 65536 ≤ ya.length ∨
        65536 ≤ (CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb).length := by
  simp only [cpaceSymmetricPAKE, CPace.cpaceWrapperRespond, cpaceWrapperParams, Option.bind_eq_bind]
  cases hr : CPace.respond cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ⟨ya, []⟩ [] yb with
  | none =>
    have hbad := (CPace.respond_eq_none_iff cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩
      ⟨ya, []⟩ [] yb).mp hr
    simp only [Option.map_none, Option.bind_none, true_iff]
    exact hbad.elim Or.inl (Or.inr ∘ Or.inl)
  | some rOut =>
    have hok : ¬ (cpace.decode ya = none ∨ cpace.decode ya = some 0) := by
      rw [← CPace.respond_eq_none_iff cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ⟨ya, []⟩ [] yb, hr]
      simp
    have hmsg : rOut.msg.share =
        CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb := by
      simp only [CPace.respond, Option.map_eq_some_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      rfl
    simp only [Option.map_some, Option.bind_some, hmsg]
    have hthEq : transcriptHash kdf dst "CPace"
        [pubCtx, ya, CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb] = none ↔
        65536 ≤ pubCtx.length ∨ 65536 ≤ ya.length ∨
          65536 ≤ (CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb).length := by
      rw [← Option.not_isSome_iff_eq_none, transcriptHash_isSome_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        not_and_or, Nat.not_lt]
    cases hth : transcriptHash kdf dst "CPace"
        [pubCtx, ya, CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb] with
    | none =>
      simp only [Option.bind_none, true_iff]
      exact .inr (.inr (hthEq.mp hth))
    | some th =>
      have hnot := hthEq.not.mp (by rw [hth]; simp)
      simp only [Option.bind_some, reduceCtorEq, false_iff]
      tauto

/-- Exact abort characterization for `cpaceSymmetricPAKE.finish`: fails with `none` if and only if
the responder share fails to decode, decodes to the neutral element `0`, or any Stage-1 `TH` field
(`public_context`, `Ya`, `Yb`) has length `≥ 65536`. -/
@[simp, scoped grind =] theorem cpaceSymmetricPAKE_finish_eq_none_iff [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK) (kdf : KDFSpec)
    (dst : List Byte) (st : CPace.WrapperInitState q) (pubCtx yb : List Byte) :
    (cpaceSymmetricPAKE cpace nISK hashISK_length kdf dst).finish st pubCtx yb = none ↔
      cpace.decode yb = none ∨ cpace.decode yb = some 0 ∨
        65536 ≤ pubCtx.length ∨ 65536 ≤ st.ya.length ∨ 65536 ≤ yb.length := by
  simp only [cpaceSymmetricPAKE, CPace.cpaceWrapperFinish, cpaceWrapperParams, Option.bind_eq_bind]
  cases hf : CPace.finish cpace ⟨st.scalar, ⟨st.ya, []⟩⟩ pubCtx ⟨yb, []⟩ with
  | none =>
    have hbad := (CPace.finish_eq_none_iff cpace ⟨st.scalar, ⟨st.ya, []⟩⟩ pubCtx ⟨yb, []⟩).mp hf
    simp only [Option.map_none, Option.bind_none, true_iff]
    exact hbad.elim Or.inl (Or.inr ∘ Or.inl)
  | some isk =>
    have hok : ¬ (cpace.decode yb = none ∨ cpace.decode yb = some 0) := by
      rw [← CPace.finish_eq_none_iff cpace ⟨st.scalar, ⟨st.ya, []⟩⟩ pubCtx ⟨yb, []⟩, hf]
      simp
    simp only [Option.map_some, Option.bind_some]
    have hthEq : transcriptHash kdf dst "CPace" [pubCtx, st.ya, yb] = none ↔
        65536 ≤ pubCtx.length ∨ 65536 ≤ st.ya.length ∨ 65536 ≤ yb.length := by
      rw [← Option.not_isSome_iff_eq_none, transcriptHash_isSome_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        not_and_or, Nat.not_lt]
    cases hth : transcriptHash kdf dst "CPace" [pubCtx, st.ya, yb] with
    | none =>
      simp only [Option.bind_none, true_iff]
      exact .inr (.inr (hthEq.mp hth))
    | some th =>
      have hnot := hthEq.not.mp (by rw [hth]; simp)
      simp only [Option.bind_some, reduceCtorEq, false_iff]
      tauto

/-- **Stage-1 honest-run existence and agreement for `cpaceSymmetricPAKE`**
(`draft-vos-cfrg-pqpake.md`, Appendix B.1–B.3): whenever the derived CPace generator is nonzero
and `public_context`, `Ya`, and `Yb` fit under 2-byte `lv_encode` (`< 65536` bytes), Stage-1
`respond` succeeds with `some out`, `finish` agrees identically on `(out.key, out.th)`, and
`out.th` equals `PQPAKE.transcriptHash kdf dst "CPace" [pubCtx, Ya, Yb]`. -/
theorem cpaceSymmetricPAKE_honest_agreement [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK) (kdf : KDFSpec)
    (dst prs pubCtx : List Byte) (secCtx : Option (List Byte)) (ya yb : (ZMod q)ˣ)
    (hg : CPace.calcGenerator cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0)
    (hpub : pubCtx.length < 65536)
    (hya : (CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ya).length < 65536)
    (hyb : (CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb).length < 65536) :
    let s1 := cpaceSymmetricPAKE cpace nISK hashISK_length kdf dst
    ∃ out : Stage1RespOutput,
      s1.respond prs pubCtx secCtx (s1.init prs pubCtx secCtx ya).2 yb = some out ∧
      s1.finish (s1.init prs pubCtx secCtx ya).1 pubCtx out.msg =
        some { key := out.key, th := out.th } ∧
      transcriptHash kdf dst "CPace" [pubCtx, (s1.init prs pubCtx secCtx ya).2, out.msg] =
        some out.th := by
  intro s1
  have hwResp := cpaceWrapperRespond_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst)
    prs prs pubCtx (secCtx.getD []) ya yb hg
  have hthSome : (transcriptHash kdf dst "CPace"
      [pubCtx, CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ya,
        CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb]).isSome := by
    rw [transcriptHash_isSome_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hpub, hya, hyb⟩
  obtain ⟨th, hth⟩ := Option.isSome_iff_exists.mp hthSome
  have hresp : s1.respond prs pubCtx secCtx (s1.init prs pubCtx secCtx ya).2 yb =
      some { key := cpace.hashISK (CPace.iskInput cpace.dsi pubCtx
               (cpace.encodeShared (yb • (ya • CPace.calcGenerator cpace
                 ⟨prs, dst ++ secCtx.getD [], pubCtx⟩)))
               (CPace.transcriptIR
                 (CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ya) []
                 (CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb) [])),
             msg := CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb,
             th } := by
    simp only [s1, cpaceSymmetricPAKE, Option.bind_eq_bind]
    rw [hwResp, Option.bind_some]
    change (transcriptHash kdf dst "CPace"
      [pubCtx, CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ ya,
        CPace.publicShare cpace ⟨prs, dst ++ secCtx.getD [], pubCtx⟩ yb]).bind _ = _
    rw [hth, Option.bind_some]
    rfl
  exact ⟨_, hresp, s1.honestCorrectness prs pubCtx secCtx ya yb _ hresp, hth⟩

/-! ### 2. Structurally §9-bound `CPaceOQUAKE` and `CPaceOQUAKE+` configurations -/

/-- Concrete Draft §9 configuration bundle for `CPaceOQUAKE` combining an Appendix B prime-order
CPace Stage 1 with an `OQUAKE` Stage 2 (`draft-vos-cfrg-pqpake.md`, §7, §9, and Appendix B).
Shares a single outermost `dst` and `kdf` (`PAKE-KDF`) structurally across Stage-1 `CI`, Stage-1
`TH`, Stage-2 `OQUAKE`, and §7 key derivation. -/
structure CPaceOquakeBridgeParams (q : ℕ) (G : Type*) [AddCommGroup G] [Module (ZMod q) G] where
  /-- Prime-order CPace group and hash environment (Stage 1). -/
  cpace : CPace.CPaceParams q G
  /-- Fixed byte length of `cpace.hashISK` (Stage-1 intermediate session key `ISK`). -/
  nISK : ℕ
  /-- Every `cpace.hashISK` output has byte length `nISK`. -/
  hashISK_length : ∀ x, (cpace.hashISK x).length = nISK
  /-- Splittable binary UPK-ANO-KEM (`BUA-sKEM`, Stage 2). -/
  bua : BUASkemSpec
  /-- Shared `PAKE-KDF` used by Stage-1 `TH("CPace", ...)`, Stage-2 `OQUAKE`, and §7 key
  derivation (§9). -/
  kdf : KDFSpec
  /-- Single outermost domain separation tag `DST` bound structurally across Stage 1 and Stage 2
  (§9; 32 bytes in registered §9 configurations). -/
  dst : List Byte
  /-- Feistel randomness length `Nr` in bytes (recommended `64`, §9.1). -/
  nR : ℕ := 64
  /-- Key-confirmation tag length `Nkc` in bytes (recommended `32`, §9.1). -/
  nKc : ℕ := 32
  /-- Session key length `Nkey` in bytes (recommended `32`, §9.1). -/
  nKey : ℕ := 32

/-- Exact 2-byte `lv_encode` / `EncodePublicContext` framing-length bounds on the protocol
parameters of `CPaceOquakeBridgeParams` ensuring no framing overflow during honest `CPaceOQUAKE`
execution. -/
structure CPaceOquakeBridgeParams.FramingBounds (p : CPaceOquakeBridgeParams q G) : Prop where
  /-- Stage-1 intermediate session key fits under 2-byte `lv_encode`. -/
  nISK_lt : p.nISK < 65536
  /-- `EncodePublicContext(sid = th1)` (`8 + KDF.Nx` bytes) fits under 2-byte `lv_encode`. -/
  pubCtx2_lt : 8 + p.kdf.nx < 65536
  /-- Feistel randomness `Nr` fits under 2-byte `lv_encode`. -/
  nR_lt : p.nR < 65536
  /-- Split public-key half `Nt` fits under 2-byte `lv_encode`. -/
  nUt_lt : p.bua.nUt < 65536
  /-- Public seed `Nrho` fits under 2-byte `lv_encode`. -/
  nRho_lt : p.bua.nRho < 65536
  /-- BUA-sKEM ciphertext `Nct` fits under 2-byte `lv_encode`. -/
  nCt_lt : p.bua.nCt < 65536
  /-- Key-confirmation tag `Nkc` fits under 2-byte `lv_encode`. -/
  nKc_lt : p.nKc < 65536

/-- Stage-2 `OquakeConfig` projected from `CPaceOquakeBridgeParams`, sharing `dst` and `kdf`
definitionally with Stage-1 CPace (§9). -/
@[expose] def CPaceOquakeBridgeParams.oquakeConfig (p : CPaceOquakeBridgeParams q G) :
    OquakeConfig where
  bua := p.bua
  kdf := p.kdf
  dst := p.dst
  nR := p.nR
  nKc := p.nKc
  nKey := p.nKey

/-- Concrete `CPaceOquakeConfig` instantiating Stage 1 with Appendix B CPace bound structurally to
`p.dst` and `p.kdf` (`draft-vos-cfrg-pqpake.md`, §7, §9, and Appendix B). -/
@[expose] def cpaceOquakeConfig [DecidableEq G] (p : CPaceOquakeBridgeParams q G) :
    CPaceOquakeConfig where
  stage1 := cpaceSymmetricPAKE p.cpace p.nISK p.hashISK_length p.kdf p.dst
  oquake := p.oquakeConfig

/-- Concrete Draft §9 configuration bundle for 5-message `CPaceOQUAKE+` extending
`CPaceOquakeBridgeParams` with password-confirmation (`PC`) parameters (§8.3, §9.1, §9.5).
Enforces a single outermost `dst` and shared `nKc`/`nKey` definitionally across Stage-1 CPace,
Stage-2 `OQUAKE`, and `PC`, while allowing `pcKdf` (`PC-KDF`) to differ from `kdf` (`PAKE-KDF`). -/
structure CPaceOquakePlusBridgeParams (q : ℕ) (G : Type*) [AddCommGroup G]
    [Module (ZMod q) G] extends CPaceOquakeBridgeParams q G where
  /-- Password-confirmation KEM (`KEM`, §8.1 / §9.5). -/
  kem : KEMSpec
  /-- Password-confirmation KDF (`PC-KDF`, may differ from `PAKE-KDF`, §9.1 / §9.5). -/
  pcKdf : KDFSpec
  /-- Password-confirmation KSF (`PC-KSF`, §8.1 / §9.5). -/
  pcKsf : KSFSpec
  /-- First verifier component length `Nv` in bytes (recommended `32`, §9.1). -/
  nV : ℕ := 32

/-- Exact 2-byte `lv_encode` / `EncodePublicContext` framing-length bounds for honest
`CPaceOQUAKE+` execution. -/
structure CPaceOquakePlusBridgeParams.FramingBounds (p : CPaceOquakePlusBridgeParams q G) :
    Prop extends p.toCPaceOquakeBridgeParams.FramingBounds where
  /-- Verifier prefix `Nv` fits under 2-byte `lv_encode`. -/
  nV_lt : p.nV < 65536
  /-- OTP-encrypted KEM ciphertext plus 32-byte `kem_blind` fits under 2-byte `lv_encode`. -/
  encCt_lt : p.kem.nCt + 32 < 65536

/-- Password-confirmation `PCConfig` projected from `CPaceOquakePlusBridgeParams`, sharing `dst`,
`nKc`, and `nKey` definitionally with Stage-1 CPace and Stage-2 `OQUAKE` (§9). -/
@[expose] def CPaceOquakePlusBridgeParams.pcConfig (p : CPaceOquakePlusBridgeParams q G) :
    PCConfig where
  kem := p.kem
  kdf := p.pcKdf
  ksf := p.pcKsf
  dst := p.dst
  nV := p.nV
  nKc := p.nKc
  nKey := p.nKey

/-- Concrete `CPaceOquakePlusConfig` instantiating Stage 1 with Appendix B CPace bound structurally
to `p.dst` and `p.kdf`, and binding `PC` to the same `p.dst`, `p.nKc`, and `p.nKey`
(`draft-vos-cfrg-pqpake.md`, §8.3, §9, and Appendix B). -/
@[expose] def cpaceOquakePlusConfig [DecidableEq G] (p : CPaceOquakePlusBridgeParams q G) :
    CPaceOquakePlusConfig where
  cpaceOquake := cpaceOquakeConfig p.toCPaceOquakeBridgeParams
  pc := p.pcConfig
  dst_eq := rfl
  nKc_eq := rfl
  nKey_eq := rfl

/-! ### 3. Abort propagation and constructive end-to-end honest-run correctness -/

/-- **Stage-1 invalid/neutral share abort propagation into `CPaceOQUAKE.Respond`** (§7.2,
Appendix B.2): whenever the peer's initiator share `ya` fails to decode or decodes to `0`,
`cpaceOquakeRespond` aborts immediately with `none`. -/
theorem bridgedCPaceOquake_respond_abort [DecidableEq G] (p : CPaceOquakeBridgeParams q G)
    (prs pubCtx : List Byte) (secCtx : Option (List Byte)) (ya : List Byte) (yb : (ZMod q)ˣ)
    (kgRand : p.bua.KeyGenRand) (rOquake : List Byte)
    (hbad : p.cpace.decode ya = none ∨ p.cpace.decode ya = some 0) :
    cpaceOquakeRespond (cpaceOquakeConfig p) prs pubCtx secCtx ya yb kgRand rOquake = none := by
  have hnone : (cpaceSymmetricPAKE p.cpace p.nISK p.hashISK_length p.kdf p.dst).respond
      prs pubCtx secCtx ya yb = none :=
    (cpaceSymmetricPAKE_respond_eq_none_iff p.cpace p.nISK p.hashISK_length p.kdf p.dst prs
      pubCtx secCtx ya yb).mpr (hbad.elim Or.inl (Or.inr ∘ Or.inl))
  simp only [cpaceOquakeRespond, cpaceOquakeConfig, Option.bind_eq_bind, hnone, Option.bind_none]

/-- **Stage-1 invalid/neutral share abort propagation into `CPaceOQUAKE.InitiatorFinish`** (§7.3,
Appendix B.3): whenever the peer's responder share `respMsg.yb` fails to decode or decodes to `0`,
`cpaceOquakeInitiatorFinish` aborts immediately with `none`. -/
theorem bridgedCPaceOquake_initiatorFinish_abort [DecidableEq G] (p : CPaceOquakeBridgeParams q G)
    (prs pubCtx : List Byte) (st : CPace.WrapperInitState q) (respMsg : CPaceOquakeRespMsg)
    (encRand : p.bua.EncRand)
    (hbad : p.cpace.decode respMsg.yb = none ∨ p.cpace.decode respMsg.yb = some 0) :
    cpaceOquakeInitiatorFinish (cpaceOquakeConfig p) prs pubCtx st respMsg encRand = none := by
  have hnone : (cpaceSymmetricPAKE p.cpace p.nISK p.hashISK_length p.kdf p.dst).finish
      st pubCtx respMsg.yb = none :=
    (cpaceSymmetricPAKE_finish_eq_none_iff p.cpace p.nISK p.hashISK_length p.kdf p.dst st pubCtx
      respMsg.yb).mpr (hbad.elim Or.inl (Or.inr ∘ Or.inl))
  simp only [cpaceOquakeInitiatorFinish, cpaceOquakeConfig, Option.bind_eq_bind, hnone,
    Option.bind_none]

/-- **Constructive end-to-end 3-message honest-run correctness of concrete `CPaceOQUAKE`**
(`draft-vos-cfrg-pqpake.md`, §7, §9, and Appendix B): under Draft §9 `DST`/`PAKE-KDF` binding,
`p.FramingBounds`, nonzero Stage-1 derived generator, `< 65536`-byte session inputs/shares,
`rOquake.length = p.nR`, and non-failing Stage-2 BUA-sKEM decapsulation on this run, all three
protocol phases (`cpaceOquakeRespond`, `cpaceOquakeInitiatorFinish`, `cpaceOquakeResponderFinish`)
succeed constructively and output the identical session key and transcript hash. -/
theorem bridgedCPaceOquake_honest_correctness [DecidableEq G] (p : CPaceOquakeBridgeParams q G)
    (prs pubCtx rOquake fallbackKey : List Byte) (secCtx : Option (List Byte))
    (ya yb : (ZMod q)ˣ) (kgRand : p.bua.KeyGenRand) (encRand : p.bua.EncRand)
    (hf : p.FramingBounds) (hprs : prs.length < 65536) (hpub : pubCtx.length < 65536)
    (hya : (CPace.publicShare p.cpace ⟨prs, p.dst ++ secCtx.getD [], pubCtx⟩ ya).length < 65536)
    (hyb : (CPace.publicShare p.cpace ⟨prs, p.dst ++ secCtx.getD [], pubCtx⟩ yb).length < 65536)
    (hg : CPace.calcGenerator p.cpace ⟨prs, p.dst ++ secCtx.getD [], pubCtx⟩ ≠ 0)
    (hr : rOquake.length = p.nR)
    (hDec : p.bua.decaps (p.bua.encaps (p.bua.keyGen kgRand).2 encRand).2
      (p.bua.keyGen kgRand).1 =
      some (p.bua.encaps (p.bua.keyGen kgRand).2 encRand).1) :
    let cfg := cpaceOquakeConfig p
    ∃ rState msg2 clientOut,
      cpaceOquakeRespond cfg prs pubCtx secCtx
        (cpaceOquakeInit cfg prs pubCtx secCtx ya).2 yb kgRand rOquake = some (rState, msg2) ∧
      cpaceOquakeInitiatorFinish cfg prs pubCtx
        (cpaceOquakeInit cfg prs pubCtx secCtx ya).1 msg2 encRand = some clientOut ∧
      cpaceOquakeResponderFinish cfg rState clientOut.msg fallbackKey =
        some { key := clientOut.key, th := clientOut.th } := by
  intro cfg
  obtain ⟨s1Out, hs1Resp, hs1Fin, _⟩ :=
    cpaceSymmetricPAKE_honest_agreement p.cpace p.nISK p.hashISK_length p.kdf p.dst prs pubCtx
      secCtx ya yb hg hpub hya hyb
  have ⟨hs1KeyLen, hs1ThLen⟩ := cfg.stage1.respond_lengths _ _ _ _ _ _ hs1Resp
  dsimp only [cfg, cpaceOquakeConfig, cpaceSymmetricPAKE] at hs1KeyLen hs1ThLen
  have hthLt : 8 + s1Out.th.length < 65536 := hs1ThLen ▸ hf.pubCtx2_lt
  obtain ⟨pubCtx2, hpub2⟩ := Option.isSome_iff_exists.mp
    ((encodePublicContext_isSome_iff (ctx := { sid := s1Out.th })).mpr
      (by simpa only [List.length_nil, Nat.add_zero] using hthLt))
  have hpub2Len : pubCtx2.length < 65536 := by
    simpa only [encodePublicContext_length hpub2, List.length_nil, Nat.add_zero] using hthLt
  obtain ⟨framed, hframed⟩ := Option.isSome_iff_exists.mp
    ((OPRF.RFC9497.Wire.frameFields_isSome_iff (fs := [prs, pubCtx2, s1Out.key])).mpr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hprs, hpub2Len, hs1KeyLen ▸ hf.nISK_lt⟩))
  let ePRS := p.kdf.expand (p.kdf.extract (p.dst ++ asciiBytes "OQUAKE-context")
    framed) (p.dst ++ asciiBytes "effective_PRS") p.nKey
  have hePRS : oquakeEffectivePRS p.oquakeConfig prs pubCtx2 (some s1Out.key) = some ePRS := by
    simp only [oquakeEffectivePRS, CPaceOquakeBridgeParams.oquakeConfig, Option.bind_eq_bind,
      Option.getD_some, hframed, Option.bind_some, ePRS]
  let pk := (p.bua.keyGen kgRand).2
  let ut := (p.bua.split pk).1
  let rho := (p.bua.split pk).2
  let t := xorBytes ut (oquakeTPad p.oquakeConfig ePRS rho rOquake)
  let s := xorBytes rOquake (oquakeSPad p.oquakeConfig ePRS rho t)
  let ctx2 : OquakeState :=
    { effectivePRS := ePRS, sk := (p.bua.keyGen kgRand).1, pk, rho, s, t, publicContext := pubCtx2 }
  let oqInit : OquakeInitMsg := { s, t, rho }
  have hr' : rOquake.length = p.oquakeConfig.nR := hr
  have hoqInit : oquakeInit p.oquakeConfig prs pubCtx2 (some s1Out.key) kgRand rOquake =
      some (ctx2, oqInit) := by
    simp only [oquakeInit, hr', ↓reduceIte, Option.bind_eq_bind, hePRS, Option.bind_some,
      ctx2, oqInit, pk, ut, rho, s, t]
    rfl
  have hResp : cpaceOquakeRespond cfg prs pubCtx secCtx
      (cpaceOquakeInit cfg prs pubCtx secCtx ya).2 yb kgRand rOquake =
      some ({ oquakeState := ctx2, key1 := s1Out.key },
        { yb := s1Out.msg, oquakeInit := oqInit }) := by
    simp only [cpaceOquakeRespond, cpaceOquakeInit, cfg, cpaceOquakeConfig, Option.bind_eq_bind]
    rw [hs1Resp, Option.bind_some, hpub2, Option.bind_some, hoqInit, Option.bind_some]
  obtain ⟨_, _, hpkEq⟩ :=
    oquake_feistel_invert p.oquakeConfig ePRS pk rOquake (p.bua.keyGen_pk_length kgRand) hr
  let enc := p.bua.encaps pk encRand
  let prk2 := p.kdf.extract ePRS
    (p.dst ++ asciiBytes "OQUAKE" ++ s ++ t ++ rho ++ pk ++ enc.2 ++ enc.1)
  let confirm := p.kdf.expand prk2 (p.dst ++ asciiBytes "confirm") p.nKc
  let key2 := p.kdf.expand prk2 (p.dst ++ asciiBytes "key") p.nKey
  have hpkLen := p.bua.keyGen_pk_length kgRand
  have hsLen : s.length = p.oquakeConfig.nR := by
    simp only [s, xorBytes_length, oquakeSPad_length, hr', min_self]
  have htLen : t.length = p.oquakeConfig.bua.nUt := by
    simp only [t, ut, xorBytes_length,
      show (p.bua.split pk).1.length = p.oquakeConfig.bua.nUt from p.bua.split_ut_length pk hpkLen,
      oquakeTPad_length, min_self]
  have hrhoLen : rho.length = p.oquakeConfig.bua.nRho := p.bua.split_rho_length pk hpkLen
  obtain ⟨th2, hth2⟩ := Option.isSome_iff_exists.mp
    ((transcriptHash_isSome_iff (kdf := p.kdf) (dst := p.dst) (label := "OQUAKE")
      (fields := [pubCtx2, s, t, rho, enc.2, confirm])).mpr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          hsLen, htLen, hrhoLen, enc, confirm, p.bua.encaps_ct_length pk encRand hpkLen,
          KDFSpec.expand_length]
        exact ⟨hpub2Len, hf.nR_lt, hf.nUt_lt, hf.nRho_lt, hf.nCt_lt, hf.nKc_lt⟩))
  have hoqResp : oquakeRespond p.oquakeConfig prs pubCtx2 (some s1Out.key) oqInit encRand =
      some { msg := { ct := enc.2, confirm }, key := key2, th := th2 } := by
    simp only [oquakeRespond, oqInit, hsLen, htLen, hrhoLen, and_self, ↓reduceIte,
      Option.bind_eq_bind, hePRS, Option.bind_some]
    rw [show p.oquakeConfig.bua.combine (xorBytes t (oquakeTPad p.oquakeConfig ePRS rho
      (xorBytes s (oquakeSPad p.oquakeConfig ePRS rho t)))) rho = pk from hpkEq]
    exact Option.bind_eq_some_iff.mpr ⟨th2, hth2, rfl⟩
  let clientOut : CPaceOquakeClientOutput :=
    { key := p.kdf.expand (p.kdf.extract key2 (p.dst ++
        asciiBytes "CPaceOQUAKE" ++ th2 ++ s1Out.key))
        (p.dst ++ asciiBytes "key") p.nKey
      msg := { ct := enc.2, confirm }, th := th2 }
  have hIF : cpaceOquakeInitiatorFinish cfg prs pubCtx
      (cpaceOquakeInit cfg prs pubCtx secCtx ya).1
      { yb := s1Out.msg, oquakeInit := oqInit } encRand = some clientOut := by
    simp only [cpaceOquakeInitiatorFinish, cpaceOquakeInit, cfg, cpaceOquakeConfig,
      Option.bind_eq_bind, hs1Fin, Option.bind_some, hpub2, hoqResp, clientOut]
    rfl
  exact ⟨_, _, clientOut, hResp, hIF,
    cpaceOquake_honest_correctness cfg prs pubCtx secCtx ya yb kgRand rOquake encRand fallbackKey
      _ _ clientOut hDec hResp hIF⟩

/-- **Constructive end-to-end 5-message honest-run correctness of concrete `CPaceOQUAKE+`**
(`draft-vos-cfrg-pqpake.md`, §8.3, §9, and Appendix B): under Draft §9 `DST`/`PAKE-KDF` binding
across Stage-1 CPace, Stage-2 `OQUAKE`, and `PC`, `p.FramingBounds`, valid verifier material `vm`,
nonzero Stage-1 derived generator on `vm.v`, `< 65536`-byte session inputs/shares,
`rOquake.length = p.nR`, `kemBlind.length = 32`, and non-failing BUA-sKEM / KEM decapsulation on
this run (discharged universally by `IsPerfectlyCorrect`), all 6 protocol steps succeed
constructively and client and server output the identical authenticated `(key, th)`. -/
theorem bridgedCPaceOquakePlus_honest_correctness [DecidableEq G]
    (p : CPaceOquakePlusBridgeParams q G)
    (prs salt clientID serverID pubCtx kemBlind rOquake fallbackKey : List Byte)
    (secCtx : Option (List Byte)) (ya yb : (ZMod q)ˣ) (kgRand : p.bua.KeyGenRand)
    (buaEncRand : p.bua.EncRand) (kemEncRand : p.kem.EncRand) (vm : VerifierMaterial)
    (hf : p.FramingBounds) (hpub : pubCtx.length < 65536)
    (hVM : genVerifierMaterial p.pcConfig prs salt clientID serverID = some vm)
    (hya : (CPace.publicShare p.cpace ⟨vm.v, p.dst ++ secCtx.getD [], pubCtx⟩ ya).length < 65536)
    (hyb : (CPace.publicShare p.cpace ⟨vm.v, p.dst ++ secCtx.getD [], pubCtx⟩ yb).length < 65536)
    (hg : CPace.calcGenerator p.cpace ⟨vm.v, p.dst ++ secCtx.getD [], pubCtx⟩ ≠ 0)
    (hr : rOquake.length = p.nR) (hBlind : kemBlind.length = 32)
    (hBuaDec : p.bua.decaps (p.bua.encaps (p.bua.keyGen kgRand).2 buaEncRand).2
      (p.bua.keyGen kgRand).1 =
      some (p.bua.encaps (p.bua.keyGen kgRand).2 buaEncRand).1)
    (hKem : ∃ k c,
      p.kem.encaps (p.kem.deriveKeyPair (deriveKEMSeed p.pcConfig vm.seed kemBlind)).2 kemEncRand =
        some (k, c) ∧
      p.kem.decaps c (p.kem.deriveKeyPair (deriveKEMSeed p.pcConfig vm.seed kemBlind)).1 =
        some k) :
    let cfg := cpaceOquakePlusConfig p
    let ver : Verifier :=
      { v := vm.v
        pk := (p.kem.deriveKeyPair (deriveKEMSeed p.pcConfig vm.seed kemBlind)).2
        kemBlind }
    genVerifier cfg.pc prs salt clientID serverID kemBlind = some ver ∧
    ∃ iState1 msg1 rState1 msg2 iState2 msg3 rState2 msg4 clientOut,
      cpaceOquakePlusInit cfg prs salt clientID serverID pubCtx secCtx ya = some (iState1, msg1) ∧
      cpaceOquakePlusRespond cfg ver.v pubCtx secCtx msg1 yb kgRand rOquake =
        some (rState1, msg2) ∧
      cpaceOquakePlusInitiatorContinue cfg iState1 msg2 buaEncRand = some (iState2, msg3) ∧
      cpaceOquakePlusResponderContinue cfg rState1 msg3 ver.pk ver.kemBlind fallbackKey kemEncRand =
        some (rState2, msg4) ∧
      cpaceOquakePlusInitiatorFinish cfg iState2 msg4 = some clientOut ∧
      cpaceOquakePlusResponderFinish rState2 clientOut.serverConfirm =
        some { key := clientOut.clientKey, th := clientOut.th } := by
  intro cfg ver
  have hVer : genVerifier cfg.pc prs salt clientID serverID kemBlind = some ver := by
    simp only [genVerifier, hBlind, ↓reduceIte, cfg, cpaceOquakePlusConfig, Option.bind_eq_bind,
      hVM, Option.bind_some, ver]
    rfl
  obtain ⟨rState1, msg2, coqOut, hResp, hIF, hRF⟩ :=
    bridgedCPaceOquake_honest_correctness p.toCPaceOquakeBridgeParams vm.v pubCtx rOquake
      fallbackKey secCtx ya yb kgRand buaEncRand hf.toFramingBounds
      ((genVerifierMaterial_lengths hVM).1 ▸ hf.nV_lt) hpub hya hyb hg hr hBuaDec
  let iState1 : CPaceOquakePlusInitState cfg :=
    { stage1State := (cpaceOquakeInit cfg.cpaceOquake vm.v pubCtx secCtx ya).1
      v := vm.v, seed := vm.seed, publicContext := pubCtx }
  have hInit : cpaceOquakePlusInit cfg prs salt clientID serverID pubCtx secCtx ya =
      some (iState1, (cpaceOquakeInit cfg.cpaceOquake vm.v pubCtx secCtx ya).2) := by
    simp only [cpaceOquakePlusInit, cfg, cpaceOquakePlusConfig, Option.bind_eq_bind, hVM,
      Option.bind_some, iState1]
  have hIC : cpaceOquakePlusInitiatorContinue cfg iState1 msg2 buaEncRand =
      some ({ sk := coqOut.key, th := coqOut.th, seed := vm.seed }, coqOut.msg) := by
    simp only [cpaceOquakePlusInitiatorContinue, cfg, cpaceOquakePlusConfig, Option.bind_eq_bind,
      iState1, hIF, Option.bind_some]
  obtain ⟨k, c, hKemEnc, hKemDec⟩ := hKem
  have hcoqThLen : coqOut.th.length = p.kdf.nx := by
    simp only [cpaceOquakeInitiatorFinish, oquakeRespond, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hIF
    obtain ⟨_, _, _, _, oq, hoq, rfl⟩ := hIF
    split at hoq
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hoq
      obtain ⟨_, _, _, hth, rfl⟩ := hoq
      exact transcriptHash_length hth
    · cases hoq
  let encCt := xorBytes (c ++ kemBlind)
    (p.pcKdf.expand coqOut.key (p.dst ++ asciiBytes "OTP") (p.kem.nCt + 32))
  let prkPC := p.pcKdf.extract coqOut.key
    (p.dst ++ asciiBytes "PC" ++ coqOut.th ++ encCt ++ k)
  let clientConfirm := p.pcKdf.expand prkPC (p.dst ++ asciiBytes "client_confirm") p.nKc
  let serverConfirm := p.pcKdf.expand prkPC (p.dst ++ asciiBytes "server_confirm") p.nKc
  obtain ⟨thOut, hthOut⟩ := Option.isSome_iff_exists.mp
    ((transcriptHash_isSome_iff (kdf := p.pcKdf) (dst := p.dst) (label := "PC")
      (fields := [coqOut.th, encCt, clientConfirm, serverConfirm])).mpr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          encCt, clientConfirm, serverConfirm, xorBytes_length, List.length_append,
          p.kem.encaps_ct_length _ _ _ _ hKemEnc, hBlind, KDFSpec.expand_length, min_self,
          hcoqThLen]
        exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ 8) hf.pubCtx2_lt,
          hf.encCt_lt, hf.nKc_lt, hf.nKc_lt⟩))
  let rState2 : PCState :=
    { serverConfirm, serverKey := p.pcKdf.expand prkPC
        (p.dst ++ asciiBytes "key") p.nKey, thOut }
  let msg4 : PCChallengeMsg := { encCt, clientConfirm }
  have hRC : cpaceOquakePlusResponderContinue cfg rState1 coqOut.msg ver.pk ver.kemBlind
      fallbackKey kemEncRand = some (rState2, msg4) := by
    simp only [cpaceOquakePlusResponderContinue, cfg, cpaceOquakePlusConfig, Option.bind_eq_bind,
      hRF, Option.bind_some, pcChallenge, ver, hBlind, ↓reduceIte]
    change (p.kem.encaps _ kemEncRand).bind _ = _
    rw [hKemEnc, Option.bind_some]
    exact Option.bind_eq_some_iff.mpr ⟨thOut, hthOut, rfl⟩
  obtain ⟨clientOut, hFin, hVerFin⟩ :=
    cpaceOquakePlus_honest_correctness cfg prs salt clientID serverID pubCtx kemBlind rOquake
      fallbackKey secCtx ya yb kgRand buaEncRand kemEncRand ver iState1 _ rState1 msg2 _ coqOut.msg
      rState2 msg4 hBuaDec
      (fun k' c' h' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h'.symm.trans hKemEnc))
        exact hKemDec)
      hVer hInit hResp hIC hRC
  exact ⟨hVer, iState1, _, rState1, msg2, _, coqOut.msg, rState2, msg4, clientOut,
    hInit, hResp, hIC, hRC, hFin, hVerFin⟩

end Stage1Bridge

/-! ### 4. Draft §9 domain separation and cross-stage disjointness -/

section DomainSeparation

/-- **Draft §9 Stage-1 `CI` and `generatorString` domain separation (fixed-length `DST`)**
(`draft-vos-cfrg-pqpake.md`, §9 and Appendix B): equal-length outermost domain separation tags
(such as §9's 32-byte `DST`s) separate Stage-1 CPace channel identifiers `CI = dst ++ sec` and
full `CPace.generatorString` hash preimages jointly in `(DSI, PRS, DST, secret_context, sid)`. -/
theorem cpaceOquake_ci_domain_separation
    {dsi₁ dsi₂ prs₁ prs₂ dst₁ dst₂ sec₁ sec₂ sid₁ sid₂ : List Byte} {s₁ s₂ : ℕ}
    (hdstLen : dst₁.length = dst₂.length)
    (h : CPace.generatorString dsi₁ prs₁ (dst₁ ++ sec₁) sid₁ s₁ =
      CPace.generatorString dsi₂ prs₂ (dst₂ ++ sec₂) sid₂ s₂) :
    dsi₁ = dsi₂ ∧ prs₁ = prs₂ ∧ dst₁ = dst₂ ∧ sec₁ = sec₂ ∧ sid₁ = sid₂ := by
  obtain ⟨hdsi, hprs, hci, hsid⟩ := CPace.generatorString_injective h
  obtain ⟨hdst, hsec⟩ := List.append_inj hci hdstLen
  exact ⟨hdsi, hprs, hdst, hsec, hsid⟩

/-- **Draft §9 `TH` KDF-input injectivity for a fixed stage label** (`draft-vos-cfrg-pqpake.md`,
§5 and §9): for any fixed label (in particular Stage-1 `"CPace"`), the `KDF.Extract` salt
`dst ++ "TH-" ++ label` and `lv_encode`-framed input `frameFields fields` of
`PQPAKE.transcriptHash` are unconditionally jointly injective in `(dst, fields)` (even for
variable-length `dst` and arbitrary field lists). -/
theorem cpaceOquake_th_domain_separation {dst₁ dst₂ : List Byte} {label : String}
    {fields₁ fields₂ : List (List Byte)} {framed : List Byte}
    (hsalt : dst₁ ++ asciiBytes "TH-" ++ asciiBytes label =
      dst₂ ++ asciiBytes "TH-" ++ asciiBytes label)
    (h₁ : OPRF.RFC9497.Wire.frameFields fields₁ = some framed)
    (h₂ : OPRF.RFC9497.Wire.frameFields fields₂ = some framed) :
    dst₁ = dst₂ ∧ fields₁ = fields₂ := by
  have hdst : dst₁ = dst₂ :=
    List.append_cancel_right (List.append_cancel_right hsalt)
  have hlen : fields₁.length = fields₂.length := by
    by_contra hne
    exact OPRF.RFC9497.Wire.frameFields_ne_of_length_ne (s := []) h₁ h₂ hne rfl
  have hfields : fields₁ = fields₂ :=
    (OPRF.RFC9497.Wire.frameFields_append_inj (r₁ := []) (r₂ := []) h₁ h₂ hlen rfl).1
  exact ⟨hdst, hfields⟩

/-- **Cross-stage `TH` KDF-input separation** (`draft-vos-cfrg-pqpake.md`, §§5–9): unconditionally
for arbitrary (even variable-length) outermost tags `dst₁, dst₂`, Stage-1 `"CPace"` (3 fields),
Stage-2 `"OQUAKE"` (6 fields), and `"PC"` (4 fields) have pairwise disjoint `KDF.Extract` salts
`dst ++ "TH-" ++ label` (their final bytes are `0x65`, `0x45`, and `0x43`) and pairwise disjoint
`lv_encode`-framed `frameFields` IKM byte strings. -/
theorem cpaceOquake_th_cross_stage_separation (dst₁ dst₂ : List Byte)
    {fCPace fOquake fPC : List (List Byte)}
    (hLenCPace : fCPace.length = 3) (hLenOquake : fOquake.length = 6) (hLenPC : fPC.length = 4) :
    let salt (dst : List Byte) (label : String) : List Byte :=
      dst ++ asciiBytes "TH-" ++ asciiBytes label
    salt dst₁ "CPace" ≠ salt dst₂ "OQUAKE" ∧
    salt dst₁ "CPace" ≠ salt dst₂ "PC" ∧
    salt dst₁ "OQUAKE" ≠ salt dst₂ "PC" ∧
    (∀ b₁ b₂, OPRF.RFC9497.Wire.frameFields fCPace = some b₁ →
      OPRF.RFC9497.Wire.frameFields fOquake = some b₂ → b₁ ≠ b₂) ∧
    (∀ b₁ b₂, OPRF.RFC9497.Wire.frameFields fCPace = some b₁ →
      OPRF.RFC9497.Wire.frameFields fPC = some b₂ → b₁ ≠ b₂) ∧
    (∀ b₁ b₂, OPRF.RFC9497.Wire.frameFields fOquake = some b₁ →
      OPRF.RFC9497.Wire.frameFields fPC = some b₂ → b₁ ≠ b₂) := by
  have hSaltNe : ∀ (l₁ l₂ : String),
      (asciiBytes l₁).getLast? ≠ (asciiBytes l₂).getLast? →
      asciiBytes l₁ ≠ [] →
      asciiBytes l₂ ≠ [] →
      dst₁ ++ asciiBytes "TH-" ++ asciiBytes l₁ ≠
        dst₂ ++ asciiBytes "TH-" ++ asciiBytes l₂ := by
    intro l₁ l₂ hlast hne₁ hne₂ heq
    have h := congrArg List.getLast? heq
    rw [List.getLast?_append_of_ne_nil _ hne₁, List.getLast?_append_of_ne_nil _ hne₂] at h
    exact hlast h
  refine ⟨hSaltNe "CPace" "OQUAKE" (by decide) (by decide) (by decide),
    hSaltNe "CPace" "PC" (by decide) (by decide) (by decide),
    hSaltNe "OQUAKE" "PC" (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · intro b₁ b₂ h₁ h₂ heq
    subst heq
    exact OPRF.RFC9497.Wire.frameFields_ne_of_length_ne (s := []) h₁ h₂ (by omega) rfl
  · intro b₁ b₂ h₁ h₂ heq
    subst heq
    exact OPRF.RFC9497.Wire.frameFields_ne_of_length_ne (s := []) h₁ h₂ (by omega) rfl
  · intro b₁ b₂ h₁ h₂ heq
    subst heq
    exact OPRF.RFC9497.Wire.frameFields_ne_of_length_ne (s := []) h₁ h₂ (by omega) rfl

end DomainSeparation

/-! ### 5. Bridge into `SequentialCombiner` and unconditional Stage-1 password hiding -/

section SequentialCombinerBridge

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Passive Stage-1 CPace transcript carrying both wire-encoded ephemeral shares `(Ya, Yb)` and
the Draft §9 Stage-1 transcript hash `TH("CPace", public_context, Ya, Yb)`. -/
structure CPaceStage1Transcript where
  /-- Initiator's wire-encoded ephemeral share `Ya`. -/
  ya : List Byte
  /-- Responder's wire-encoded ephemeral share `Yb`. -/
  yb : List Byte
  /-- Draft §9 Stage-1 transcript hash `TH("CPace", public_context, Ya, Yb)`. -/
  th : Option (List Byte)
  deriving DecidableEq, Repr

private theorem cpaceWrapperRespond_isk_length_of_ne_zero [DecidableEq G]
    (w : CPace.CPaceWrapperParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (w.cpace.hashISK x).length = nISK)
    (prsC prsS pubCtx secCtx : List Byte) (ya yb : (ZMod q)ˣ)
    (hgC : CPace.calcGenerator w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ≠ 0) :
    ((CPace.cpaceWrapperRespond w prsS pubCtx secCtx
        (CPace.cpaceWrapperInit w prsC pubCtx secCtx ya).ya yb).get
      (by
        rw [cpaceWrapperRespond_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgC]
        rfl)).isk.length = nISK := by
  simp only [cpaceWrapperRespond_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgC,
    Option.get_some]
  exact hashISK_length _

private theorem cpaceWrapperFinish_isk_length_of_ne_zero [DecidableEq G]
    (w : CPace.CPaceWrapperParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (w.cpace.hashISK x).length = nISK)
    (prsC prsS pubCtx secCtx : List Byte) (ya yb : (ZMod q)ˣ)
    (hgC : CPace.calcGenerator w.cpace ⟨prsC, w.dst ++ secCtx, pubCtx⟩ ≠ 0)
    (hgS : CPace.calcGenerator w.cpace ⟨prsS, w.dst ++ secCtx, pubCtx⟩ ≠ 0) :
    ((CPace.cpaceWrapperFinish w (CPace.cpaceWrapperInit w prsC pubCtx secCtx ya) pubCtx
        ((CPace.cpaceWrapperRespond w prsS pubCtx secCtx
            (CPace.cpaceWrapperInit w prsC pubCtx secCtx ya).ya yb).get
          (by
            rw [cpaceWrapperRespond_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgC]
            rfl)).yb).get
      (by
        simp only [cpaceWrapperRespond_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgC,
          Option.get_some,
          cpaceWrapperFinish_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgS]
        rfl)).isk.length = nISK := by
  simp only [cpaceWrapperRespond_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgC,
    Option.get_some, cpaceWrapperFinish_eq_some_of_ne_zero w prsC prsS pubCtx secCtx ya yb hgS]
  exact hashISK_length _

/-- Concrete `SequentialCombiner.StagePAKE` instantiated by prime-order Appendix B CPace bound
structurally to `(kdf, dst)` over a password domain `PW` whose derived CPace generators are
nonzero (`draft-vos-cfrg-pqpake.md`, §7, §9, §11.3, and Appendix B). Draws independent uniform
ephemeral unit scalars `ya, yb ← (ZMod q)ˣ`, executes `cpaceWrapperInit`, `cpaceWrapperRespond`,
and `cpaceWrapperFinish` directly with zero fallback defaults, records the passive wire transcript
and Draft §9 `th₁`, and outputs exact `nISK`-byte keys in `FixedBytes nISK`. -/
noncomputable def cpaceStage1 [NeZero q] [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    (PW : Type) (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0) :
    StagePAKE PW CPaceStage1Transcript (FixedBytes nISK) where
  execute pwC pwS := do
    let ya ← ProbComp.uniform (ZMod q)ˣ
    let yb ← ProbComp.uniform (ZMod q)ˣ
    let w := cpaceWrapperParams cpace kdf dst
    let stA := CPace.cpaceWrapperInit w (toPRS pwC) pubCtx (secCtx.getD []) ya
    let rOut := (CPace.cpaceWrapperRespond w (toPRS pwS) pubCtx (secCtx.getD []) stA.ya yb).get
      (by
        rw [cpaceWrapperRespond_eq_some_of_ne_zero w (toPRS pwC) (toPRS pwS) pubCtx
          (secCtx.getD []) ya yb (hNonzero pwC)]
        rfl)
    let fOut := (CPace.cpaceWrapperFinish w stA pubCtx rOut.yb).get
      (by
        simp only [rOut, stA,
          cpaceWrapperRespond_eq_some_of_ne_zero w (toPRS pwC) (toPRS pwS) pubCtx
            (secCtx.getD []) ya yb (hNonzero pwC), Option.get_some,
          cpaceWrapperFinish_eq_some_of_ne_zero w (toPRS pwC) (toPRS pwS) pubCtx
            (secCtx.getD []) ya yb (hNonzero pwS)]
        rfl)
    let tr : CPaceStage1Transcript :=
      ⟨stA.ya, rOut.yb, transcriptHash kdf dst "CPace" [pubCtx, stA.ya, rOut.yb]⟩
    return ⟨tr, tr,
      FixedBytes.ofListExact fOut.isk
        (cpaceWrapperFinish_isk_length_of_ne_zero w nISK hashISK_length (toPRS pwC) (toPRS pwS)
          pubCtx (secCtx.getD []) ya yb (hNonzero pwC) (hNonzero pwS)),
      FixedBytes.ofListExact rOut.isk
        (cpaceWrapperRespond_isk_length_of_ne_zero w nISK hashISK_length (toPRS pwC) (toPRS pwS)
          pubCtx (secCtx.getD []) ya yb (hNonzero pwC))⟩

private theorem fixedBytes_ofListExact_eq {n : ℕ} {xs ys : List Byte}
    {hx : xs.length = n} {hy : ys.length = n} (h : xs = ys) :
    FixedBytes.ofListExact xs hx = FixedBytes.ofListExact ys hy := by
  subst h
  rfl

/-- **Public execution law for `cpaceStage1`:** equates `ProbComp.eval ((cpaceStage1 ...).execute
pwC pwS)` directly to independent uniform sampling of `ya, yb ← (ZMod q)ˣ` mapped to the passive
transcript `(Ya, Yb, th₁)` and exact `FixedBytes nISK` client/server `ISK` keys, exposing the full
semantics of opaque `cpaceStage1` to external `module` clients without internal `Option.get`
plumbing. -/
theorem cpaceStage1_eval_execute [NeZero q] [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    {PW : Type} (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0)
    (pwC pwS : PW) :
    ProbComp.eval ((cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS
        hNonzero).execute pwC pwS) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun ya =>
        (PMF.uniformOfFintype (ZMod q)ˣ).map fun yb =>
          let inpC : CPace.CPaceInputs := ⟨toPRS pwC, dst ++ secCtx.getD [], pubCtx⟩
          let inpS : CPace.CPaceInputs := ⟨toPRS pwS, dst ++ secCtx.getD [], pubCtx⟩
          let yaB := CPace.publicShare cpace inpC ya
          let ybB := CPace.publicShare cpace inpS yb
          let tr : CPaceStage1Transcript :=
            ⟨yaB, ybB, transcriptHash kdf dst "CPace" [pubCtx, yaB, ybB]⟩
          ⟨tr, tr,
            FixedBytes.ofListExact
              (cpace.hashISK (CPace.iskInput cpace.dsi pubCtx
                (cpace.encodeShared (ya • (yb • CPace.calcGenerator cpace inpS)))
                (CPace.transcriptIR yaB [] ybB []))) (hashISK_length _),
            FixedBytes.ofListExact
              (cpace.hashISK (CPace.iskInput cpace.dsi pubCtx
                (cpace.encodeShared (yb • (ya • CPace.calcGenerator cpace inpC)))
                (CPace.transcriptIR yaB [] ybB []))) (hashISK_length _)⟩ := by
  simp only [cpaceStage1, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun ya => ?_)
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun yb => ?_)
  have hr := cpaceWrapperRespond_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst)
    (toPRS pwC) (toPRS pwS) pubCtx (secCtx.getD []) ya yb (hNonzero pwC)
  have hf := cpaceWrapperFinish_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst)
    (toPRS pwC) (toPRS pwS) pubCtx (secCtx.getD []) ya yb (hNonzero pwS)
  refine congrArg PMF.pure ?_
  congr 1
  · simp only [hr, Option.get_some]
    rfl
  · simp only [hr, Option.get_some]
    rfl
  · exact fixedBytes_ofListExact_eq (by
      simp only [hr, Option.get_some, hf]
      rfl)
  · exact fixedBytes_ofListExact_eq (by
      simp only [hr, Option.get_some]
      rfl)

/-- **Stage-1 honest-run correctness for `cpaceStage1`:** on matching passwords with nonzero
derived CPace generators, every execution in the support agrees on both the passive transcript
`(Ya, Yb, th₁)` and the `nISK`-byte intermediate session key `ISK`. -/
theorem cpaceStage1_correct [NeZero q] [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    {PW : Type} (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0) :
    (cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS hNonzero).Correct := by
  intro pw out hout
  supp_cases hout [cpaceStage1] with ⟨ya, yb, rfl⟩
  refine ⟨rfl, fixedBytes_ofListExact_eq ?_⟩
  simp only [
    cpaceWrapperRespond_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst) (toPRS pw) (toPRS pw)
      pubCtx (secCtx.getD []) ya yb (hNonzero pw), Option.get_some,
    cpaceWrapperFinish_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst) (toPRS pw) (toPRS pw)
      pubCtx (secCtx.getD []) ya yb (hNonzero pw)]
  rw [← mul_smul, ← mul_smul, mul_comm ya yb]

/-- **Semantic alignment between `cpaceStage1` and `cpaceSymmetricPAKE`:** for any execution
`(pwC, pwS)` and ephemeral scalars `(ya, yb)` fitting under 2-byte `lv_encode`, `cpaceSymmetricPAKE`
succeeds on `(ya, yb)` and produces the exact same wire shares, Draft §9 transcript hash, and
client/server `ISK` byte lists as the corresponding support point of `cpaceStage1`. -/
theorem cpaceStage1_matches_cpaceSymmetricPAKE [NeZero q] [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    {PW : Type} (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0)
    (pwC pwS : PW) (ya yb : (ZMod q)ˣ) (hpub : pubCtx.length < 65536)
    (hya : (CPace.publicShare cpace ⟨toPRS pwC, dst ++ secCtx.getD [], pubCtx⟩ ya).length < 65536)
    (hyb : (CPace.publicShare cpace ⟨toPRS pwS, dst ++ secCtx.getD [], pubCtx⟩ yb).length < 65536) :
    let s1 := cpaceSymmetricPAKE cpace nISK hashISK_length kdf dst
    let S₁ := cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS hNonzero
    ∃ rOut fOut out,
      s1.respond (toPRS pwS) pubCtx secCtx (s1.init (toPRS pwC) pubCtx secCtx ya).2 yb =
        some rOut ∧
      s1.finish (s1.init (toPRS pwC) pubCtx secCtx ya).1 pubCtx rOut.msg = some fOut ∧
      out ∈ (ProbComp.eval (S₁.execute pwC pwS)).support ∧
      out.clientTranscript = ⟨(s1.init (toPRS pwC) pubCtx secCtx ya).2, rOut.msg, some rOut.th⟩ ∧
      out.clientKey.toList = fOut.key ∧
      out.serverKey.toList = rOut.key := by
  intro s1 S₁
  let inpC : CPace.CPaceInputs := ⟨toPRS pwC, dst ++ secCtx.getD [], pubCtx⟩
  let inpS : CPace.CPaceInputs := ⟨toPRS pwS, dst ++ secCtx.getD [], pubCtx⟩
  let yaB := CPace.publicShare cpace inpC ya
  let ybB := CPace.publicShare cpace inpS yb
  have hwResp := cpaceWrapperRespond_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst)
    (toPRS pwC) (toPRS pwS) pubCtx (secCtx.getD []) ya yb (hNonzero pwC)
  have hwFin := cpaceWrapperFinish_eq_some_of_ne_zero (cpaceWrapperParams cpace kdf dst)
    (toPRS pwC) (toPRS pwS) pubCtx (secCtx.getD []) ya yb (hNonzero pwS)
  obtain ⟨th, hth⟩ := Option.isSome_iff_exists.mp
    ((transcriptHash_isSome_iff (kdf := kdf) (dst := dst) (label := "CPace")
      (fields := [pubCtx, yaB, ybB])).mpr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hpub, hya, hyb⟩))
  let kS := cpace.hashISK (CPace.iskInput cpace.dsi pubCtx
    (cpace.encodeShared (yb • (ya • CPace.calcGenerator cpace inpC)))
    (CPace.transcriptIR yaB [] ybB []))
  let kC := cpace.hashISK (CPace.iskInput cpace.dsi pubCtx
    (cpace.encodeShared (ya • (yb • CPace.calcGenerator cpace inpS)))
    (CPace.transcriptIR yaB [] ybB []))
  have hr : s1.respond (toPRS pwS) pubCtx secCtx (s1.init (toPRS pwC) pubCtx secCtx ya).2 yb =
      some { key := kS, msg := ybB, th } := by
    simp only [s1, cpaceSymmetricPAKE, Option.bind_eq_bind]
    rw [hwResp, Option.bind_some]
    change (transcriptHash kdf dst "CPace" [pubCtx, yaB, ybB]).bind _ = _
    rw [hth, Option.bind_some]
    rfl
  have hf : s1.finish (s1.init (toPRS pwC) pubCtx secCtx ya).1 pubCtx ybB =
      some { key := kC, th } := by
    simp only [s1, cpaceSymmetricPAKE, Option.bind_eq_bind]
    change (CPace.cpaceWrapperFinish (cpaceWrapperParams cpace kdf dst)
      (CPace.cpaceWrapperInit (cpaceWrapperParams cpace kdf dst) (toPRS pwC) pubCtx
        (secCtx.getD []) ya) pubCtx
      (CPace.publicShare (cpaceWrapperParams cpace kdf dst).cpace
        ⟨toPRS pwS, (cpaceWrapperParams cpace kdf dst).dst ++ secCtx.getD [], pubCtx⟩ yb)).bind _ =
      _
    rw [hwFin, Option.bind_some]
    change (transcriptHash kdf dst "CPace" [pubCtx, yaB, ybB]).bind _ = _
    rw [hth, Option.bind_some]
    rfl
  refine ⟨_, _, ⟨⟨yaB, ybB, some th⟩, ⟨yaB, ybB, some th⟩,
      FixedBytes.ofListExact kC (hashISK_length _), FixedBytes.ofListExact kS (hashISK_length _)⟩,
    hr, hf, ?_, rfl, FixedBytes.toList_ofListExact _ _, FixedBytes.toList_ofListExact _ _⟩
  rw [cpaceStage1_eval_execute]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  refine ⟨ya, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply],
    yb, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], ?_⟩
  rw [show transcriptHash kdf dst "CPace"
    [pubCtx, CPace.publicShare cpace ⟨toPRS pwC, dst ++ secCtx.getD [], pubCtx⟩ ya,
      CPace.publicShare cpace ⟨toPRS pwS, dst ++ secCtx.getD [], pubCtx⟩ yb] = some th from hth]

/-- **Exact passive transcript distribution of `cpaceStage1`:** the marginal distribution of
`StageOutcome.clientTranscript` equals `CPace.passiveTranscriptLaw` pushed forward by pairing
`(Ya, Yb)` with its Draft §9 transcript hash `TH("CPace", public_context, Ya, Yb)`. -/
theorem cpaceStage1_transcriptLaw_eq [NeZero q] [DecidableEq G]
    (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    {PW : Type} (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0) (pw : PW) :
    (ProbComp.eval ((cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS
        hNonzero).execute pw pw)).map StageOutcome.clientTranscript =
      (CPace.passiveTranscriptLaw cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩).map
        fun p => ⟨p.1, p.2, transcriptHash kdf dst "CPace" [pubCtx, p.1, p.2]⟩ := by
  rw [cpaceStage1_eval_execute]
  simp only [CPace.passiveTranscriptLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Unconditional Stage-1 password hiding for prime-order Appendix B CPace**
(`draft-vos-cfrg-pqpake.md`, §§7 and 11.3): in any prime-order group `G` (`Fact q.Prime`,
`Fintype.card G = q`), `cpaceStage1` satisfies `StagePAKE.IsUnconditionallyPasswordHiding`: the
full joint passive transcript distribution `(Ya, Yb, th₁)` is statistically identical across all
password pairs `(pwC, pwS)` (both matching and mismatching). -/
theorem cpaceStage1_isUnconditionallyPasswordHiding [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    {PW : Type} (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0) :
    (cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS
      hNonzero).IsUnconditionallyPasswordHiding := by
  intro pwC₁ pwS₁ pwC₂ pwS₂
  have hlaw (pwC pwS : PW) :
      (ProbComp.eval ((cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS
          hNonzero).execute pwC pwS)).map
        (fun out => (out.clientTranscript, out.serverTranscript)) =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map
          (CPace.publicShare cpace ⟨toPRS pwC, dst ++ secCtx.getD [], pubCtx⟩)).bind
        fun yaB =>
          ((PMF.uniformOfFintype (ZMod q)ˣ).map
            (CPace.publicShare cpace ⟨toPRS pwS, dst ++ secCtx.getD [], pubCtx⟩)).map
            fun ybB =>
              let tr : CPaceStage1Transcript :=
                ⟨yaB, ybB, transcriptHash kdf dst "CPace" [pubCtx, yaB, ybB]⟩
              (tr, tr) := by
    rw [cpaceStage1_eval_execute]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [hlaw pwC₁ pwS₁, hlaw pwC₂ pwS₂,
    CPace.publicShare_distrib_eq_of_ne_zero hcard cpace (hNonzero pwC₁) (hNonzero pwC₂),
    CPace.publicShare_distrib_eq_of_ne_zero hcard cpace (hNonzero pwS₁) (hNonzero pwS₂)]

/-- **Bridged sequential passive transcript password hiding for prime-order CPace + arbitrary
Stage 2** (`draft-vos-cfrg-pqpake.md`, §§7, 11.1, and 11.3): instantiates
`SequentialCombiner.seqCombine_passwordHiding_of_stage1` on `cpaceStage1`, discharging Stage-1's
unconditional password-hiding premise directly via `cpaceStage1_isUnconditionallyPasswordHiding`
across both matching and mismatching password pairs with exact `2 * (qMax / 256 ^ nISK)` RO
query-guessing loss. -/
theorem cpaceStage1_seqCombine_passwordHiding [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (cpace : CPace.CPaceParams q G) (nISK : ℕ)
    (hashISK_length : ∀ x, (cpace.hashISK x).length = nISK)
    (kdf : KDFSpec) (dst pubCtx : List Byte) (secCtx : Option (List Byte))
    {PW KOut T₂ K₂ : Type} [DecidableEq PW] [DecidableEq T₂] [DecidableEq K₂]
    [Fintype KOut] [Nonempty KOut] (toPRS : PW → List Byte)
    (hNonzero : ∀ pw : PW,
      CPace.calcGenerator cpace ⟨toPRS pw, dst ++ secCtx.getD [], pubCtx⟩ ≠ 0)
    (S₂ : StagePAKE KOut T₂ K₂) {sampleOut : ProbComp KOut}
    (hsample : ProbComp.eval sampleOut = PMF.uniformOfFintype KOut)
    (pwC₀ pwS₀ pwC₁ pwS₁ : PW) (hmatch : (pwC₀ = pwS₀) ↔ (pwC₁ = pwS₁)) {qMax : ℕ}
    (A : CombTranscriptAdversary PW CPaceStage1Transcript (FixedBytes nISK) T₂ K₂ KOut)
    (hq : ∀ tr, (A tr).IsQueryBounded qMax) :
    let S₁ := cpaceStage1 cpace nISK hashISK_length kdf dst pubCtx secCtx PW toPRS hNonzero
    Game.advantage (combTranscriptGame S₁ S₂ pwC₀ pwS₀ A) (combTranscriptGame S₁ S₂ pwC₁ pwS₁ A) ≤
      pakeKeyIndAdv S₁ pwC₀ pwS₀ (pwHidingStage1Reduction S₂ sampleOut pwC₀ pwS₀ A) +
        pakeKeyIndAdv S₁ pwC₁ pwS₁ (pwHidingStage1Reduction S₂ sampleOut pwC₁ pwS₁ A) +
        2 * ((qMax : ℝ≥0) / ((256 : ℝ≥0) ^ nISK)) := by
  intro S₁
  have hph := cpaceStage1_isUnconditionallyPasswordHiding hcard cpace nISK hashISK_length kdf dst
    pubCtx secCtx toPRS hNonzero
  have hle := seqCombine_passwordHiding_of_stage1 S₁ S₂ hsample hph pwC₀ pwS₀ pwC₁ pwS₁ hmatch A hq
  rw [show Fintype.card (FixedBytes nISK) = 256 ^ nISK by
    simp only [FixedBytes, Byte, Fintype.card_fun, Fintype.card_fin], Nat.cast_pow] at hle
  simpa only [Nat.cast_ofNat] using hle

end SequentialCombinerBridge

/-! ### 6. Concrete `ZMod 7` non-vacuity, domain-separation, and negative witnesses -/

section ConcreteWitnesses

private def wMix (k : ℕ) : List Byte → ℕ
  | [] => 7
  | b :: bs => match k with | 0 => 7 | n + 1 => wMix n bs * 3 + b.val + 1

private def wFill (seed L : ℕ) : List Byte :=
  List.replicate L ⟨seed % 256, Nat.mod_lt _ (by decide)⟩

private def wPad : ℕ → List Byte → List Byte
  | 0, _ => []
  | n + 1, [] => 0 :: wPad n []
  | n + 1, b :: bs => b :: wPad n bs

private theorem wPad_length (n : ℕ) (bs : List Byte) : (wPad n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => cases bs <;> simp only [wPad, List.length_cons, ih]

private def wKDF : KDFSpec where
  nx := 4
  extract salt ikm := wFill (wMix 16 salt * 5 + wMix 16 ikm) 4
  expand prk info L := wFill (wMix 4 prk + wMix 8 info * 7) L
  extract_length _ _ := List.length_replicate
  expand_length _ _ _ := List.length_replicate

private def wKSF : KSFSpec where
  stretch msg salt L := wFill (wMix 4 msg + wMix 4 salt * 11) L
  stretch_length _ _ _ := List.length_replicate

private def wKEM : KEMSpec where
  EncRand := List Byte
  nSeed := 4
  nCt := 4
  nPk := 4
  deriveKeyPair seed := (seed, seed.map (xorByte 0x5a))
  encaps pk r :=
    if pk.length = 4 then let ct := wPad 4 r; some (xorBytes pk ct, ct) else none
  decaps ct sk :=
    if ct.length = 4 ∧ sk.length = 4 then some (xorBytes (sk.map (xorByte 0x5a)) ct) else none
  deriveKeyPair_pk_length _ hs := by simp only [List.length_map, hs]
  encaps_ct_length _ _ _ _ h := by
    split at h
    · cases h
      exact wPad_length _ _
    · cases h

private def wBUA : BUASkemSpec where
  KeyGenRand := List Byte
  EncRand := List Byte
  nPk := 6
  nUt := 4
  nRho := 2
  nCt := 4
  nUt_add_nRho := rfl
  keyGen kgRand := let sk := wPad 6 kgRand; (sk, sk.map (xorByte 0x33))
  split pk := (pk.take 4, pk.drop 4)
  combine ut rho := ut ++ rho
  encaps pk r := let ct := wPad 4 r; (xorBytes (pk.take 4) ct, ct)
  decaps ct sk :=
    if ct.length = 4 then some (xorBytes ((sk.map (xorByte 0x33)).take 4) ct) else none
  keyGen_pk_length _ := by simp only [List.length_map, wPad_length]
  split_ut_length pk hpk := (List.length_take (i := 4)).trans (hpk ▸ rfl)
  split_rho_length pk hpk := (List.length_drop (i := 4)).trans (hpk ▸ rfl)
  combine_length ut rho hut hrho := List.length_append.trans (hut ▸ hrho ▸ rfl)
  combine_split pk _ := List.take_append_drop 4 pk
  split_combine ut rho hut _ :=
    Prod.ext (by rw [← hut, List.take_left]) (by rw [← hut, List.drop_left])
  encaps_ct_length _ _ _ := wPad_length _ _

private def wEncodeZ7 (x : ZMod 7) : List Byte := [⟨x.val, by have := x.val_lt; omega⟩]

private def wDecodeZ7 : List Byte → Option (ZMod 7)
  | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
  | _ => none

private def wMapZ7 (bs : List Byte) : ZMod 7 :=
  ((bs.foldl (fun acc b => (acc * 3 + b.val) % 7) 1 : ℕ) : ZMod 7)

private def wCPace7 : CPace.CPaceParams 7 (ZMod 7) where
  dsi := asciiBytes "CP7"
  sInBytes := 16
  mapToGroup := wMapZ7
  encode := wEncodeZ7
  encodeShared := wEncodeZ7
  decode := wDecodeZ7
  decode_encode x := by simp [wEncodeZ7, wDecodeZ7, x.val_lt]
  hashISK bs := wFill (bs.foldl (fun acc b => (acc * 5 + b.val + 1) % 256) 3) 4

private def wDstA : List Byte := asciiBytes "CPaceOQUAKE-A"
private def wDstB : List Byte := asciiBytes "CPaceOQUAKE-B"

private def wBridgeA : CPaceOquakePlusBridgeParams 7 (ZMod 7) where
  cpace := wCPace7
  nISK := 4
  hashISK_length _ := List.length_replicate
  bua := wBUA
  kdf := wKDF
  dst := wDstA
  nR := 4
  nKc := 4
  nKey := 4
  kem := wKEM
  pcKdf := wKDF
  pcKsf := wKSF
  nV := 4

private def wBridgeB : CPaceOquakeBridgeParams 7 (ZMod 7) :=
  { wBridgeA.toCPaceOquakeBridgeParams with dst := wDstB }

private def wPC : PCConfig :=
  { kem := wKEM, kdf := wKDF, ksf := wKSF, dst := wDstA, nV := 4, nKc := 4, nKey := 4 }

private def wYa : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
private def wYb : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
private def wPubCtx : List Byte :=
  (encodePublicContext { sid := [0x10], clientID := [0x20], serverID := [0x30] }).getD []
private def wBlind : List Byte := List.replicate 32 0x42
private def wKg : List Byte := [1, 2, 3, 4, 5, 6]
private def wR : List Byte := [9, 8, 7, 6]
private def wEnc : List Byte := [4, 3, 2, 1]
private def wKEnc : List Byte := [5, 6, 7, 8]
private def wFb : List Byte := [0xde, 0xad, 0xbe, 0xef]

-- Witness 1a: Non-vacuity of `CPaceOquakeBridgeParams`, `bridgedCPaceOquake_honest_correctness`,
-- and neutral/invalid-share abort propagation into `CPaceOQUAKE`.
private example :
    wBridgeA.toCPaceOquakeBridgeParams.FramingBounds ∧
    (∃ rState msg2 clientOut,
      cpaceOquakeRespond (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
          (asciiBytes "pw1") wPubCtx none
          (cpaceOquakeInit (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
            (asciiBytes "pw1") wPubCtx none wYa).2 wYb wKg wR = some (rState, msg2) ∧
      cpaceOquakeInitiatorFinish (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
          (asciiBytes "pw1") wPubCtx
          (cpaceOquakeInit (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
            (asciiBytes "pw1") wPubCtx none wYa).1 msg2 wEnc = some clientOut ∧
      cpaceOquakeResponderFinish (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
          rState clientOut.msg wFb = some { key := clientOut.key, th := clientOut.th }) ∧
    cpaceOquakeRespond (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
      (asciiBytes "pw1") wPubCtx none (wCPace7.encode 0) wYb wKg wR = none ∧
    cpaceOquakeRespond (cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams)
      (asciiBytes "pw1") wPubCtx none [0x07] wYb wKg wR = none := by
  have hf : wBridgeA.toCPaceOquakeBridgeParams.FramingBounds :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hg1 : CPace.calcGenerator wCPace7 ⟨asciiBytes "pw1", wDstA ++ [], wPubCtx⟩ ≠ 0 := by
    dsimp only [CPace.calcGenerator, wCPace7, wMapZ7, wDstA, wPubCtx]
    decide
  refine ⟨hf,
    bridgedCPaceOquake_honest_correctness wBridgeA.toCPaceOquakeBridgeParams
      (asciiBytes "pw1") wPubCtx wR wFb none wYa wYb wKg wEnc hf
      (by decide) (by decide) (by decide) (by decide) hg1 rfl (by decide),
    bridgedCPaceOquake_respond_abort wBridgeA.toCPaceOquakeBridgeParams _ _ _ _ _ _ _
      (.inr (wCPace7.decode_encode 0)),
    bridgedCPaceOquake_respond_abort wBridgeA.toCPaceOquakeBridgeParams _ _ _ _ _ _ _
      (.inl (by decide))⟩

-- Witness 1b: Non-vacuity of `CPaceOquakePlusBridgeParams` and constructive 5-message
-- `bridgedCPaceOquakePlus_honest_correctness`.
private example :
    wBridgeA.FramingBounds ∧
    ∃ ver iState1 msg1 rState1 msg2 iState2 msg3 rState2 msg4 clientOut,
      genVerifier (cpaceOquakePlusConfig wBridgeA).pc (asciiBytes "pw1") [0x55]
        [0x20] [0x30] wBlind = some ver ∧
      cpaceOquakePlusInit (cpaceOquakePlusConfig wBridgeA) (asciiBytes "pw1") [0x55]
        [0x20] [0x30] wPubCtx none wYa = some (iState1, msg1) ∧
      cpaceOquakePlusRespond (cpaceOquakePlusConfig wBridgeA) ver.v wPubCtx none msg1 wYb wKg wR =
        some (rState1, msg2) ∧
      cpaceOquakePlusInitiatorContinue (cpaceOquakePlusConfig wBridgeA) iState1 msg2 wEnc =
        some (iState2, msg3) ∧
      cpaceOquakePlusResponderContinue (cpaceOquakePlusConfig wBridgeA) rState1 msg3 ver.pk
        ver.kemBlind wFb wKEnc = some (rState2, msg4) ∧
      cpaceOquakePlusInitiatorFinish (cpaceOquakePlusConfig wBridgeA) iState2 msg4 =
        some clientOut ∧
      cpaceOquakePlusResponderFinish rState2 clientOut.serverConfirm =
        some { key := clientOut.clientKey, th := clientOut.th } := by
  have hf : wBridgeA.FramingBounds :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      by decide, by decide⟩
  have hvm : genVerifierMaterial wBridgeA.pcConfig (asciiBytes "pw1") [0x55] [0x20] [0x30] =
      some { v := [0x58, 0x58, 0x58, 0x58], seed := [0x58, 0x58, 0x58, 0x58] } := by
    change genVerifierMaterial wPC (asciiBytes "pw1") [0x55] [0x20] [0x30] = _
    rfl
  have hgPlus : CPace.calcGenerator wCPace7
      ⟨[0x58, 0x58, 0x58, 0x58], wDstA ++ [], wPubCtx⟩ ≠ 0 := by
    dsimp only [CPace.calcGenerator, wCPace7, wMapZ7, wDstA, wPubCtx]
    decide
  let vm : VerifierMaterial := { v := [0x58, 0x58, 0x58, 0x58], seed := [0x58, 0x58, 0x58, 0x58] }
  have hKem : ∃ k c,
      wKEM.encaps (wKEM.deriveKeyPair (deriveKEMSeed wBridgeA.pcConfig vm.seed wBlind)).2 wKEnc =
        some (k, c) ∧
      wKEM.decaps c (wKEM.deriveKeyPair (deriveKEMSeed wBridgeA.pcConfig vm.seed wBlind)).1 =
        some k := by
    have hseedLen : (deriveKEMSeed wBridgeA.pcConfig vm.seed wBlind).length = 4 :=
      deriveKEMSeed_length _ _ _
    refine ⟨xorBytes ((deriveKEMSeed wBridgeA.pcConfig vm.seed wBlind).map (xorByte 0x5a))
      (wPad 4 wKEnc), wPad 4 wKEnc, ?_, ?_⟩
    · simp only [wKEM, List.length_map, hseedLen, ↓reduceIte]
    · simp only [wKEM, wPad_length, hseedLen, and_self, ↓reduceIte]
  obtain ⟨hVer, iSt1, m1, rSt1, m2, iSt2, m3, rSt2, m4, cOut,
      hInit, hResp, hIC, hRC, hFin, hVerFin⟩ :=
    bridgedCPaceOquakePlus_honest_correctness wBridgeA (asciiBytes "pw1") [0x55] [0x20]
      [0x30] wPubCtx wBlind wR wFb none wYa wYb wKg wEnc wKEnc vm hf (by decide) hvm
      (by simp [CPace.publicShare, wBridgeA, wCPace7, wEncodeZ7])
      (by simp [CPace.publicShare, wBridgeA, wCPace7, wEncodeZ7]) hgPlus rfl (by decide) (by decide)
      hKem
  exact ⟨hf, _, iSt1, m1, rSt1, m2, iSt2, m3, rSt2, m4, cOut,
    hVer, hInit, hResp, hIC, hRC, hFin, hVerFin⟩

-- Witness 2: Positive Draft §9 separation (`wDstA ≠ wDstB` yields distinct Stage-1 `th₁` and
-- `ISK`), negative missing-binding collision (shared unbound `dst := []` yields identical Stage-1
-- `(key, th, msg)` across `wDstA ≠ wDstB`), and variable-length `CI` collision showing the
-- `dst₁.length = dst₂.length` hypothesis is essential.
private example :
    let cfgA := cpaceOquakeConfig wBridgeA.toCPaceOquakeBridgeParams
    let cfgB := cpaceOquakeConfig wBridgeB
    (∃ outA outB,
      cfgA.stage1.respond (asciiBytes "pw1") wPubCtx none
        (cfgA.stage1.init (asciiBytes "pw1") wPubCtx none wYa).2 wYb = some outA ∧
      cfgB.stage1.respond (asciiBytes "pw1") wPubCtx none
        (cfgB.stage1.init (asciiBytes "pw1") wPubCtx none wYa).2 wYb = some outB ∧
      outA.th ≠ outB.th ∧ outA.key ≠ outB.key) ∧
    (let unbound := cpaceSymmetricPAKE wCPace7 4 (fun _ => List.length_replicate) wKDF []
     let badA : CPaceOquakeConfig :=
       { stage1 := unbound, oquake := { bua := wBUA, kdf := wKDF, dst := wDstA } }
     let badB : CPaceOquakeConfig :=
       { stage1 := unbound, oquake := { bua := wBUA, kdf := wKDF, dst := wDstB } }
     badA.oquake.dst ≠ badB.oquake.dst ∧
     ∃ out : Stage1RespOutput,
       badA.stage1.respond (asciiBytes "pw1") wPubCtx none
         (badA.stage1.init (asciiBytes "pw1") wPubCtx none wYa).2 wYb = some out ∧
       badB.stage1.respond (asciiBytes "pw1") wPubCtx none
         (badB.stage1.init (asciiBytes "pw1") wPubCtx none wYa).2 wYb = some out) ∧
    ((([0x01] : List Byte) ≠ [0x01, 0x02]) ∧
      CPace.generatorString wCPace7.dsi (asciiBytes "pw1") ([0x01] ++ [0x02]) wPubCtx 16 =
        CPace.generatorString wCPace7.dsi (asciiBytes "pw1") ([0x01, 0x02] ++ [])
          wPubCtx 16) := by
  intro cfgA cfgB
  have hgA : CPace.calcGenerator wCPace7 ⟨asciiBytes "pw1", wDstA ++ [], wPubCtx⟩ ≠ 0 := by
    dsimp only [CPace.calcGenerator, wCPace7, wMapZ7, wDstA, wPubCtx]
    decide
  have hgB : CPace.calcGenerator wCPace7 ⟨asciiBytes "pw1", wDstB ++ [], wPubCtx⟩ ≠ 0 := by
    dsimp only [CPace.calcGenerator, wCPace7, wMapZ7, wDstB, wPubCtx]
    decide
  have hg0 : CPace.calcGenerator wCPace7 ⟨asciiBytes "pw1", [] ++ [], wPubCtx⟩ ≠ 0 := by
    dsimp only [CPace.calcGenerator, wCPace7, wMapZ7, wPubCtx]
    decide
  obtain ⟨outA, hA, _, _⟩ := cpaceSymmetricPAKE_honest_agreement wCPace7 4
    (fun _ => List.length_replicate) wKDF wDstA (asciiBytes "pw1") wPubCtx none wYa wYb
    hgA (by decide) (by decide) (by decide)
  obtain ⟨outB, hB, _, _⟩ := cpaceSymmetricPAKE_honest_agreement wCPace7 4
    (fun _ => List.length_replicate) wKDF wDstB (asciiBytes "pw1") wPubCtx none wYa wYb
    hgB (by decide) (by decide) (by decide)
  have hDiff : outA.th ≠ outB.th ∧ outA.key ≠ outB.key := by
    have hcomp : (do
        let a ← cfgA.stage1.respond (asciiBytes "pw1") wPubCtx none
          (cfgA.stage1.init (asciiBytes "pw1") wPubCtx none wYa).2 wYb
        let b ← cfgB.stage1.respond (asciiBytes "pw1") wPubCtx none
          (cfgB.stage1.init (asciiBytes "pw1") wPubCtx none wYa).2 wYb
        some (a.th != b.th && a.key != b.key)) = some true := by decide
    simp only [cfgA, cfgB, cpaceOquakeConfig, wBridgeA, wBridgeB, Option.bind_eq_bind] at hcomp
    rw [hA, Option.bind_some, hB, Option.bind_some, Option.some.injEq, Bool.and_eq_true,
      bne_iff_ne, bne_iff_ne] at hcomp
    exact hcomp
  obtain ⟨outBad, hBad, _, _⟩ := cpaceSymmetricPAKE_honest_agreement wCPace7 4
    (fun _ => List.length_replicate) wKDF [] (asciiBytes "pw1") wPubCtx none wYa wYb
    hg0 (by decide) (by decide) (by decide)
  exact ⟨⟨outA, outB, hA, hB, hDiff.1, hDiff.2⟩, ⟨by decide, outBad, hBad, hBad⟩, ⟨by decide, rfl⟩⟩

-- Witness 3: Concrete `ZMod 7` `SequentialCombiner` bridge (`PW = Bool`, `nISK = 4`,
-- `256 ^ 4 = 4294967296`, `qMax = 2`, non-trivial quantitative loss `2 * (2 / 256 ^ 4) < 1`)
-- covering both matching and mismatching password pairs.
private example :
    let toPRS : Bool → List Byte := fun b =>
      if b then asciiBytes "pw2" else asciiBytes "pw1"
    have hNonzero : ∀ pw : Bool,
        CPace.calcGenerator wCPace7 ⟨toPRS pw, wDstA ++ [], wPubCtx⟩ ≠ 0 := fun pw => by
      cases pw <;> dsimp only [toPRS, CPace.calcGenerator, wCPace7, wMapZ7, wDstA, wPubCtx] <;>
        decide
    let S₁ := cpaceStage1 wCPace7 4 (fun _ => List.length_replicate) wKDF wDstA wPubCtx none
      Bool toPRS hNonzero
    let S₂ := pwLeakingStage (Fin 16) (0 : Fin 16)
    S₁.Correct ∧ S₁.IsUnconditionallyPasswordHiding ∧
      (∀ (A : CombTranscriptAdversary Bool CPaceStage1Transcript (FixedBytes 4) (Fin 16) (Fin 16)
          (Fin 16)),
        (∀ tr, (A tr).IsQueryBounded 2) →
        Game.advantage (combTranscriptGame S₁ S₂ false false A)
            (combTranscriptGame S₁ S₂ true true A) ≤
          pakeKeyIndAdv S₁ false false
              (pwHidingStage1Reduction S₂ (ProbComp.uniform (Fin 16)) false false A) +
            pakeKeyIndAdv S₁ true true
              (pwHidingStage1Reduction S₂ (ProbComp.uniform (Fin 16)) true true A) +
            2 * ((2 : ℝ≥0) / ((256 : ℝ≥0) ^ 4)) ∧
        Game.advantage (combTranscriptGame S₁ S₂ false true A)
            (combTranscriptGame S₁ S₂ true false A) ≤
          pakeKeyIndAdv S₁ false true
              (pwHidingStage1Reduction S₂ (ProbComp.uniform (Fin 16)) false true A) +
            pakeKeyIndAdv S₁ true false
              (pwHidingStage1Reduction S₂ (ProbComp.uniform (Fin 16)) true false A) +
            2 * ((2 : ℝ≥0) / ((256 : ℝ≥0) ^ 4))) ∧
      (2 * ((2 : ℝ≥0) / ((256 : ℝ≥0) ^ 4)) < 1) := by
  intro toPRS hNonzero S₁ S₂
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨cpaceStage1_correct wCPace7 4 _ wKDF wDstA wPubCtx none toPRS hNonzero,
    cpaceStage1_isUnconditionallyPasswordHiding (ZMod.card 7) wCPace7 4 _ wKDF wDstA wPubCtx none
      toPRS hNonzero,
    fun A hq =>
      ⟨cpaceStage1_seqCombine_passwordHiding (ZMod.card 7) wCPace7 4 _ wKDF wDstA wPubCtx none
          toPRS hNonzero S₂ (ProbComp.eval_uniform (Fin 16)) false false true true
          (by simp) A hq,
       cpaceStage1_seqCombine_passwordHiding (ZMod.card 7) wCPace7 4 _ wKDF wDstA wPubCtx none
          toPRS hNonzero S₂ (ProbComp.eval_uniform (Fin 16)) false true true false
          (by simp) A hq⟩,
    by norm_num⟩

end ConcreteWitnesses

end Cslib.Crypto.Protocols.PAKE.CPaceOQUAKEBridge
