/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.NetPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for Pairwise `fHCom2Word` Subroutines and `sessionRouter`

Provides the subroutine-side strict-PPT certificates consumed by
`AuthGMWMultiParty.MultiHComProtocolWord` (#1212):

1. `pairSubCert`: uniform strict-PPT `PPTCertificate` for each embedded pairwise `fHCom2Word`
   session `multiHComPairSubsWord n cap e` over `(WordPort.party hcomIn, hcom2BackPort)`.
2. `sessionRouterWord_exists_linear_cert`: builds a `PPTCertificate` for
   `sessionRouter C (fun e => multiHComPairSubsWord n cap e κ C)` over `sessionIface n` via
   `PPTCertificate.routeCorrupt` and `parFinDepCert`, with per-step reply length and encoded-state
   growth both bounded by `256 * ((request q).length + 1)` above the current encoded state.

All declarations live in `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord` in this library's
fixed-`n`, static-corruption, pull-based word-port UC model; no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.sessionIface`: `SSP.depSessionInterface` for the
  `pairCount n` statically routed pairwise `fHCom2Word` sessions.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.pairSubCert`: `PPTCertificate` for each
  embedded pairwise `fHCom2Word` subroutine `multiHComPairSubsWord n cap e`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.sessionRouterWord_exists_linear_cert`: linear
  steady-composition certificate for `sessionRouter` over `multiHComPairSubsWord n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

open Turing.MultiTapeTM Cslib.Probability

/-- Finite-channel word interface exported by `sessionRouter` over the `pairCount n` statically
routed pairwise `fHCom2Word` sessions. -/
abbrev sessionIface (n : ℕ) [NeZero n] :=
  SSP.depSessionInterface fun _ : Fin (pairCount n) =>
    WordInterface.exec (hcomIn.party (n := n)) (multiHComSubNetPort n)

/-! ### Per-session embedded `fHCom2Word` step and certificate -/

private def pairSubStepInput {n : ℕ} (e : Fin (pairCount n)) (i : Fin n) (x : HComInput)
    (s : HCom2WordState) : Option HComOutput × HCom2WordState :=
  match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | some role => s.stepInput role x
  | none => (none, s)

private theorem computable_pairSubStepInput (n : ℕ) [NeZero n] (e : Fin (pairCount n)) :
    ComputableInPolyTime
      (fun p : (Fin n × HComInput) × HCom2WordState => pairSubStepInput e p.1.1 p.1.2 p.2)
      (encProd (hcomIn.party (n := n)).query encHCom2WordState)
      (encProd (hcomIn.party (n := n)).reply encHCom2WordState) := by
  let E := encProd (encProd (encFinEnum (Fin n)) encHComInput) encHCom2WordState
  have htag : ComputableInPolyTime (fun p : (Fin n × HComInput) × HCom2WordState => p.1.1)
      E (encFinEnum (Fin n)) := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  refine htag.finite_cases
    (branch := fun i p => pairSubStepInput e i p.1.2 p.2) fun i => ?_
  dsimp only [pairSubStepInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact (ComputableInPolyTime.const none).prod (.snd _ _)
  | some role =>
    have hprep : ComputableInPolyTime
        (fun p : (Fin n × HComInput) × HCom2WordState => ((role, p.1.2), p.2))
        E (encProd hcomPartyPort.query encHCom2WordState) := by
      change ComputableInPolyTime _ E
        (encProd (encProd (encFinEnum (Fin 2)) encHComInput) encHCom2WordState)
      realize_ppt
    exact computable_hcom2Word_stepInput.comp hprep

private theorem length_hcomPartyPort_le_subParty {n : ℕ} [NeZero n] (role : Fin 2) (i : Fin n)
    (x : HComInput) :
    (hcomPartyPort.query (role, x)).length ≤
      ((hcomIn.party (n := n)).query (i, x)).length + 2 := by
  have hr : role.val ≤ 1 := by omega
  change (encProd (encFinEnum (Fin 2)) encHComInput (role, x)).length ≤
    (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length + 2
  enc_len [encFinEnum_fin_apply]

private theorem length_pairSubStepInput_le {n : ℕ} [NeZero n] (e : Fin (pairCount n))
    (i : Fin n) (x : HComInput) (s : HCom2WordState) :
    ((hcomIn.party (n := n)).reply (pairSubStepInput e i x s).1).length ≤
        2 * ((hcomIn.party (n := n)).query (i, x)).length + 8 ∧
      (encHCom2WordState (pairSubStepInput e i x s).2).length ≤
        (encHCom2WordState s).length +
          16 * ((hcomIn.party (n := n)).query (i, x)).length + 96 := by
  dsimp only [pairSubStepInput]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none =>
    dsimp only
    exact ⟨by change (encSilentOption encHComOutput none).length ≤ _; simp, by omega⟩
  | some role =>
    have hr := length_encHCom2WordState_reply_stepInput_le role x s
    have hs := length_encHCom2WordState_stepInput_le (role, x) s
    have hq := length_hcomPartyPort_le_subParty role i x
    have hx : (encHComInput x).length ≤ ((hcomIn.party (n := n)).query (i, x)).length := by
      change _ ≤ (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length
      enc_len
    exact ⟨hr.trans (by omega), hs.trans (by omega)⟩

private theorem handle_pairSubWord_inl {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (i : Fin n) (x : HComInput) (s : HCom2WordState) :
    ((multiHComPairSubsWord n cap e κ C).handle (.inl (i, x))).run s =
      pure (pairSubStepInput e i x s) := by
  dsimp only [multiHComPairSubsWord, Protocol.embedPair, IdealFunctionality.toProtocol,
    fHCom2Word, pairSubStepInput, StateT.run]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => rfl
  | some _ => exact ProbOracleComp.sample_pure _

private theorem pairSubCert_handle (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (e : Fin (pairCount n)) :
    let iP := WordInterface.protocol (hcomIn.party (n := n)) hcom2BackPort
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iP.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (multiHComPairSubsWord n cap e) WordInterface.empty iP
        (fun _ _ => WordCodec.ofDecoder hcom2WordStateDecoder) x.1 x.2.1 x.2.2) := by
  intro iP
  let E := encHandlerCall (encPPTParam n) (encFinite iP.Channel) encBits
  have hsd := hcom2WordStateDecoder.computableInPolyTime
  have hpd := (WordPort.party (n := n) hcomIn).queryDecoder.computableInPolyTime
  have hbd := hcom2BackPort.queryDecoder.computableInPolyTime
  have hencS : ComputableInPolyTime encHCom2WordState encHCom2WordState encBits :=
    .of_eq fun _ => rfl
  have hencPR : ComputableInPolyTime (WordPort.party (n := n) hcomIn).reply
      (WordPort.party (n := n) hcomIn).reply encBits := .of_eq fun _ => rfl
  have hencBR : ComputableInPolyTime hcom2BackPort.reply hcom2BackPort.reply encBits :=
    .of_eq fun _ => rfl
  have hin := computable_pairSubStepInput n e
  have hbk := computable_hcom2Word_stepBackdoor
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iP.Channel)
    (tag := fun x : PPTParam n × (iP.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (multiHComPairSubsWord n cap e)
      WordInterface.empty iP (fun _ _ => WordCodec.ofDecoder hcom2WordStateDecoder)
      x.1 (ch, x.2.1.2) x.2.2) (by unfold encHandlerCall; realize_ppt) ?_
  rintro (⟨⟩ | ⟨⟩)
  · have hf : ComputableInPolyTime
        (fun x : PPTParam n × (iP.Channel × List Bool) × List Bool =>
          let r := pairSubStepInput e
            ((WordPort.party (n := n) hcomIn).queryDecoder.decode x.2.1.2).1
            ((WordPort.party (n := n) hcomIn).queryDecoder.decode x.2.1.2).2
            (hcom2WordStateDecoder.decode x.2.2)
          ((WordPort.party (n := n) hcomIn).reply r.1, encHCom2WordState r.2))
        E (encProd encBits encBits) := by
      dsimp only [E]
      unfold encHandlerCall
      realize_ppt
    refine hf.isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
    dsimp only [wordHandle, WordCodec.ofDecoder, iP, WordInterface.protocol, WordInterface.sum,
      WordInterface.net]
    erw [handle_pairSubWord_inl, ProbOracleComp.lowerWith_pure, map_pure]
    rfl
  · have hf : ComputableInPolyTime
        (fun x : PPTParam n × (iP.Channel × List Bool) × List Bool =>
          let r := (hcom2WordStateDecoder.decode x.2.2).stepBackdoor
            (hcom2BackPort.queryDecoder.decode x.2.1.2)
          (hcom2BackPort.reply r.1, encHCom2WordState r.2))
        E (encProd encBits encBits) := by
      dsimp only [E]
      unfold encHandlerCall
      realize_ppt
    refine hf.isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
    dsimp only [wordHandle, WordCodec.ofDecoder, iP, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, multiHComPairSubsWord, Protocol.embedPair, IdealFunctionality.toProtocol,
      fHCom2Word, StateT.run]
    erw [ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure, map_pure]
    rfl

private theorem pairSubCert_preserve (n : ℕ) [NeZero n] (cap : ℕ → ℕ) (e : Fin (pairCount n))
    (p : PPTParam n)
    (req : (WordInterface.protocol (hcomIn.party (n := n)) hcom2BackPort).Channel × List Bool)
    (s : HCom2WordState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (multiHComPairSubsWord n cap e)
      WordInterface.empty (WordInterface.protocol (hcomIn.party (n := n)) hcom2BackPort)
      (fun _ _ => WordCodec.ofDecoder hcom2WordStateDecoder) p req (encHCom2WordState s))) :
    res.2.length ≤ (encHCom2WordState s).length + (16 *
      (((WordPort.party (n := n) hcomIn).query
          ((WordPort.party (n := n) hcomIn).queryDecoder.decode req.2)).length +
        (hcom2BackPort.query (hcom2BackPort.queryDecoder.decode req.2)).length) + 96) := by
  dsimp only [wordHandle] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  let s0 : HCom2WordState := s
  have hs0 : hcom2WordStateDecoder.decode (encHCom2WordState s0) = s0 :=
    hcom2WordStateDecoder.decode_enc s0
  rcases req with ⟨⟨⟨⟩ | ⟨⟩⟩, w⟩
  · rcases hq : (WordPort.party (n := n) hcomIn).queryDecoder.decode w with ⟨i, x⟩
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((multiHComPairSubsWord n cap e p.secParam p.corrupted).handle
        (.inl ((WordPort.party (n := n) hcomIn).queryDecoder.decode w))).run
        (hcom2WordStateDecoder.decode (encHCom2WordState s0)))) at hy
    rw [hs0, hq] at hy
    erw [handle_pairSubWord_inl] at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hs := (length_pairSubStepInput_le e i x s0).2
    dsimp only [WordCodec.ofDecoder, s0] at hs ⊢
    omega
  · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordCodec.ofDecoder, multiHComPairSubsWord, Protocol.embedPair,
      IdealFunctionality.toProtocol, fHCom2Word, StateT.run] at hy
    erw [hs0, ProbOracleComp.sample_pure] at hy
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hs := length_encHCom2WordState_stepBackdoor_le (hcom2BackPort.queryDecoder.decode w) s0
    change (encHCom2WordState _).length ≤ (encHCom2WordState s0).length + _
    dsimp only [s0] at hs ⊢
    omega

/-- Uniform strict-PPT `PPTCertificate` for each embedded pairwise `fHCom2Word` session
`multiHComPairSubsWord n cap e` over `(WordPort.party hcomIn, hcom2BackPort)`. -/
noncomputable def pairSubCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (e : Fin (pairCount n)) :
    PPTCertificate (multiHComPairSubsWord n cap e) WordInterface.empty
      (WordInterface.protocol (hcomIn.party (n := n)) hcom2BackPort) :=
  have hpcap := computable_multiHComPairCap n hcap
  have hinit : ComputableInPolyTime
      (fun p : PPTParam n => HCom2WordState.init (multiHComPairCap n cap p.secParam))
      (encPPTParam n) encHCom2WordState := by
    realize_ppt [HCom2WordState.init, HComWordState.init]
  { codec := fun _ _ => WordCodec.ofDecoder hcom2WordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      simp only [multiHComPairSubsWord, Protocol.embedPair, IdealFunctionality.toProtocol,
        fHCom2Word, map_pure]
      rfl
    handle := pairSubCert_handle n e
    normalize := WordCodec.computable_normalize_ofDecoder hcom2WordStateDecoder
    growth := fun _ w => 16 *
      (((WordPort.party (n := n) hcomIn).query
          ((WordPort.party (n := n) hcomIn).queryDecoder.decode w)).length +
        (hcom2BackPort.query (hcom2BackPort.queryDecoder.decode w)).length) + 96
    growth_poly := ((PolyBounded.const 16).mul
      (((WordPort.party (n := n) hcomIn).queryDecoder.computableInPolyTime.polyBounded_length.add
        hcom2BackPort.queryDecoder.computableInPolyTime.polyBounded_length).comp (g := Prod.snd)
        (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)).add (.const 96)
    preserve := pairSubCert_preserve n cap e }

/-! ### Linear strict-PPT certificate for `sessionRouter` over `multiHComPairSubsWord` -/

private abbrev SubWordTable (n : ℕ) := Fin (pairCount n) → HCom2WordState

private abbrev subCodec (n : ℕ) : Fin (pairCount n) → WordCodec HCom2WordState :=
  fun _ => WordCodec.ofDecoder hcom2WordStateDecoder

private theorem sessionRouterWord_stepInput_bounds {n : ℕ} [NeZero n]
    (hm : SubWordTable n) (e : Fin (pairCount n)) (i : Fin n) (x : HComInput) :
    ((hcomIn.party (n := n)).reply (pairSubStepInput e i x (hm e)).1).length + 1 ≤
        2 * ((hcomIn.party (n := n)).query (i, x)).length + 9 ∧
      ((finPiCodec (subCodec n)).enc
          (Function.update hm e (pairSubStepInput e i x (hm e)).2)).length ≤
        ((finPiCodec (subCodec n)).enc hm).length +
          32 * ((hcomIn.party (n := n)).query (i, x)).length + 192 := by
  obtain ⟨hr, hs⟩ := length_pairSubStepInput_le e i x (hm e)
  have hs' : ((subCodec n e).enc (pairSubStepInput e i x (hm e)).2).length ≤
      ((subCodec n e).enc (hm e)).length +
        (16 * ((hcomIn.party (n := n)).query (i, x)).length + 96) := by
    change (encHCom2WordState _).length ≤ (encHCom2WordState _).length + _
    omega
  have hu := length_finPiCodec_update_le (subCodec n) hm e _ hs'
  omega

private theorem sessionRouterWord_handle_inr_backdoor_eq {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (bq : HCom2Backdoor) (hm : SubWordTable n) :
    ((sessionRouter C fun e' => multiHComPairSubsWord n cap e' κ C).handle
        ⟨e, .inr (.inr bq)⟩).run hm =
      pure (.inr ((hm e).stepBackdoor bq).1, Function.update hm e ((hm e).stepBackdoor bq).2) := by
  let M := fun e' => corruptRouter C (multiHComPairSubsWord n cap e' κ C)
  refine (SSP.parFinDep_handle M e (.inr (.inr bq)) hm).trans ?_
  have hsub : ((M e).handle (.inr (.inr bq))).run (hm e) =
      pure (.inr ((hm e).stepBackdoor bq).1, ((hm e).stepBackdoor bq).2) := by
    dsimp only [M, corruptRouter, routeNet, multiHComPairSubsWord, Protocol.embedPair,
      IdealFunctionality.toProtocol, fHCom2Word]
    refine (StateT.run_map _ _ (hm e)).trans ?_
    exact (congrArg (Functor.map fun p : Option HComOutput × HCom2WordState =>
      ((Sum.inr p.1 : RoutedNetR HComOutput (Option HComOutput)), p.2))
      (ProbOracleComp.sample_pure (spec := OracleSpec.empty) ((hm e).stepBackdoor bq))).trans
      (map_pure _ _)
  exact (congrArg (Functor.map fun y : RoutedNetR HComOutput (Option HComOutput) ×
    HCom2WordState => (y.1, Function.update hm e y.2)) hsub).trans (map_pure _ _)

private theorem sessionRouterWord_handle_input_eq {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (i : Fin n) (x : HComInput)
    (hm : SubWordTable n) :
    ((sessionRouter C fun e' => multiHComPairSubsWord n cap e' κ C).handle
          ⟨e, .inl (i, x)⟩).run hm =
        pure (if i ∈ C then (none, hm)
          else ((pairSubStepInput e i x (hm e)).1,
            Function.update hm e (pairSubStepInput e i x (hm e)).2)) ∧
      ((sessionRouter C fun e' => multiHComPairSubsWord n cap e' κ C).handle
          ⟨e, .inr (.inl (i, x))⟩).run hm =
        pure (if i ∈ C
          then (.inl (pairSubStepInput e i x (hm e)).1,
            Function.update hm e (pairSubStepInput e i x (hm e)).2)
          else (.inl none, hm)) := by
  let M := fun e' => corruptRouter C (multiHComPairSubsWord n cap e' κ C)
  constructor
  · refine (SSP.parFinDep_handle M e (.inl (i, x)) hm).trans ?_
    by_cases hi : i ∈ C
    · have hsub : ((M e).handle (.inl (i, x))).run (hm e) = pure (none, hm e) := by
        simp only [M, corruptRouter_handle_inl_of_mem C _ hi]
        rfl
      refine (congrArg (Functor.map fun y : Option HComOutput × HCom2WordState =>
        (y.1, Function.update hm e y.2)) hsub).trans ?_
      rw [map_pure]
      simp only [hi, ↓reduceIte, Function.update_eq_self]
    · have hsub : ((M e).handle (.inl (i, x))).run (hm e) =
          pure (pairSubStepInput e i x (hm e)) := by
        simp only [M, corruptRouter_handle_inl_of_notMem C _ hi]
        exact handle_pairSubWord_inl cap κ C e i x (hm e)
      refine (congrArg (Functor.map fun y : Option HComOutput × HCom2WordState =>
        (y.1, Function.update hm e y.2)) hsub).trans ?_
      rw [map_pure]
      simp only [hi, ↓reduceIte]
  · refine (SSP.parFinDep_handle M e (.inr (.inl (i, x))) hm).trans ?_
    by_cases hi : i ∈ C
    · have hsub : ((M e).handle (.inr (.inl (i, x)))).run (hm e) =
          pure (.inl (pairSubStepInput e i x (hm e)).1, (pairSubStepInput e i x (hm e)).2) := by
        refine (congrArg (fun m => m.run (hm e))
          (corruptRouter_handle_inr_inl_of_mem C (multiHComPairSubsWord n cap e κ C) hi x)).trans ?_
        refine (StateT.run_map _ _ (hm e)).trans ?_
        exact (congrArg (Functor.map fun y : Option HComOutput × HCom2WordState =>
          ((Sum.inl y.1 : RoutedNetR HComOutput (Option HComOutput)), y.2))
          (handle_pairSubWord_inl cap κ C e i x (hm e))).trans (map_pure _ _)
      refine (congrArg (Functor.map fun y : RoutedNetR HComOutput (Option HComOutput) ×
        HCom2WordState => (y.1, Function.update hm e y.2)) hsub).trans ?_
      rw [map_pure]
      simp only [hi, ↓reduceIte]
    · have hsub : ((M e).handle (.inr (.inl (i, x)))).run (hm e) = pure (.inl none, hm e) := by
        simp only [M, corruptRouter_handle_inr_inl_of_notMem C _ hi]
        rfl
      refine (congrArg (Functor.map fun y : RoutedNetR HComOutput (Option HComOutput) ×
        HCom2WordState => (y.1, Function.update hm e y.2)) hsub).trans ?_
      rw [map_pure]
      simp only [hi, ↓reduceIte, Function.update_eq_self]

private theorem sessionRouterWord_step_bounds {n : ℕ} [NeZero n] (cap : ℕ → ℕ)
    (p : PPTParam n)
    (q : (_ : Fin (pairCount n)) × ((Fin n × HComInput) ⊕ RoutedNetQ n HComInput HCom2Backdoor))
    (hm : SubWordTable n) (y : _ × SubWordTable n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((sessionRouter p.corrupted fun e =>
          multiHComPairSubsWord n cap e p.secParam p.corrupted).handle q).run hm))) :
    ((sessionIface n).reply q y.1).length ≤
        ((finPiCodec (subCodec n)).enc hm).length +
          256 * (((sessionIface n).request q).length + 1) ∧
      ((finPiCodec (subCodec n)).enc y.2).length ≤
        ((finPiCodec (subCodec n)).enc hm).length +
          256 * (((sessionIface n).request q).length + 1) := by
  rcases q with ⟨e, ⟨i, x⟩ | ⟨i, x⟩ | bq⟩
  · have hEq := (sessionRouterWord_handle_input_eq cap p.secParam p.corrupted e i x hm).1
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (hEq ▸ hy)
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte]
      exact ⟨Nat.le_trans (by change (encSilentOption encHComOutput none).length ≤ _; simp)
        (Nat.le_add_left _ _), Nat.le_add_right _ _⟩
    · simp only [hi, ↓reduceIte]
      have ⟨hr, hs⟩ := sessionRouterWord_stepInput_bounds hm e i x
      change ((hcomIn.party (n := n)).reply (pairSubStepInput e i x (hm e)).1).length ≤
          ((finPiCodec (subCodec n)).enc hm).length +
            256 * (((hcomIn.party (n := n)).query (i, x)).length + 1) ∧
        ((finPiCodec (subCodec n)).enc
            (Function.update hm e (pairSubStepInput e i x (hm e)).2)).length ≤
          ((finPiCodec (subCodec n)).enc hm).length +
            256 * (((hcomIn.party (n := n)).query (i, x)).length + 1)
      exact ⟨by omega, by omega⟩
  · have hEq := (sessionRouterWord_handle_input_eq cap p.secParam p.corrupted e i x hm).2
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (hEq ▸ hy)
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte]
      have ⟨hr, hs⟩ := sessionRouterWord_stepInput_bounds hm e i x
      change (false :: (hcomIn.party (n := n)).reply (pairSubStepInput e i x (hm e)).1).length ≤
          ((finPiCodec (subCodec n)).enc hm).length +
            256 * ((false :: (hcomIn.party (n := n)).query (i, x)).length + 1) ∧
        ((finPiCodec (subCodec n)).enc
            (Function.update hm e (pairSubStepInput e i x (hm e)).2)).length ≤
          ((finPiCodec (subCodec n)).enc hm).length +
            256 * ((false :: (hcomIn.party (n := n)).query (i, x)).length + 1)
      simp only [List.length_cons]
      exact ⟨by omega, by omega⟩
    · simp only [hi, ↓reduceIte]
      refine ⟨Nat.le_trans ?_ (Nat.le_add_left _ _), Nat.le_add_right _ _⟩
      change (false :: encSilentOption encHComOutput none).length ≤
        256 * ((false :: (hcomIn.party (n := n)).query (i, x)).length + 1)
      simp only [encSilentOption_none, List.length_cons, List.length_nil]
      omega
  · have hEq := sessionRouterWord_handle_inr_backdoor_eq cap p.secParam p.corrupted e bq hm
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure (hEq ▸ hy)
    have hr : (hcom2BackPort.reply ((hm e).stepBackdoor bq).1).length ≤
        2 * (hcom2BackPort.query bq).length + 8 := by
      change (encSilentOption encHComOutput ((hm e).stepBackdoor bq).1).length ≤
        2 * (encHCom2Backdoor bq).length + 8
      exact length_encHCom2WordState_reply_stepBackdoor_le bq (hm e)
    have hs : ((subCodec n e).enc ((hm e).stepBackdoor bq).2).length ≤
        ((subCodec n e).enc (hm e)).length + (16 * (hcom2BackPort.query bq).length + 64) := by
      change (encHCom2WordState _).length ≤ (encHCom2WordState _).length + _
      have hsb := length_encHCom2WordState_stepBackdoor_le bq (hm e)
      omega
    have hu := length_finPiCodec_update_le (subCodec n) hm e _ hs
    change (true :: hcom2BackPort.reply ((hm e).stepBackdoor bq).1).length ≤
        ((finPiCodec (subCodec n)).enc hm).length +
          256 * ((true :: hcom2BackPort.query bq).length + 1) ∧
      ((finPiCodec (subCodec n)).enc (Function.update hm e ((hm e).stepBackdoor bq).2)).length ≤
        ((finPiCodec (subCodec n)).enc hm).length +
          256 * ((true :: hcom2BackPort.query bq).length + 1)
    simp only [List.length_cons]
    exact ⟨by omega, by omega⟩

/-- The parallel `sessionRouter` over `multiHComPairSubsWord n cap` admits a `PPTCertificate` with
linear per-step reply length and encoded-state growth at constant rate `256` (valid for all `n ≥ 1`,
including `n = 1` where `pairCount 1 = 0`). -/
theorem sessionRouterWord_exists_linear_cert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ d : PPTCertificate
        (fun κ C => sessionRouter C fun e => multiHComPairSubsWord n cap e κ C)
        WordInterface.empty (sessionIface n),
      ∀ (p : PPTParam n) q s y,
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((sessionRouter p.corrupted fun e =>
              multiHComPairSubsWord n cap e p.secParam p.corrupted).handle q).run s)) →
        ((sessionIface n).reply q y.1).length ≤
            ((d.codec p.secParam p.corrupted).enc s).length +
              256 * (((sessionIface n).request q).length + 1) ∧
          ((d.codec p.secParam p.corrupted).enc y.2).length ≤
            ((d.codec p.secParam p.corrupted).enc s).length +
              256 * (((sessionIface n).request q).length + 1) := by
  let d := parFinDepCert fun e =>
    (pairSubCert n hcap e).routeCorrupt (WordPort.computable_partyIndex hcomIn)
  refine ⟨d, fun p q s y hy => ?_⟩
  have hcod : d.codec p.secParam p.corrupted = finPiCodec (subCodec n) := by
    dsimp only [d]
    rw [parFinDepCert_codec]
    dsimp only [PPTCertificate.routeCorrupt, pairSubCert, subCodec]
    rfl
  rw [hcod]
  exact sessionRouterWord_step_bounds cap p q s y hy

end Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

end
