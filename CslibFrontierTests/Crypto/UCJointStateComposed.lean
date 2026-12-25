/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-end tests for plain-model joint-state UC signature composition

Ordinary `module` client using standard public imports only (zero local option overrides)
exercising `JointStateSignature.Composed`:
1. Concrete `jucSigPlainNetPort` wire-tag check (`decide`).
2. Joint non-vacuity with abstract `(S : WordSignatureScheme)` and `(hS : S.EUFCMA)`: a concrete
   non-dummy `SteadyAdversaryAdmissible` adversary (`dropTickVerifyAdv`, distinct from
   `dummyAdversary`) and interactive strict-PPT environment (`verifyRoundEnv`) admitted by
   `jucSigPlainSource 2 S` across all `C : Finset (Fin 2)` (with `ReplyCap` cap `8` for
   `sigProtocol S` uniformly in `S`), instantiating `jucSigPlain_emulatesOn_admissible_of_eufcma`
   and `jucSigPlain_dummy_witness`.
3. Unconditional execution/output-law checks on a non-cryptographic constant-output fixture (never
   assumed EUF-CMA):
   - an honest key-generation trace returning `true` with probability `1`;
   - an observed-output comparison invoking the non-dummy adversary's suppressed `.tickVerify`
     (`false` with probability `1` vs `true` with probability `1` under `dummyAdversary`);
   - regression checks for both `.tickSign` outcomes of `jucSigPlainDummySim` (`acceptsSig = true`
     clears `pendingSign` and resets `pendingSignLen` to `0`; `acceptsSig = false` preserves both).
4. Corrupt-signer (`0 ∈ C`) concrete `RuntimeBudget` realization on `dropTickVerifyAdv` and
   `verifyRoundEnv`, `ucWithinCalls` (`4`-query `verifyRoundEnv`) query bound, and `sigCutForger`
   bounds with strict oracle-PPT certification using the existential `cap` from
   `sigProtocolCap_of_noTickKeyGen`.
5. Per-session tagged EUF-CMA converse (`jucPlainForgerEnv` `9`-query bound, exact `= 1` advantage
   on `toyConstSig`, derived `(dyadicBrokenSig S 1 0).EUFCMA` and `< 1` bound from `S.EUFCMA`,
   concrete `untaggedBypassSig` honest-verifier instantiation on `dropTickVerifyAdv`), and
   parameterizable `< 1` (`1/2`) and `= 1` UC separations for `dyadicBrokenSig`.
6. Standalone `fsig_multiSession_isPPT` closed check on `fsig.multiSession (Fin 2)`:
   registers a `(κ, z)`-dependent key `z ++ List.replicate κ true` in session `0`, verifies
   session isolation against untouched session `1`, derives uniform strict-PPT closed execution
   via `fsig_multiSession_isPPT 2`, and checks distinct `(κ, z)`-dependent output laws.
7. Ideal-shared `jucSigProtocol 2` `Profile.execCut` hardening (#10521):
   - positive multi-session (`m = 2`, touching sessions `0` and `1`) `ExecCap`-admitted witness
     with `(κ, z)`-dependent key registration (`z ++ List.replicate κ true`), `(κ, z.length)`-
     dependent `requestCost` bound, and input-dependent output law
     `PMF.pure ((z ++ List.replicate κ true).headD false)` verified across distinct `z` and `κ`,
     instantiating `jucSig_execCut_dummy_witness`, `jucSig_emulatesOn_execCut_admissible`,
     `isPPT_ideal_exec_jucSig_execCut`, and `isPPT_real_exec_jucSig_execCut`;
   - negative `C = {0, 1}` self-echoing witness (`fsigEchoDoublingSim` against `silentUnitAdv`)
     passing uncapped `jucSigSource 2` to `jucSigTarget 2 Unit Unit` (`Profile.all`)
     as a valid `Computational.Witness` with advantage `0`, yet violating `ProtocolCap` on
     `fsig.multiSession (Fin 2)` and rejected by `jucSigExecCutTarget`.
-/

namespace CslibFrontierTests.Crypto.UCJointStateComposed

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Shared private test fixtures -/

private def toyConstSig : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := (ComputableInPolyTime.const []).isPPTOn
  verify_polyTime := ComputableInPolyTime.const true
  verify_sign _ _ _ _ _ _ _ := rfl

private def dropTickVerifyAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ =>
  { State := PUnit
    init := pure ()
    handle
      | .inr (.inr (.inr .tickVerify)) => fun s => pure (.inr (.inr (.inr ())), s)
      | q => fun s => do
        let r ← ProbOracleComp.query (spec := netSpec (JucPlainRoutedQ 2) JucPlainRoutedR) q
        pure (r, s) }

private def keyGenRoundEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inr (.inr (.inr .tickKeyGen))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
  let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
  pure out.isSome

private def verifyRoundEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.submit 1 0))))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inr (.inr (.inr .tickVerify))))
  let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))
  pure out.isSome

/-! ### 1. Wire-port prefix tags -/

example :
    ((jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickKeyGen)))).take 3 =
      [true, true, true] := by
  decide

/-! ### 2. Joint non-vacuity with abstract `(S : WordSignatureScheme)` and `S.EUFCMA` -/

private theorem dropTickVerifyAdv_ne_dummy :
    dropTickVerifyAdv ≠ dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR := by
  intro h
  have hq := congrArg (fun A => ProbOracleComp.sample (A 0 ∅).init >>= fun s =>
    Prod.fst <$> ((A 0 ∅).handle (.inr (.inr (.inr .tickVerify)))).run s) h
  simp only [dropTickVerifyAdv, dummyAdversary, ProbOracleComp.sample_pure, pure_bind] at hq
  exact nomatch hq

private theorem dropTickVerifyAdv_isPPT :
    dropTickVerifyAdv.IsPPT (jucSigPlainNetPort 2) (jucSigPlainNetPort 2) := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const []).isPPTOn
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    handle := ?_
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx; exact le_rfl }⟩
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hw : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
      E encBits := by unfold E encHandlerCall; fun_prop
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) E encUnary := by
    unfold E encHandlerCall; fun_prop
  have hdec := (jucSigPlainNetPort 2).queryDecoder.computableInPolyTime.comp hw
  let htv := (jucSigPlainNetPort 2).query (.inr (.inr (.inr .tickVerify)))
  have hisTv : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        decide ((jucSigPlainNetPort 2).query
          ((jucSigPlainNetPort 2).queryDecoder.decode x.2.1.2) = htv)) E encBool :=
    (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encProd encBits encBits) encBool).comp (hdec.encoding_comp.prod (.const htv))
  have hdrop : IsOraclePPTOn (Operation := Unit) E (encProd encBits encBits) (fun _ =>
      pure ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ()))), [])) :=
    (ComputableInPolyTime.const
      ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ()))), [])).isOraclePPTOn
  have hfwd : IsOraclePPTOn (Operation := Unit) E (encProd encBits encBits) _ :=
    (IsOraclePPTOn.query_take () hdec.encoding_comp hlim).map
      (((jucSigPlainNetPort 2).replyDecoder.computableInPolyTime.encoding_comp).prod
        (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)))
  exact (IsOraclePPTOn.cond hisTv hdrop hfwd).congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [wordHandle, punitWordCodec, ProbOracleComp.lowerWith, htv, Function.comp_def]
    rcases x with ⟨p, ⟨⟨⟩, w⟩, sw⟩
    rcases hq : (jucSigPlainNetPort 2).queryDecoder.decode w with
      pr | jq | (sp | (_ | _ | _))
    case inr.inr.inr.tickVerify =>
      have hdec : (WordInterface.net (jucSigPlainNetPort 2)).decodeQuery () w =
          .inr (.inr (.inr .tickVerify)) := hq
      rw [hdec]; dsimp only [dropTickVerifyAdv, StateT.run]
      simp only [ProbOracleComp.simulate_pure, decide_true, ↓reduceIte]; rfl
    all_goals
      rw [ite_eq_right_iff.mpr fun heq => by
        have := (jucSigPlainNetPort 2).query.injective (of_decide_eq_true heq); cases this]
      have hdec : (WordInterface.net (jucSigPlainNetPort 2)).decodeQuery () w = _ := hq
      rw [hdec]; dsimp only [dropTickVerifyAdv, StateT.run]
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, WordInterface.lowerQuery, WordInterface.net,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      have hmb : ∀ {α β γ : Type} (f : β → γ) (p : FunctionOracleComp Unit α) (g : α → β),
          @bind (FunctionOracleComp Unit) PFunctor.FreeM.instMonad.toBind _ _ p
            (fun x => pure (f (g x))) =
          f <$> (p >>= fun x => pure (g x)) := fun f p g => by simp
      exact hmb (fun result : JucPlainRoutedR × PUnit =>
        ((jucSigPlainNetPort 2).reply result.1, punitWordCodec.enc result.2)) _
        (fun x : List Bool =>
          ((jucSigPlainNetPort 2).replyDecoder.decode (List.take p.replyBound x), ()))

private theorem dropTickVerifyAdv_admissible :
    SteadyAdversaryAdmissible (jucSigPlainNetPort 2) (jucSigPlainNetPort 2) dropTickVerifyAdv where
  steady := by
    obtain ⟨a⟩ := dropTickVerifyAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ req =>
      ((jucSigPlainNetPort 2).query ((jucSigPlainNetPort 2).queryDecoder.decode req)).length + 1,
    (ComputableInPolyTime.length_bits.comp
      ((jucSigPlainNetPort 2).queryDecoder.computableInPolyTime.encoding_comp.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits))).unary_add'
      (ComputableInPolyTime.const 1),
    fun _ req _ => by
      rcases hq : (jucSigPlainNetPort 2).queryDecoder.decode req with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify =>
        exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      all_goals
        refine (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _)
          (fun _ => OracleComp.IsCostBounded.pure _ 0)).mono ?_
        simp only [WordInterface.requestCost, WordInterface.net, Sum.elim_inr,
          Nat.add_zero, hq, le_rfl]⟩

private theorem dropTickVerifyAdv_cap (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucPlainRoutedQ 2) JucPlainRoutedR) :
    Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainNetPort 2) dropTickVerifyAdv C Z := by
  apply Computational.ReplyCap.of_global
  obtain ⟨B, hB, hfit⟩ := WordInterface.exists_polyBounded_reply_take (n := 2)
    (WordInterface.net (jucSigPlainNetPort 2))
  refine Machine.IsReplyBounded.liftRight (iL := WordInterface.net (jucPartyPort 2))
    ⟨fun p => B p + 3, hB.add (.const 3), fun p q s x hx => ?_⟩
  rcases q with pr | jq | (sp | (_ | _ | _))
  case inr.inr.inr.tickVerify =>
    dsimp only [dropTickVerifyAdv, StateT.run, ProbOracleComp.lowerWith] at hx
    rw [ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    have h3 : ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))).length = 3 := rfl
    change ((jucSigPlainNetPort 2).reply (.inr (.inr (.inr ())))).length ≤ B p + 3; omega
  all_goals
    dsimp only [dropTickVerifyAdv, StateT.run, ProbOracleComp.lowerWith] at hx
    have hx1 : x ∈ OracleComp.support
        (((WordInterface.net (jucSigPlainNetPort 2)).lowerQuery p.replyBound _) >>=
          fun r => ProbOracleComp.simulate
            ((WordInterface.net (jucSigPlainNetPort 2)).lowerQuery p.replyBound)
            (pure (r, ()))) :=
      (congrArg (fun prog => x ∈ OracleComp.support prog)
        ((ProbOracleComp.simulate_bind _ _ _).trans
          (congrArg (fun q => q >>= _) (ProbOracleComp.simulate_query _ _)))).mp hx
    obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx1
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    exact (hfit p _ w).trans (Nat.le_add_right _ _)

private theorem verifyRoundEnv_isPPT :
    verifyRoundEnv.IsPPT (jucPartyPort 2) (jucSigPlainNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq : ∀ (q : Fin 2 × SubSessionInput (Fin 2) SigInput ⊕ JucPlainRoutedQ 2),
      IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
        (fun e => List.take e.replyBound <$> ProbOracleComp.query (iE.channel q, iE.request q)) :=
    fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
  have seq : ∀ {γ : Type} {encOut : γ ↪ List Bool}
      (p₁ : EnvParam → FunctionOracleComp iE.Channel (List Bool))
      (p₂ : EnvParam → FunctionOracleComp iE.Channel γ),
      IsOraclePPTOn encEnvParam encBits p₁ → IsOraclePPTOn encEnvParam encOut p₂ →
      IsOraclePPTOn encEnvParam encOut (fun e => p₁ e >>= fun _ => p₂ e) :=
    fun _ p₂ h₁ h₂ => h₁.bind_with (second := fun e _ => p₂ e) (h₂.preprocess (.fst _ _))
  have hres : ComputableInPolyTime
      (fun w => ((jucPartyPort 2).replyDecoder.decode w).isSome) encBits encBool :=
    (jucPartyPort 2).replyDecoder.computableInPolyTime.optionIsSome
  exact (seq _ _ (hq (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩)))
    (seq _ _ (hq (.inr (.inr (.inl (.submit 1 0)))))
    (seq _ _ (hq (.inr (.inr (.inr (.inr .tickVerify)))))
    ((hq (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))).map hres)))).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [verifyRoundEnv, iE, ProbOracleComp.lowerWith,
        WordInterface.lowerQuery, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        Function.comp_def, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      refine (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
        (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
          (bind_map_left (m := PFunctor.FreeM _) _ _ _).trans (bind_congr fun _ =>
            (Functor.map_map (f := PFunctor.FreeM _) _ _ _).trans
              (map_eq_bind_pure_comp (PFunctor.FreeM _) _ _))))

private theorem repliesFitOn_of_inv_queries {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (iE : WordInterface E) (b L : ℕ)
    (qPred : ιE → Prop) (inv : M.State → Prop)
    (step : ∀ q s (x : E q × M.State), qPred q → inv s →
      x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      (iE.reply q x.1).length ≤ L ∧ inv x.2)
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp E α) (hqs : prog.QueriesSatisfy qPred)
    (s0 : M.State) (h0 : inv s0) (s : State) :
    RepliesFitOn M iI iE b L oracle prog s0 s := by
  induction prog generalizing s0 s with
  | pure a => exact .pure a s0 s
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hqs
    cases op with
    | inl _ => exact .coin fun a => ih a (hqs.2 a) s0 h0 s
    | inr q =>
      exact .query
        (fun x hx => (step q s0 x.1 hqs.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).1)
        (fun x hx => ih x.1.1 (hqs.2 x.1.1) x.1.2
          (step q s0 x.1 hqs.1 h0 (ProbOracleComp.mem_support_of_mem oracle hx)).2 x.2)

private theorem sigProtocolCap_of_noTickKeyGen (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hno : ∀ κ z, (Z κ z).QueriesSatisfy (· ≠ .inr (.inr .tickKeyGen))) :
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C Z := by
  refine ⟨fun _ => 8, ComputableInPolyTime.const 8, fun e _ o sO s0 hs0 => ?_⟩
  let inv : (corruptRouter C (sigProtocol S e.secParam C)).State → Prop :=
    fun s => s.2.2 = false ∧ s.1.sigOut = none
  have hinit : inv s0 := by
    simp only [corruptRouter, sigProtocol, HybridFunctionality.close,
      HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp,
      ProbComp.eval_bind, ProbComp.eval_pure] at hs0
    obtain ⟨_, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs0
    obtain ⟨_, _, h1'⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨_, h2a, h2b⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    rw [PMF.mem_support_pure_iff] at h1' h2a
    have h2b' : (s0 : SigSlots × (List Bool × List Bool) × Bool) = _ :=
      (PMF.mem_support_pure_iff _ _).mp h2b
    subst h1' h2a
    exact ⟨congrArg (fun x => x.2.2) h2b', congrArg (fun x => x.1.sigOut) h2b'⟩
  have hon : ∀ (slots : SigSlots), slots.sigOut = none → ∀ (i : Fin 2) (inp : SigInput),
      let r := slots.onInput none i inp
      (sigPartyPort.reply r.1).length ≤ 7 ∧ r.2.sigOut = none := by
    intro slots hsig i inp
    have hsi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hvo : (sigPartyPort.reply (Option.map SigOutput.verified slots.verifyOut)).length ≤ 7 := by
      cases slots.verifyOut with | none => decide | some b => cases b <;> decide
    rcases hsi with rfl | rfl <;> rcases inp with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
      simp only [SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, hsig,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
    all_goals try split_ifs
    all_goals try dsimp only
    all_goals exact ⟨by first | exact hvo | decide, by first | exact hsig | rfl | trivial⟩
  refine repliesFitOn_of_inv_queries (corruptRouter C (sigProtocol S e.secParam C))
    WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound 8
    (· ≠ .inr (.inr .tickKeyGen)) inv (fun q st x hq hinv hx => ?_) o (Z e.secParam e.aux)
    (hno e.secParam e.aux) s0 hinit sO
  rcases st with ⟨slots, keys, reg⟩
  rcases hinv with ⟨rfl, hsig⟩
  have hnone : (sigPartyPort.reply none).length ≤ 8 := by decide
  have hunit : (sigRealNetPort.reply (.inr ())).length ≤ 8 := by decide
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | tk)
  · by_cases hc : i ∈ C
    · simp only [corruptRouter, hc, ↓reduceIte, StateT.run, ProbOracleComp.lowerWith] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hnone, rfl, hsig⟩
    · simp only [corruptRouter, hc, ↓reduceIte, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
        Functor.map, ProbOracleComp.lowerWith, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_pure, pure_bind] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      have ⟨hl, hs'⟩ := hon slots hsig i inp
      exact ⟨by change (sigPartyPort.reply (slots.onInput none i inp).1).length ≤ 8; omega,
        rfl, hs'⟩
  · by_cases hc : i ∈ C
    · simp only [corruptRouter, routeNet, hc, ↓reduceIte, sigProtocol, HybridFunctionality.close,
        HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
        Functor.map, StateT.map, ProbOracleComp.lowerWith, Machine.runFrom_bind,
        Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      have ⟨hl, hs'⟩ := hon slots hsig i inp
      exact ⟨by change (false :: sigPartyPort.reply (slots.onInput none i inp).1).length ≤ 8
                simp only [List.length_cons]; omega, rfl, hs'⟩
    · simp only [corruptRouter, routeNet, hc, ↓reduceIte, StateT.run,
        ProbOracleComp.lowerWith] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      exact ⟨by change (false :: sigPartyPort.reply none).length ≤ 8; decide, rfl, hsig⟩
  · cases tk with
    | tickKeyGen => exact (hq rfl).elim
    | tickSign =>
      cases hp : slots.pendingSign <;>
        · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
            HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
            Functor.map, StateT.map, hp, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith,
            Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hunit, rfl, hsig⟩
    | tickVerify =>
      cases hp : slots.pendingVerify <;>
        · simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
            HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run,
            Functor.map, StateT.map, hp, ProbOracleComp.lowerWith, Machine.runFrom_bind,
            Machine.runFrom_query, Machine.runFrom_pure, pure_bind] at hx
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact ⟨hunit, rfl, hsig⟩

private theorem interpret_queriesSatisfy {ι₁ ι₂ α : Type} {O₁ : ι₁ → Type} {O₂ : ι₂ → Type}
    {p₁ : ι₁ → Prop} {p₂ : ι₂ → Prop} {handler : ∀ q, OracleComp O₂ (O₁ q)}
    (h : ∀ q, p₁ q → (handler q).QueriesSatisfy p₂) {prog : OracleComp O₁ α}
    (hprog : prog.QueriesSatisfy p₁) : (OracleComp.interpret handler prog).QueriesSatisfy p₂ := by
  induction prog with
  | pure a => exact OracleComp.QueriesSatisfy.pure a
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    change (OracleComp.interpret handler (OracleComp.query q >>= cont)).QueriesSatisfy p₂
    rw [OracleComp.interpret_bind, OracleComp.interpret_query]
    exact (h q hq).bind fun a => ih a (hcont a)

private theorem runFrom_queriesSatisfy_of_handle {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (pE : ιE → Prop) (pI : ιI → Prop)
    (hstep : ∀ q s, pE q → ((M.handle q).run s).QueriesSatisfy pI)
    (prog : ProbOracleComp E α) (hprog : prog.QueriesSatisfy pE) (s : M.State) :
    (M.runFrom prog s).QueriesSatisfy pI := by
  induction prog generalizing s with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | liftBind op cont ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hprog
    cases op with
    | inl k =>
      change (M.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) s).QueriesSatisfy pI
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun u => ih u (hprog.2 u) s
    | inr q =>
      change (M.runFrom (ProbOracleComp.query q >>= cont) s).QueriesSatisfy pI
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      exact (hstep q s hprog.1).bind fun y => ih y.1 (hprog.2 y.1) y.2

private theorem verifyRoundEnv_inner_noTickKeyGen (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool)
    (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
      (JucPlainRoutedQ 2) JucPlainRoutedR)
    (hA : ∀ q s, q ≠ .inr (.inr (.inr .tickKeyGen)) →
      ((A κ C |>.handle q).run s).QueriesSatisfy (· ≠ .inr (.inr (.inr .tickKeyGen)))) :
    (Computational.innerTester (jucSigHybrid 2) C A verifyRoundEnv κ z).QueriesSatisfy
      (· ≠ .inr (.inr .tickKeyGen)) := by
  have hEnv : (verifyRoundEnv κ z).QueriesSatisfy
      (· ≠ .inr (.inr (.inr (.inr .tickKeyGen)))) :=
    (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
        (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
          (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ =>
            OracleComp.QueriesSatisfy.pure _
  have hAbs : (absorbAdversary C A verifyRoundEnv κ z).QueriesSatisfy
      (· ≠ .inr (.inr (.inr (.inr .tickKeyGen)))) := by
    simp only [absorbAdversary, Machine.link]
    refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun s =>
      (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
    refine runFrom_queriesSatisfy_of_handle _ _ _ (fun q s hq => ?_) _ hEnv s
    rcases q with pq | nq
    · simp only [liftAdversary, Machine.liftRight, StateT.run, ProbOracleComp.QueriesSatisfy]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))))
          (fun h => by cases h))
    · have hnq : nq ≠ .inr (.inr (.inr .tickKeyGen)) := fun h => hq (congrArg Sum.inr h)
      have hqs := hA nq s hnq
      dsimp only [liftAdversary, Machine.liftRight, StateT.run, Machine.liftRightProgram]
      refine interpret_queriesSatisfy (fun op hop => ?_) hqs
      cases op with
      | inl k => exact OracleComp.QueriesSatisfy.query (q := Sum.inl k) trivial
      | inr r => exact ProbOracleComp.QueriesSatisfy.query fun he => hop (Sum.inr.inj he)
  have hparty : ∀ {α : Type} (prog : ProbOracleComp (partySpec 2 SigInput SigOutput) α),
      (liftParty (NetQ := RoutedNetQ 2 SigInput SigNetQ) (NetR := RoutedNetR SigOutput Unit)
        prog).QueriesSatisfy (· ≠ .inr (.inr .tickKeyGen)) := fun prog =>
    interpret_queriesSatisfy (fun op _ => by
      cases op with
      | inl k => exact OracleComp.QueriesSatisfy.query (q := Sum.inl k) trivial
      | inr _ =>
        exact ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr SigNetQ.tickKeyGen))
          (fun h => by cases h))
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog)
  simp only [Computational.innerTester, absorbHybrid, Machine.link]
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun s =>
    (OracleComp.queriesSatisfy_map_iff _ _).mpr ?_
  refine runFrom_queriesSatisfy_of_handle _ _ _ (fun q s hq => ?_) _ hAbs s
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | t | nq)
  · dsimp only [routeCorrupt]; split_ifs
    · exact OracleComp.QueriesSatisfy.pure _
    · exact hparty _
  · dsimp only [routeCorrupt, routeNet]; split_ifs
    · exact (hparty _).bind fun _ => OracleComp.QueriesSatisfy.pure _
    · exact OracleComp.QueriesSatisfy.pure _
  · exact (hparty _).bind fun _ => OracleComp.QueriesSatisfy.pure _
  · dsimp only [routeCorrupt, routeNet, hybridWrap, StateT.run, Functor.map, StateT.map,
      liftM, monadLift, MonadLift.monadLift, StateT.lift]
    have hnq : nq ≠ .inr .tickKeyGen := fun h => hq (by rw [h])
    refine (((OracleComp.queriesSatisfy_map_iff _ _).mpr ?_).bind fun _ =>
      OracleComp.QueriesSatisfy.pure _).bind fun _ => OracleComp.QueriesSatisfy.pure _
    exact ProbOracleComp.QueriesSatisfy.query
      (p := fun q => q ≠ Sum.inr (Sum.inr SigNetQ.tickKeyGen))
      fun h => hnq (Sum.inr.inj h)

/-- Joint non-vacuity with abstract `(S : WordSignatureScheme)` and `S.EUFCMA`: across all four
static corruption sets `C`, there exist an eligible non-dummy adversary `A` and an interactive
strict-PPT environment `Z` admitted by `jucSigPlainSource 2 S` for both `A` and `dummyAdversary`,
yielding concrete `Computational.Close` witnesses from
`jucSigPlain_emulatesOn_admissible_of_eufcma` and `jucSigPlain_dummy_witness`. -/
public theorem jucSigPlain_joint_nonvacuity_of_eufcma (S : WordSignatureScheme) (hS : S.EUFCMA)
    (C : Finset (Fin 2)) :
    ∃ (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit)
        (JucPlainRoutedQ 2) JucPlainRoutedR)
      (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucPlainRoutedQ 2) JucPlainRoutedR),
      A ≠ dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR ∧
      (∃ T, Computational.Witness (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigPlainSource 2 S (jucSigPlainNetPort 2)) (jucSigTarget 2 _ _)
          (jucSigPlainProtocol 2 S) (fsig.multiSession (Fin 2)).toProtocol A T ∧
        Computational.Close
          (exec (jucSigPlainProtocol 2 S) A C Z)
          (exec (fsig.multiSession (Fin 2)).toProtocol T C Z)) ∧
      Computational.Close
        (exec (jucSigPlainProtocol 2 S) (dummyAdversary 2 _ _) C Z)
        (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigPlainDummySim 2 S) C Z) := by
  have hDropElig : (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Eligible
      (jucSigPlainNetPort 2) dropTickVerifyAdv :=
    ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  have hDropTests : (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Tests
      (jucPartyPort 2) (jucSigPlainNetPort 2) dropTickVerifyAdv C verifyRoundEnv :=
    ⟨verifyRoundEnv_isPPT, dropTickVerifyAdv_cap C verifyRoundEnv,
      sigProtocolCap_of_noTickKeyGen S C _ fun κ z =>
        verifyRoundEnv_inner_noTickKeyGen C κ z dropTickVerifyAdv fun q _ hq => by
          rcases q with pr | jq | (sp | (_ | _ | _))
          case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
          all_goals
            exact (ProbOracleComp.QueriesSatisfy.query
              (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
              fun _ => OracleComp.QueriesSatisfy.pure _⟩
  have hDumCap : Computational.AdversaryCap (jucPartyPort 2) (jucSigPlainNetPort 2)
      (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C verifyRoundEnv := by
    apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (jucPartyPort 2) (jucSigPlainNetPort 2))
  have hDumTests : (jucSigPlainSource 2 S (jucSigPlainNetPort 2)).Tests
      (jucPartyPort 2) (jucSigPlainNetPort 2) (dummyAdversary 2 _ _) C verifyRoundEnv :=
    ⟨verifyRoundEnv_isPPT, hDumCap,
      sigProtocolCap_of_noTickKeyGen S C _ fun κ z =>
        verifyRoundEnv_inner_noTickKeyGen C κ z (dummyAdversary 2 _ _) fun q _ hq =>
          (ProbOracleComp.QueriesSatisfy.query
            (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
            fun _ => OracleComp.QueriesSatisfy.pure _⟩
  obtain ⟨T, hTwit⟩ :=
    jucSigPlain_emulatesOn_admissible_of_eufcma 2 S hS (jucSigPlainNetPort 2)
      dropTickVerifyAdv hDropElig
  exact ⟨dropTickVerifyAdv, verifyRoundEnv, dropTickVerifyAdv_ne_dummy,
    ⟨T, hTwit, hTwit.close C verifyRoundEnv hDropTests⟩,
    (jucSigPlain_dummy_witness 2 S hS).close C verifyRoundEnv hDumTests⟩

/-! ### 3. Unconditional execution/output-law checks & `.tickSign` accept/reject regressions -/

example :
    let eAcc : SigState := { signerCorrupt := false, vk := some [], pendingSign := some [true] }
    let eRej : SigState :=
      { signerCorrupt := false, vk := some [], pendingSign := some [true],
        verifyTable := [(false, [], [true], [])] }
    -- (a) Honest key-generation trace produces `true` with probability 1.
    (exec (jucSigPlainProtocol 2 toyConstSig)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅
        keyGenRoundEnv 0 []).eval true = 1 ∧
    -- (b) Observed output on suppressed `.tickVerify`: `false` vs `true`.
    (exec (jucSigPlainProtocol 2 toyConstSig) dropTickVerifyAdv ∅
        verifyRoundEnv 0 []).eval false = 1 ∧
    (exec (jucSigPlainProtocol 2 toyConstSig)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) ∅
        verifyRoundEnv 0 []).eval true = 1 ∧
    -- (c) `jucSigPlainDummySim` `.tickSign` acceptance clears `pendingSign` and `pendingSignLen`.
    ((jucSigPlainDummySim 2 toyConstSig 0 ∅).handle (.inr (.inr (.inr .tickSign)))).run
        ⟨eAcc, [], [], 2⟩ =
      pure (.inr (.inr (.inr ())),
        ⟨{ signerCorrupt := false, vk := some [], pendingSign := none, sigOut := some [],
            signedPairs := [([], [true])] }, [], [], 0⟩) ∧
    -- (d) `jucSigPlainDummySim` `.tickSign` rejection preserves `pendingSign` and `pendingSignLen`.
    ((jucSigPlainDummySim 2 toyConstSig 0 ∅).handle (.inr (.inr (.inr .tickSign)))).run
        ⟨eRej, [], [], 2⟩ =
      pure (.inr (.inr (.inr ())), ⟨eRej, [], [], 2⟩) := by
  intro eAcc eRej
  let P0 := corruptRouter (∅ : Finset (Fin 2)) (jucSigPlainProtocol 2 toyConstSig 0 ∅)
  let mkSt : JucState 2 → SigSlots → Bool → P0.State :=
    fun j sl reg => (j, sl, (([], []), reg))
  have hP0_init : P0.init = pure (mkSt {} {} false) := by
    simp only [P0, mkSt, corruptRouter, jucSigPlainProtocol, compose, jucSigHybrid, sigProtocol,
      HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid, sigResource,
      toyConstSig, Machine.comp, pure_bind]
    rfl
  have hstep : ∀ {α : Type} (q : Fin 2 × SubSessionInput (Fin 2) SigInput ⊕ JucPlainRoutedQ 2)
      (k : _ → ProbOracleComp _ α) (s : P0.State) (r) (s' : P0.State),
      (P0.handle q).run s = pure (r, s') →
      P0.runFrom (ProbOracleComp.query q >>= k) s = P0.runFrom (k r) s' :=
    fun q k s r s' h => by rw [Machine.runFrom_bind, Machine.runFrom_query, h, pure_bind]
  have hclose : ∀ {Q R : Type}
      (A : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
      (env : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Q R)
      (prog : ProbOracleComp _ Bool) (b : Bool) (sf : P0.State),
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (A 0 ∅)).link (env 0 []) = prog →
      P0.runFrom prog (mkSt {} {} false) = pure (b, sf) →
      (exec (jucSigPlainProtocol 2 toyConstSig) A ∅ env 0 []).eval b = 1 := by
    intro Q R A env prog b sf hA hP
    rw [exec, execMachine, Machine.run, Machine.link_comp, hA, Machine.link, hP0_init]
    change (Machine.closeProgram (ProbOracleComp.sample (pure (mkSt {} {} false)) >>= fun s =>
      Prod.fst <$> P0.runFrom prog s)).eval b = 1
    rw [ProbOracleComp.sample_pure, pure_bind, hP, map_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, PMF.pure_apply_self]
  have hDumLink : ∀ (env : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (JucPlainRoutedQ 2) JucPlainRoutedR),
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR 0 ∅)).link (env 0 []) =
        env 0 [] := fun env => by
    simp [dummyAdversary, liftAdversary, Machine.liftRight_id, Machine.link_id]
  have hDropLink :
      (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
        (dropTickVerifyAdv 0 ∅)).link (verifyRoundEnv 0 []) = (do
          let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))
          let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inr (.inr (.inl (.submit 1 0))))
          let out : Option SigOutput ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
            (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .pollVerify⟩))
          pure out.isSome) := by
    let D := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
      (dropTickVerifyAdv 0 ∅)
    let u0 : D.State := ()
    have hD1 : ∀ (q : Fin 2 × SubSessionInput (Fin 2) SigInput),
        (D.handle (Sum.inl q)).run u0 =
          (fun r => (r, u0)) <$> ProbOracleComp.query (Sum.inl q) := fun _ => rfl
    have hD2 : (D.handle (Sum.inr (.inr (.inl (.submit 1 0))))).run u0 =
        (fun r => (r, u0)) <$> ProbOracleComp.query (Sum.inr (.inr (.inl (.submit 1 0)))) := by
      dsimp only [D, u0, liftAdversary, Machine.liftRight, Machine.liftRightProgram,
        dropTickVerifyAdv, StateT.run, ProbOracleComp.query]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      simp only [OracleComp.interpret_pure]
      exact (map_eq_bind_pure_comp _ _ _).symm
    have hD3 : (D.handle (Sum.inr (.inr (.inr (.inr .tickVerify))))).run u0 =
        pure (.inr (.inr (.inr ())), u0) := by
      simp [D, u0, liftAdversary, Machine.liftRight, Machine.liftRightProgram, dropTickVerifyAdv,
        StateT.run, OracleComp.interpret_pure]
    change Prod.fst <$> (ProbOracleComp.sample (pure u0) >>= fun s =>
      D.runFrom (verifyRoundEnv 0 []) s) = _
    rw [ProbOracleComp.sample_pure, pure_bind]
    dsimp only [verifyRoundEnv]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD1, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD2, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD3, pure_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_query, hD1, bind_map_left, map_bind]
    refine bind_congr fun _ => ?_
    rw [Machine.runFrom_pure, map_pure]
  have hP0_party : ∀ (i : Fin 2) (req : SubSessionInput (Fin 2) SigInput)
      (j : JucState 2) (sl : SigSlots) (reg : Bool),
      (P0.handle (.inl (i, req))).run (mkSt j sl reg) =
        let r1 := sl.onInput (if reg then some ([] : List Bool) else none) i (sigPoll i)
        let r2 := j.onParty r1.1 i req
        pure (r2.1, mkSt r2.2 r1.2 reg) := by
    intro i req j sl reg
    simp only [P0, mkSt, corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid,
      sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
      sigResource, toyConstSig, Machine.comp, StateT.run, liftParty,
      Finset.notMem_empty, ↓reduceIte]
    rfl
  have hP0_tickKG : ∀ (j : JucState 2) (sl : SigSlots),
      sl.keyGenPending = true →
      (P0.handle (.inr (.inr (.inr (.inr .tickKeyGen))))).run (mkSt j sl false) =
        pure (.inr (.inr (.inr ())), mkSt j { sl with keyGenPending := false } true) := by
    rintro j ⟨_, ps, so, pv, vo⟩ rfl; rfl
  have hP0_tickVer : ∀ (j : JucState 2) (sl : SigSlots) (trip : List Bool × List Bool × List Bool),
      sl.pendingVerify = some trip →
      (P0.handle (.inr (.inr (.inr (.inr .tickVerify))))).run (mkSt j sl false) =
        pure (.inr (.inr (.inr ())),
          mkSt j { sl with pendingVerify := none, verifyOut := some true } false) := by
    rintro j ⟨kg, ps, so, _, vo⟩ trip rfl; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 0 ⟨0, .keyGen⟩).2
    let j1' : JucState 2 := j1.fetchKey none 0 none
    let j2 : JucState 2 := j1'.fetchKey none 0 (some [])
    let j3 : JucState 2 := (j2.onParty none 0 ⟨0, .pollKey⟩).2
    refine hclose (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) keyGenRoundEnv
      (keyGenRoundEnv 0 []) true (mkSt j3 {} true) (hDumLink keyGenRoundEnv) ?_
    have hk1 : (P0.handle (.inr (.inr (.inl (.key 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j1' { keyGenPending := true } false) := rfl
    have hk2 : (P0.handle (.inr (.inr (.inl (.key 0))))).run (mkSt j1' {} true) =
        pure (.inr (.inl ()), mkSt j2 {} true) := rfl
    have hp3 : (P0.handle (.inl (0, ⟨0, .pollKey⟩))).run (mkSt j2 {} true) =
        pure (some (.key []), mkSt j3 {} true) := rfl
    dsimp only [keyGenRoundEnv]
    rw [hstep _ _ _ _ _ (hP0_party 0 ⟨0, .keyGen⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hk1, hstep _ _ _ _ _ (hP0_tickKG j1' _ rfl),
      hstep _ _ _ _ _ hk2, hstep _ _ _ _ _ hp3]
    exact Machine.runFrom_pure _ _ _
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 1 ⟨0, .verify [] [] []⟩).2
    let j2 : JucState 2 :=
      { j1 with side := Function.update j1.side 1 { j1.side 1 with active := some 0 } }
    let sl2 : SigSlots := { pendingVerify := some ([], tagSession (0 : Fin 2) [], []) }
    let j3 : JucState 2 := (j2.onParty none 1 ⟨0, .pollVerify⟩).2
    refine hclose dropTickVerifyAdv verifyRoundEnv _ false (mkSt j3 sl2 false) hDropLink ?_
    have hs1 : (P0.handle (.inr (.inr (.inl (.submit 1 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j2 sl2 false) := rfl
    have hp2 : (P0.handle (.inl (1, ⟨0, .pollVerify⟩))).run (mkSt j2 sl2 false) =
        pure (none, mkSt j3 sl2 false) := rfl
    rw [hstep _ _ _ _ _ (hP0_party 1 ⟨0, .verify [] [] []⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hs1, hstep _ _ _ _ _ hp2]
    exact Machine.runFrom_pure _ _ _
  · let j1 : JucState 2 := (({} : JucState 2).onParty none 1 ⟨0, .verify [] [] []⟩).2
    let j2 : JucState 2 :=
      { j1 with side := Function.update j1.side 1 { j1.side 1 with active := some 0 } }
    let sl2 : SigSlots := { pendingVerify := some ([], tagSession (0 : Fin 2) [], []) }
    let sl3 : SigSlots := { verifyOut := some true }
    let j3 : JucState 2 := (j2.onParty (some (.verified true)) 1 ⟨0, .pollVerify⟩).2
    refine hclose (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR) verifyRoundEnv
      (verifyRoundEnv 0 []) true (mkSt j3 sl3 false) (hDumLink verifyRoundEnv) ?_
    have hs1 : (P0.handle (.inr (.inr (.inl (.submit 1 0))))).run (mkSt j1 {} false) =
        pure (.inr (.inl ()), mkSt j2 sl2 false) := rfl
    have hp2 : (P0.handle (.inl (1, ⟨0, .pollVerify⟩))).run (mkSt j2 sl3 false) =
        pure (some (.verified true), mkSt j3 sl3 false) := rfl
    dsimp only [verifyRoundEnv]
    rw [hstep _ _ _ _ _ (hP0_party 1 ⟨0, .verify [] [] []⟩ {} {} false)]
    change P0.runFrom _ (mkSt j1 {} false) = _
    rw [hstep _ _ _ _ _ hs1, hstep _ _ _ _ _ (hP0_tickVer j2 sl2 _ rfl)]
    change P0.runFrom _ (mkSt j2 sl3 false) = _
    rw [hstep _ _ _ _ _ hp2]
    exact Machine.runFrom_pure _ _ _
  · simp [jucSigPlainDummySim, jucSigSim, toyConstSig, eAcc, StateT.run, subReply,
      signRequest, sigRoutedNet_inr, fsigOnBackdoor, SigState.acceptsSig, lookupVerify,
      jucForward, untagSession, splitSessionTag, ProbOracleComp.sample_pure]
  · simp [jucSigPlainDummySim, jucSigSim, toyConstSig, eRej, StateT.run, subReply,
      signRequest, sigRoutedNet_inr, fsigOnBackdoor, SigState.acceptsSig, lookupVerify,
      jucForward, ProbOracleComp.sample_pure]

section

open Computational NNReal

/-! ### 4. Corrupt-signer and honest-signer concrete bounds -/

example :
    -- (a) Corrupt-signer (`0 ∈ {0}`) concrete `RuntimeBudget` instantiation on `dropTickVerifyAdv`
    -- and `verifyRoundEnv`, plus exact `0`-error execution and `IndistinguishableWithin`.
    ∃ sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR,
      Game.advantage
        (sampled (exec (jucSigPlainProtocol 2 toyConstSig) dropTickVerifyAdv {0} verifyRoundEnv)
          (fun _ => pure []) 0)
        (sampled (exec (fsig.multiSession (Fin 2)).toProtocol sim {0} verifyRoundEnv)
          (fun _ => pure []) 0) = 0 := by
  obtain ⟨sim, hw⟩ := jucSigPlain_corrupt_concreteEmulates_runtime 2 toyConstSig
    (jucSigPlainNetPort 2) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) dropTickVerifyAdv
    ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  obtain ⟨bR, -, hminR, hWinR⟩ := exists_polyRuntimeSchedule verifyRoundEnv_isPPT
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn (fun _ => 0)
    ⟨0, Filter.Eventually.of_forall fun _ => by simp⟩
  have hle := hw.bound 0 (bR 0) {0} verifyRoundEnv (fun _ => pure [])
    ⟨by simp [jucSigPlainCorruptSource], hminR 0, hWinR 0⟩
  exact ⟨sim, le_antisymm (by simpa only [Pi.zero_apply] using hle) bot_le⟩

example (S : WordSignatureScheme) :
    -- (b) Honest-signer (`0 ∉ ∅`) `ucWithinCalls` (`4`-query `verifyRoundEnv`) bound and
    -- existential `cap` from `sigProtocolCap_of_noTickKeyGen` feeding both
    -- `advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn` and `isOraclePPT_jucPlainCutForger`.
    (∀ pk, ((ucForger S ∅ (innerTester (jucSigHybrid 2) ∅ (dummyAdversary 2 _ _)
        verifyRoundEnv) (fun _ => pure [])) 0 pk).IsQueryBounded
        (ucAbsorbBound (ucAbsorbBound 4 1) 3)) ∧
    (∃ cap : EnvParam → ℕ,
      Game.advantage
        (sampled (exec (jucSigPlainProtocol 2 S) dropTickVerifyAdv ∅ verifyRoundEnv)
          (fun _ => pure []) 0)
        (sampled (exec (fsig.multiSession (Fin 2)).toProtocol
          (compSim (jucSigPlainDummySim 2 S) dropTickVerifyAdv) ∅ verifyRoundEnv)
          (fun _ => pure []) 0) ≤
        Game.succProbability (ProbComp.eval
          (S.eufCmaGame (sigCutForger S ∅ (innerTester (jucSigHybrid 2) ∅
            dropTickVerifyAdv verifyRoundEnv) (fun _ => pure []) cap cap) 0)) ∧
      IsOraclePPT (encProd encBits encBits) (sigCutForger S ∅
        (innerTester (jucSigHybrid 2) ∅ dropTickVerifyAdv verifyRoundEnv)
        (fun _ => pure []) cap cap)) := by
  have hZ4 : ucWithinCalls 0 4 ⟨∅, verifyRoundEnv, ([] : List Bool)⟩ := by
    dsimp only [ucWithinCalls, verifyRoundEnv, ProbOracleComp.query]
    refine ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      (OracleComp.IsCostBounded.pure _ 0 : OracleComp.IsCostBounded _ _ 0)).mono ?_
    decide
  have hA1 : (dummyAdversary 2 (JucPlainRoutedQ 2) JucPlainRoutedR 0 ∅).IsBounded 1 :=
    Machine.isBounded_id _
  have hcalls := advantage_jucSigPlain_withinCalls_le 2 S (dummyAdversary 2 _ _)
    ⟨∅, verifyRoundEnv, []⟩ hA1 hZ4
  obtain ⟨cap, hcapPoly, hfit⟩ := sigProtocolCap_of_noTickKeyGen S ∅ _ fun κ z =>
    verifyRoundEnv_inner_noTickKeyGen ∅ κ z dropTickVerifyAdv fun q _ hq => by
      rcases q with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
      all_goals
        exact (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
          fun _ => OracleComp.QueriesSatisfy.pure _
  have hcut := advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn 2 S dropTickVerifyAdv ∅
    verifyRoundEnv (fun _ => pure []) cap (fun _ => hfit) 0
  have hCutPpt := isOraclePPT_jucPlainCutForger 2 S (jucSigPlainNetPort 2) dropTickVerifyAdv
    dropTickVerifyAdv_isPPT ∅ verifyRoundEnv verifyRoundEnv_isPPT
    (dropTickVerifyAdv_cap ∅ verifyRoundEnv) (fun _ => pure [])
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn cap cap hcapPoly hcapPoly
  exact ⟨hcalls.1, ⟨cap, hcut, hCutPpt⟩⟩

/-! ### 5. Converse, non-necessity of untagged EUFCMA, and `< 1` / `= 1` UC separations -/

example
    (sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR) :
    -- (a) Concrete `toyConstSig` checks (`untaggedBypassSig`, `tagForger`, `jucPlainForgerEnv`
    -- strict PPT, and `1` distinguishing advantage) without uninstantiated scheme hypotheses.
    (exec (jucSigPlainProtocol 2 (untaggedBypassSig 2 toyConstSig)) (dummyAdversary 2 _ _) ∅
      (jucPlainForgerEnv 2 0 zeroPairForger) 0 []).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol sim ∅
      (jucPlainForgerEnv 2 0 zeroPairForger) 0 []).eval = PMF.pure false ∧
    IsOraclePPT (encProd encBits encBits) (tagForger (0 : Fin 2) zeroPairForger) ∧
    (jucPlainForgerEnv 2 0 zeroPairForger).IsPPT (jucPartyPort 2) (jucSigPlainNetPort 2) ∧
    Game.advantage
      (ucDummyGame (jucSigPlainProtocol 2 toyConstSig)
        ⟨∅, jucPlainForgerEnv 2 0 zeroPairForger, []⟩ 0)
      (ucGame (fsig.multiSession (Fin 2)).toProtocol sim
        ⟨∅, jucPlainForgerEnv 2 0 zeroPairForger, []⟩ 0) = 1 := by
  refine ⟨?_, eval_exec_multiSig_jucPlainForgerEnv 2 0 sim zeroPairForger 0 [],
    isOraclePPT_tagForger 0 isOraclePPT_zeroPairForger,
    isPPT_jucPlainForgerEnv 2 0 isOraclePPT_zeroPairForger, ?_⟩
  · rw [eval_exec_jucSigPlain_untaggedBypassSig_eq 2 toyConstSig (dummyAdversary 2 _ _)
      (C := ∅) (by decide) (jucPlainForgerEnv 2 0 zeroPairForger) 0 [],
      eval_exec_jucSigPlain_jucPlainForgerEnv]
    simp [WordSignatureScheme.eufCmaGame, toyConstSig, tagForger, zeroPairForger]
  · rw [advantage_jucSigPlain_jucPlainForgerEnv]
    simp [WordSignatureScheme.eufCmaGame, toyConstSig, tagForger, zeroPairForger,
      Game.succProbability]

example (S : WordSignatureScheme) (hS : S.EUFCMA) :
    -- (b) Derivable `(S, hS)` guarantees: honest-verifier `untaggedBypassSig` closeness on concrete
    -- `dropTickVerifyAdv` + `verifyRoundEnv` at `C = {0}`, `(dyadicBrokenSig S 1 0).EUFCMA`,
    -- and an asymptotic `< 1` (`1/2 + neg`) upper bound for `dyadicBrokenSig S 1 1`.
    (∃ sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
        (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR,
      Game.Indistinguishable
        (sampled (exec (jucSigPlainProtocol 2 (untaggedBypassSig 2 S)) dropTickVerifyAdv {0}
          verifyRoundEnv))
        (sampled (exec (fsig.multiSession (Fin 2)).toProtocol sim {0} verifyRoundEnv))
        (IsPPTOn encUnary encBits)) ∧
    (dyadicBrokenSig S 1 0).EUFCMA ∧
    (∀ forger, IsOraclePPT (encProd encBits encBits) forger →
      ∃ neg : ℕ → ℝ≥0, Negligible neg ∧ ∀ κ,
        Game.succProbability (ProbComp.eval ((dyadicBrokenSig S 1 1).eufCmaGame forger κ)) ≤
          (1 : ℝ≥0) / 2 + neg κ) := by
  obtain ⟨sim, hw⟩ := jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig 2 S hS
    (jucSigPlainNetPort 2) dropTickVerifyAdv ⟨dropTickVerifyAdv_isPPT, dropTickVerifyAdv_admissible⟩
  have hcap := sigProtocolCap_of_noTickKeyGen (untaggedBypassSig 2 S) {0} _ fun κ z =>
    verifyRoundEnv_inner_noTickKeyGen {0} κ z dropTickVerifyAdv fun q _ hq => by
      rcases q with pr | jq | (sp | (_ | _ | _))
      case inr.inr.inr.tickVerify => exact OracleComp.QueriesSatisfy.pure _
      all_goals
        exact (ProbOracleComp.QueriesSatisfy.query
          (p := fun q => q ≠ Sum.inr (Sum.inr (Sum.inr SigNetQ.tickKeyGen))) hq).bind
          fun _ => OracleComp.QueriesSatisfy.pure _
  have h0eu : (dyadicBrokenSig S 1 0).EUFCMA := WordSignatureScheme.EUFCMA.of_negligible
    fun forger hf => negligible_of_le (hS.negligible (dyadicBranchForger forger)
      (isOraclePPT_dyadicBranchForger hf)) fun κ => by
      simpa using succProbability_eufCmaGame_dyadicBrokenSig_le S 1 0 forger κ
  refine ⟨⟨sim, hw.close {0} verifyRoundEnv ⟨verifyRoundEnv_isPPT,
      ⟨dropTickVerifyAdv_cap {0} verifyRoundEnv, hcap⟩, by decide⟩⟩, h0eu,
    fun forger hf => ⟨_, hS.negligible (dyadicBranchForger forger)
      (isOraclePPT_dyadicBranchForger hf), fun κ => by
      have hle := succProbability_eufCmaGame_dyadicBrokenSig_le S 1 1 forger κ
      simpa using hle⟩⟩

example
    (sim : ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR (JucPlainRoutedQ 2) JucPlainRoutedR)
    (minCap₁ minCap₂ : ℕ → ℕ) (hpoly : PolynomiallyBounded minCap₁)
    (Φppt : ℕ → PPTEnvBudget → PPTEnvBudget) (Φrun : ℕ → RuntimeBudget → RuntimeBudget) :
    -- Parameterized `< 1` (`1/2`) and `= 1` UC separations for `dyadicBrokenSig toyConstSig`
    -- (using `dyadicBrokenSig toyConstSig 1 1` at `< 1/4 < 1/2` refutation threshold via
    -- `zeroPairForger`, since `toyConstSig` is not `EUFCMA`, alongside the `(S, hS)` example above
    -- giving the genuine `< 1` asymptotic upper bound across `Within`, `PPTEnvBudget`,
    -- `RuntimeBudget`, and `EmulatesOn`).
    Game.succProbability
        (ProbComp.eval ((dyadicBrokenSig toyConstSig 1 1).eufCmaGame zeroPairForger 0)) =
      (1 : ℝ≥0) / 2 ∧
    Game.succProbability (ProbComp.eval
      ((dyadicBrokenSig toyConstSig 1 1).eufCmaGame (tagForger (0 : Fin 2) zeroPairForger) 0)) =
      (1 : ℝ≥0) / 2 ∧
    Game.succProbability (ProbComp.eval
      ((dyadicBrokenSig toyConstSig 1 2).eufCmaGame (tagForger (0 : Fin 2) zeroPairForger) 0)) =
      1 ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1)))
        (ucGame (fsig.multiSession (Fin 2)).toProtocol sim)
        (fun _ (_ : Unit) (t : UCTest 2 _ _ _ _) =>
          t.corrupted = ∅ ∧ (t.env 0 t.aux).IsQueryBounded 9)
        (fun _ _ => (1 : ℝ≥0) / 4) ∧
    ¬ ConcreteEmulates
        (ConcreteProfile.ofPPTBudget (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 1) (jucSigPlainNetPort 2)) minCap₁)
        (ConcreteProfile.ofPPTBudget (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigTarget 2 _ _) minCap₂)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1))
        (fsig.multiSession (Fin 2)).toProtocol Φppt (fun _ _ => (1 : ℝ≥0) / 4) ∧
    ¬ ConcreteEmulates
        (ConcreteProfile.ofRuntime (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 1) (jucSigPlainNetPort 2)) minCap₁)
        (ConcreteProfile.ofRuntime (jucPartyPort 2) (jucSigPlainNetPort 2)
          (jucSigTarget 2 _ _) minCap₂)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1))
        (fsig.multiSession (Fin 2)).toProtocol Φrun (fun _ _ => (1 : ℝ≥0) / 4) ∧
    ¬ Computational.EmulatesOn (jucPartyPort 2) (jucSigPlainNetPort 2)
        (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 1) (jucSigPlainNetPort 2))
        (jucSigTarget 2 _ _)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 1))
        (fsig.multiSession (Fin 2)).toProtocol ∧
    ¬ Computational.EmulatesOn (jucPartyPort 2) (jucSigPlainNetPort 2)
        (jucSigPlainSource 2 (dyadicBrokenSig toyConstSig 1 2) (jucSigPlainNetPort 2))
        (jucSigTarget 2 _ _)
        (jucSigPlainProtocol 2 (dyadicBrokenSig toyConstSig 1 2))
        (fsig.multiSession (Fin 2)).toProtocol := by
  have hdraw : IsPPTOn encUnary encBits (fun _ : ℕ => pure ([] : List Bool)) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  have hZppt := isPPT_jucPlainForgerEnv 2 (0 : Fin 2) isOraclePPT_zeroPairForger
  obtain ⟨bP, -, hminP, hWinP⟩ := exists_polyPPTEnvSchedule hZppt hdraw minCap₁ hpoly
  obtain ⟨bR, -, hminR, hWinR⟩ := exists_polyRuntimeSchedule hZppt hdraw minCap₁ hpoly
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    not_jucSigPlain_emulatesOn_dyadic 2 toyConstSig 1 1 (by decide),
    not_jucSigPlain_emulatesOn_dyadic 2 toyConstSig 1 2 (by decide)⟩
  · rw [succProbability_eufCmaGame_dyadicBrokenSig]; norm_num
  · rw [succProbability_eufCmaGame_tagForger_dyadicBrokenSig]; norm_num
  · rw [succProbability_eufCmaGame_tagForger_dyadicBrokenSig]; norm_num
  · refine not_jucSigPlain_indistinguishableWithin_dyadic (κ := 0) (r := ()) 0 toyConstSig sim _
      ⟨rfl, jucPlainForgerEnv_isQueryBounded 2 0 zeroPairForger 0 0
        (fun _ => OracleComp.IsCostBounded.pure _ _) []⟩ (by norm_num)
  · exact not_jucSigPlain_concreteEmulates_ppt_dyadic 2 0 toyConstSig 1 1 0 minCap₁ minCap₂ Φppt
      (fun _ _ => (1 : ℝ≥0) / 4) (bP 0) (hWinP 0) (hminP 0) (by norm_num)
  · exact not_jucSigPlain_concreteEmulates_runtime_dyadic 2 0 toyConstSig 1 1 0 minCap₁ minCap₂
      Φrun (fun _ _ => (1 : ℝ≥0) / 4) (bR 0) (hWinR 0) (hminR 0) (by norm_num)

end

/-! ### 6. Standalone `fsig_multiSession_isPPT` closed execution check -/

section MultiSessionPPT

private def fsigDeliverKeyPrefix : List Bool :=
  (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .deliverKeyGen []⟩)

private theorem query_fsigDeliverKey_eq (u : List Bool) :
    (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .deliverKeyGen u⟩) =
      fsigDeliverKeyPrefix ++ u := rfl

/-- Two-session (`Fin 2`) environment directly querying `fsig.multiSession (Fin 2)` (via
`dummyAdversary`): registers the `(κ, z)`-dependent key `z ++ List.replicate κ true` in session
`0`, verifies session `0` outputs that key while untouched session `1` stays `none`, and outputs
the key's leading bit. -/
private def fsigMultiKeyIsoEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucIdealQ 2) (RoutedNetR SigOutput SigBackR) :=
  fun κ z =>
    let key := z ++ List.replicate κ true
    do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr ⟨(0 : Fin 2), .deliverKeyGen key⟩))
      let o0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      let o1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))
      pure (decide (o0 = some (.key key)) && decide (o1 = none) && key.headD false)

private theorem fsigMultiKeyIsoEnv_isPPT :
    fsigMultiKeyIsoEnv.IsPPT (jucPartyPort 2) (jucIdealNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)
  let keyOf (e : EnvParam) := e.aux ++ List.replicate e.secParam true
  let fin (e : EnvParam) (w0 w1 : List Bool) :=
    decide ((jucPartyPort 2).replyDecoder.decode w0 = some (.key (keyOf e))) &&
      decide ((jucPartyPort 2).replyDecoder.decode w1 = none) && (keyOf e).headD false
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hdeliv : ComputableInPolyTime
      (fun e : EnvParam => fsigDeliverKeyPrefix ++ keyOf e) encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend (.const fsigDeliverKeyPrefix)
      (ComputableInPolyTime.bitsAppend (by fun_prop)
        ((by fun_prop : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary).of_enc_eq
          fun _ => rfl))
  let qProg (q : _) (e : EnvParam) := List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
      (iE.channel q, iE.request q)
  let qKey (e : EnvParam) := List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
      (iE.channel (.inr (.inr ⟨(0 : Fin 2), .deliverKeyGen []⟩)), fsigDeliverKeyPrefix ++ keyOf e)
  have hq : ∀ q, IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits (qProg q) :=
    fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
  have _ : ComputableInPolyTime (fun k : List Bool => some (SigOutput.key k))
      encBits (jucPartyPort 2).reply :=
    (ComputableInPolyTime.bitsAppend (.const [true, false]) .id').of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun k : List Bool => k.headD false) encBits encBool :=
    Decoder.bool.computableInPolyTime
  have _ := (jucPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      fin p.1.1 p.1.2 p.2) (encProd (encProd encEnvParam encBits) encBits) encBool := by
    realize_ppt [fin]
  let pTail (e : EnvParam) := qProg (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩)) e >>= fun w0 =>
    qProg (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)) e >>= fun w1 => pure (fin e w0 w1)
  have htail : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBool pTail :=
    (hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))).bind_with
      (second := fun e w0 =>
        qProg (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)) e >>= fun w1 => pure (fin e w0 w1))
      (((hq (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))).preprocess (.fst _ _)).bind_with
        (second := fun p w1 => pure (fin p.1 p.2 w1)) hfin.isOraclePPTOn)
  have h2 := (IsOraclePPTOn.query_take (Operation := iE.Channel)
    (iE.channel (.inr (.inr ⟨(0 : Fin 2), .deliverKeyGen []⟩))) hdeliv hlim).bind_with
    (second := fun e _ => pTail e) (htail.preprocess (.fst _ _))
  exact ((hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))).bind_with
    (second := fun e _ => qKey e >>= fun _ => pTail e) (h2.preprocess (.fst _ _))).congr
    fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      dsimp only [pTail, qProg, qKey, keyOf, fin]
      simp only [fsigMultiKeyIsoEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, query_fsigDeliverKey_eq]
      rfl

private theorem fsigMultiKeyIsoEnv_replyCap :
    Computational.ReplyCap
      (fun κ C => corruptRouter C ((fsig.multiSession (Fin 2)).toProtocol κ C))
      WordInterface.empty (jucPartyPort 2) (jucIdealNetPort 2) ∅ fsigMultiKeyIsoEnv := by
  refine ⟨fun e => e.aux.length + e.secParam + 16, by realize_ppt,
    fun e State oracle sO sInit hs0 => ?_⟩
  let M := corruptRouter (∅ : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol e.secParam ∅)
  let s0 : M.State := { secParam := e.secParam, corrupted := ∅, sessions := fun _ => none }
  obtain rfl : sInit = s0 := (PMF.mem_support_pure_iff _ _).mp hs0
  let iE := WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)
  let L := e.aux.length + e.secParam + 16
  let key := e.aux ++ List.replicate e.secParam true
  have hIn (x : SubSessionInput (Fin 2) SigInput) (s : M.State) :
      (M.handle (.inl (0, x))).run s =
        pure ((jucMultiInput 0 x s).1, (jucMultiInput 0 x s).2) := by
    rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty (0 : Fin 2))]
    change ProbOracleComp.sample (((fsig.multiSession (Fin 2)).onInput 0 x).run s) = _
    rw [multi_onInput_run 2 0 x s]
    rfl
  let s1 : M.State := (jucMultiInput 0 ⟨0, .keyGen⟩ s0).2
  let s2 : M.State := (jucMultiNet ∅ (.inr ⟨0, .deliverKeyGen key⟩) s1).2
  let s3 : M.State := (jucMultiInput 0 ⟨0, .pollKey⟩ s2).2
  have hNet : (M.handle (.inr (.inr ⟨0, .deliverKeyGen key⟩))).run s1 =
      pure (.inr .ack, s2) :=
    multi_router_net 2 e.secParam ∅ (.inr ⟨0, .deliverKeyGen key⟩) s1
  have hl3 : (iE.reply (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      (jucMultiInput 0 ⟨0, .pollKey⟩ s2).1).length = e.aux.length + e.secParam + 2 := by
    change (e.aux ++ List.replicate e.secParam true).length + 2 = _
    simp only [List.length_append, List.length_replicate]
  change RepliesFitOn M WordInterface.empty iE e.replyBound L oracle _ s0 sO
  refine RepliesFitOn.query_of_run_eq_pure _ s0 s1 (hIn ⟨0, .keyGen⟩ s0) (Nat.zero_le L) ?_
  refine RepliesFitOn.query_of_run_eq_pure _ s1 s2 hNet ?_ ?_
  · exact (by decide : ((jucIdealNetPort 2).reply (.inr .ack)).length ≤ 16).trans
      (Nat.le_add_left 16 _)
  refine RepliesFitOn.query_of_run_eq_pure _ s2 s3 (hIn ⟨0, .pollKey⟩ s2) (by omega) ?_
  exact RepliesFitOn.query_of_run_eq_pure _ s3 _ (hIn ⟨1, .pollKey⟩ s3) (Nat.zero_le L)
    (.pure _ _ _)

-- Closed check exercising `fsig_multiSession_isPPT 2` directly on `fsig.multiSession (Fin 2)`:
-- verifies uniform strict-PPT closed execution with `dummyAdversary`, session isolation between
-- sessions `0` and `1`, and distinct `(κ, z)`-dependent output laws across distinct inputs.
example :
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv κ z) ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 0 []).eval = PMF.pure false ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 0 [true]).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 1 []).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol
      (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
      fsigMultiKeyIsoEnv 1 [false]).eval = PMF.pure false := by
  have hEval (κ : ℕ) (z : List Bool) :
      (exec (fsig.multiSession (Fin 2)).toProtocol
        (dummyAdversary 2 (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) ∅
        fsigMultiKeyIsoEnv κ z).eval = PMF.pure ((z ++ List.replicate κ true).headD false) := by
    rw [exec_dummyAdversary]
    change PMF.pure (decide (some (SigOutput.key (z ++ List.replicate κ true)) =
        some (SigOutput.key (z ++ List.replicate κ true))) &&
      decide ((none : Option SigOutput) = none) &&
      (z ++ List.replicate κ true).headD false) = _
    simp only [decide_true, Bool.true_and]
  exact ⟨(fsigMultiKeyIsoEnv_isPPT.isPPT_run_of_reachable
      ((fsig_multiSession_isPPT 2).toProtocol.corruptRouter
        (WordPort.computable_partyIndex (jucIOPort 2))) ∅ fsigMultiKeyIsoEnv_replyCap).congr
      fun κ z => by rw [exec_dummyAdversary],
    hEval 0 [], hEval 0 [true], hEval 1 [], hEval 1 [false]⟩

end MultiSessionPPT


/-! ### 7. Ideal-shared `jucSigProtocol` `Profile.execCut` hardening & `#10521` separation -/

section ExecCutHardening

/-- Two-session (`Fin 2`) interactive environment for `jucSigProtocol 2` that registers the
`(κ, z)`-dependent key `z ++ List.replicate κ true` in session `0`, propagates it to session `1`
via joint state, checks that both sessions output that key, and outputs its leading bit. -/
private def jucTwoSessionKeyEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucRoutedQ 2) JucRoutedR :=
  fun κ z =>
    let key := z ++ List.replicate κ true
    do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr (.deliverKeyGen key)))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .keyGen⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl (.key 1))))
      let o0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))
      let o1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))
      pure (decide (o0 = some (.key key)) && decide (o1 = some (.key key)) && key.headD false)

private theorem jucTwoSessionKeyEnv_isPPT :
    jucTwoSessionKeyEnv.IsPPT (jucPartyPort 2) (jucRealNetPort 2) := by
  let iE := WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)
  let keyOf (e : EnvParam) := e.aux ++ List.replicate e.secParam true
  let fin (e : EnvParam) (w0 w1 : List Bool) :=
    decide ((jucPartyPort 2).replyDecoder.decode w0 = some (.key (keyOf e))) &&
      decide ((jucPartyPort 2).replyDecoder.decode w1 = some (.key (keyOf e))) &&
      (keyOf e).headD false
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hkey : ComputableInPolyTime keyOf encEnvParam encBits :=
    ComputableInPolyTime.bitsAppend (by fun_prop)
      ((by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.secParam)
        encEnvParam encUnary).of_enc_eq fun _ => rfl)
  have hdeliv : ComputableInPolyTime
      (fun e : EnvParam => iE.request (.inr (.inr (.inr (.inr (.deliverKeyGen (keyOf e)))))))
      encEnvParam encBits :=
    (ComputableInPolyTime.bitsAppend (.const [true, true, true, true, false]) hkey).of_enc_eq
      fun _ => rfl
  let qProg (q : _) (e : EnvParam) :=
    List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
        (iE.channel q, iE.request q)
  have hq : ∀ q, IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits (qProg q) :=
    fun q => IsOraclePPTOn.query_take (iE.channel q) (.const (iE.request q)) hlim
  have hqKey := IsOraclePPTOn.query_take (Operation := iE.Channel)
    (iE.channel (.inr (.inr (.inr (.inr (.deliverKeyGen [])))))) hdeliv hlim
  have _ : ComputableInPolyTime (fun k : List Bool => some (SigOutput.key k))
      encBits (jucPartyPort 2).reply :=
    (ComputableInPolyTime.bitsAppend (.const [true, false]) .id').of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun k : List Bool => k.headD false) encBits encBool :=
    Decoder.bool.computableInPolyTime
  have _ := (jucPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool =>
      fin p.1.1 p.1.2 p.2) (encProd (encProd encEnvParam encBits) encBits) encBool := by
    realize_ppt [fin]
  have htail := (hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩))).bind_with
    (second := fun e w0 =>
      qProg (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)) e >>= fun w1 => pure (fin e w0 w1))
    (((hq (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩))).preprocess
      (ComputableInPolyTime.fst encEnvParam encBits)).bind_with
      (second := fun p w1 => pure (fin p.1 p.2 w1)) hfin.isOraclePPTOn)
  exact ((hq (.inl ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩))).seq
    ((hq (.inr (.inr (.inl (.key 0))))).seq
      (hqKey.seq
        ((hq (.inr (.inr (.inl (.key 0))))).seq
          ((hq (.inl ((0 : Fin 2), ⟨(1 : Fin 2), .keyGen⟩))).seq
            ((hq (.inr (.inr (.inl (.key 1))))).seq htail)))))).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      dsimp only [qProg, keyOf, fin]
      simp only [jucTwoSessionKeyEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl

private theorem jucTwoSessionKeyEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (jucPartyPort 2) (jucRealNetPort 2)).requestCost
        (jucTwoSessionKeyEnv κ z) (B (κ, z)) := by
  refine ⟨fun p => p.1 + p.2.length + 256, by realize_ppt, fun κ z => ?_⟩
  refine (((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0)).mono ?_
  have hdel : ((jucRealNetPort 2).query
      (.inr (.inr (.inr (.deliverKeyGen (z ++ List.replicate κ true)))))).length =
      z.length + κ + 5 := by
    change (true :: true :: true :: true :: false :: (z ++ List.replicate κ true)).length = _
    simp only [List.length_cons, List.length_append, List.length_replicate]
  dsimp only [WordInterface.requestCost, WordInterface.exec, WordInterface.sum, WordInterface.net,
    Sum.elim_inl, Sum.elim_inr]
  rw [hdel]
  have hc : ((jucPartyPort 2).query ((0 : Fin 2), ⟨(0 : Fin 2), .keyGen⟩)).length + 1 +
      (((jucRealNetPort 2).query (.inr (.inl (.key 0)))).length + 1) +
      (((jucRealNetPort 2).query (.inr (.inl (.key 0)))).length + 1) +
      (((jucPartyPort 2).query ((0 : Fin 2), ⟨(1 : Fin 2), .keyGen⟩)).length + 1) +
      (((jucRealNetPort 2).query (.inr (.inl (.key 1)))).length + 1) +
      (((jucPartyPort 2).query ((0 : Fin 2), ⟨(0 : Fin 2), .pollKey⟩)).length + 1) +
      (((jucPartyPort 2).query ((0 : Fin 2), ⟨(1 : Fin 2), .pollKey⟩)).length + 1) ≤ 200 := by
    decide
  omega

private theorem eval_exec_jucTwoSessionKeyEnv_dummy (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅
      jucTwoSessionKeyEnv κ z).eval = PMF.pure ((z ++ List.replicate κ true).headD false) := by
  rw [exec_dummyAdversary]
  change PMF.pure (decide (some (SigOutput.key (z ++ List.replicate κ true)) =
      some (SigOutput.key (z ++ List.replicate κ true))) &&
    decide (some (SigOutput.key (z ++ List.replicate κ true)) =
      some (SigOutput.key (z ++ List.replicate κ true))) &&
    (z ++ List.replicate κ true).headD false) = _
  simp only [decide_true, Bool.true_and]

-- Positive multi-session (`m = 2`, sessions `0` and `1`) `ExecCap`-admitted witness on
-- `jucSigProtocol 2`: verifies `jucSigExecCutSource` admission with `(κ, z.length)`-dependent
-- `requestCost` bound, ideal-side `ExecCap` carry via `jucSig_execCut_dummy_witness`, hardened
-- emulation via `jucSig_emulatesOn_execCut_admissible`, uniform strict-PPT closed executions via
-- `isPPT_ideal_exec_jucSig_execCut` and `isPPT_real_exec_jucSig_execCut`, and distinct
-- input-dependent output laws across distinct `z` (`[]` vs `[true]`) and `κ` (`0` vs `1`).
example :
    (jucSigExecCutSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∧
    (jucSigExecCutTarget 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (jucSigSim 2) ∅ jucTwoSessionKeyEnv ∧
    (∃ S, (jucSigExecCutTarget 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2) S ∧
      (jucSigExecCutTarget 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
        S ∅ jucTwoSessionKeyEnv ∧
      Computational.Close
        (exec (jucSigProtocol 2) (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅
          jucTwoSessionKeyEnv)
        (exec (fsig.multiSession (Fin 2)).toProtocol S ∅ jucTwoSessionKeyEnv)) ∧
    IsPPT encBool (fun κ z => exec (fsig.multiSession (Fin 2)).toProtocol
      (compSim (jucSigSim 2) (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR)) ∅
      jucTwoSessionKeyEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (jucSigProtocol 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅ jucTwoSessionKeyEnv κ z) ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 0 []).eval = PMF.pure false ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 0 [true]).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 1 []).eval = PMF.pure true ∧
    (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
      jucTwoSessionKeyEnv 1 [false]).eval = PMF.pure false := by
  have hA : (jucSigExecCutSource 2 (jucRealNetPort 2)).Eligible (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) :=
    ⟨Adversary.isPPT_dummyAdversary 2 (jucRealNetPort 2), jucSigAdversaryAdmissible_dummy 2⟩
  have hZ : (jucSigExecCutSource 2 (jucRealNetPort 2)).Tests (jucPartyPort 2) (jucRealNetPort 2)
      (dummyAdversary 2 (JucRoutedQ 2) JucRoutedR) ∅ jucTwoSessionKeyEnv :=
    ⟨jucTwoSessionKeyEnv_isPPT, jucTwoSessionKeyEnv_cost⟩
  obtain ⟨S, hW⟩ := jucSig_emulatesOn_execCut_admissible 2 (jucRealNetPort 2) _ hA
  have hEval (κ : ℕ) (z : List Bool) :
      (exec (fsig.multiSession (Fin 2)).toProtocol (jucSigSim 2) ∅
        jucTwoSessionKeyEnv κ z).eval = PMF.pure ((z ++ List.replicate κ true).headD false) := by
    rw [← eval_exec_jucSig_eq 2 ∅ jucTwoSessionKeyEnv κ z, eval_exec_jucTwoSessionKeyEnv_dummy]
  exact ⟨hA, (jucSig_execCut_dummy_witness 2).carry ∅ jucTwoSessionKeyEnv hZ,
    ⟨S, hW.eligible, hW.carry ∅ jucTwoSessionKeyEnv hZ, hW.close ∅ jucTwoSessionKeyEnv hZ⟩,
    isPPT_ideal_exec_jucSig_execCut 2 (jucRealNetPort 2) hA ∅ hZ,
    isPPT_real_exec_jucSig_execCut 2 (jucRealNetPort 2) hA ∅ hZ,
    hEval 0 [], hEval 0 [true], hEval 1 [], hEval 1 [false]⟩

/-! #### Negative `#10521` self-echoing witness against `fsig.multiSession (Fin 2)` -/

/-- Silent adversary on the unit control port: keeps `PUnit` state, sends 0 network queries,
returns `()`. -/
private def silentUnitAdv :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (JucNetQ 2 ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR)
      Unit Unit := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle _ _ := pure ((), PUnit.unit) }

private theorem silentUnitAdv_isPPT :
    silentUnitAdv.IsPPT (jucRealNetPort 2) ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ := by
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).isOraclePPTOn.congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem silentUnitAdv_admissible :
    JucSigAdversaryAdmissible 2 ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ silentUnitAdv where
  steady := by
    obtain ⟨a⟩ := silentUnitAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨0, 0, fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private def extractVerifySig : RoutedNetR SigOutput SigBackR → List Bool
  | .inr (.verifyPending (some (_, _, sig))) => sig
  | _ => []

private theorem extractVerifySig_eq (r : RoutedNetR SigOutput SigBackR) :
    extractVerifySig r = ((verifyRequest r).map fun t => t.2.2).getD [] := by
  rcases r with _ | (_ | _ | (_ | _) | _) <;> rfl

private theorem computable_extractVerifySig_decode :
    ComputableInPolyTime (fun u : List Bool =>
      extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u)) encBits encBits := by
  have _ := (jucIdealNetPort 2).replyDecoder.computableInPolyTime
  have _ := computable_verifyRequest
  have _ : ComputableInPolyTime (fun t : List Bool × List Bool × List Bool => t.2.2)
      encSigVerifyTriple encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encBits (encProd encBits encBits))
  simp only [extractVerifySig_eq]
  realize_ppt

private theorem extractVerifySig_decode_length_le (u : List Bool) :
    (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u)).length ≤ u.length := by
  rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_, rest⟩⟩⟩⟩⟩
  all_goals try exact Nat.zero_le _
  change (dropDelimited (dropDelimited rest)).length ≤ rest.length + 5
  exact ((length_dropDelimited_le _).trans (length_dropDelimited_le rest)).trans (by omega)

/-- One corrupt-verifier (`1 ∈ C`) self-echo doubling round in session `0` of
`fsig.multiSession (Fin 2)`: submits `.verify [] [] (w ++ w)`, polls `pollVerify` to read
`w ++ w` back uncut, and clears `pendingVerify` with `deliverVerify false`. -/
private def fsigVerifyEchoStep (w : List Bool) :
    ProbOracleComp (netSpec (JucIdealQ 2) (RoutedNetR SigOutput SigBackR)) (List Bool) := do
  let _ ← ProbOracleComp.query (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] (w ++ w)⟩))
  let r ← ProbOracleComp.query (.inr ⟨(0 : Fin 2), .pollVerify⟩)
  let _ ← ProbOracleComp.query (.inr ⟨(0 : Fin 2), .deliverVerify false⟩)
  pure (extractVerifySig r)

/-- Zero-state (`PUnit`), constant-reply (`Unit`) simulator that stays silent when `C ≠ {0, 1}`
and performs `κ + 1` corrupt-verifier echo-doubling rounds against `fsig.multiSession (Fin 2)`
when `C = {0, 1}`. -/
private def fsigEchoDoublingSim :
    ExecAdversary 2 (SubSessionInput (Fin 2) SigInput) SigOutput
      (SubSessionBackdoor (Fin 2) SigBackQ) SigBackR Unit Unit := fun κ C =>
  { State := PUnit
    init := pure PUnit.unit
    handle _ _ :=
      if C = ({0, 1} : Finset (Fin 2)) then do
        let _ ← OracleComp.iterate (κ + 1) fsigVerifyEchoStep [true]
        pure ((), PUnit.unit)
      else pure ((), PUnit.unit) }

private def verifyQueryPrefix : List Bool :=
  (jucIdealNetPort 2).query (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] []⟩))

private theorem query_verify_eq (u : List Bool) :
    (jucIdealNetPort 2).query (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] u⟩)) =
      verifyQueryPrefix ++ u := rfl

private def fsigEchoLowerStep (a : PPTParam 2 × (Unit × List Bool) × List Bool) (w : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let _ ← List.take a.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), verifyQueryPrefix ++ (w ++ w))
  let u ← List.take a.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .pollVerify⟩))
  let _ ← List.take a.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), (jucIdealNetPort 2).query (.inr ⟨(0 : Fin 2), .deliverVerify false⟩))
  pure (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u))

private theorem fsigEchoDoublingSim_step_ppt :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits) encBits
      (fun pair => fsigEchoLowerStep pair.1 pair.2) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        pair.1.1.replyBound) (encProd EArg encBits) encUnary := by
    unfold EArg encHandlerCall
    fun_prop
  have hq1 := IsOraclePPTOn.query_take ()
    (ComputableInPolyTime.bitsAppend (.const verifyQueryPrefix)
      (ComputableInPolyTime.bitsAppend (.snd EArg encBits) (.snd EArg encBits))) hlim
  have hq2 := IsOraclePPTOn.query_take ()
    (.const (encIn := encProd EArg encBits)
      ((jucIdealNetPort 2).query (.inr ⟨0, .pollVerify⟩))) hlim
  have hq3 := IsOraclePPTOn.query_take ()
    (.const (encIn := encProd EArg encBits)
      ((jucIdealNetPort 2).query (.inr ⟨0, .deliverVerify false⟩))) hlim
  have h12 := hq1.bind_with
    (second := fun p _ => List.take p.1.1.replyBound <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (jucIdealNetPort 2).query (.inr ⟨0, .pollVerify⟩)))
    (hq2.preprocess (.fst _ _))
  have h123 := h12.bind_with
    (second := fun p u =>
      (List.take p.1.1.replyBound <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool =>
        List Bool) ((), (jucIdealNetPort 2).query (.inr ⟨0, .deliverVerify false⟩))) >>= fun _ =>
        pure (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode u)))
    ((hq3.preprocess (.fst _ _)).bind_with
      (second := fun p _ => pure (extractVerifySig ((jucIdealNetPort 2).replyDecoder.decode p.2)))
      ((computable_extractVerifySig_decode.comp (.snd (encProd EArg encBits) encBits)).comp
        (.fst _ _) |>.isOraclePPTOn))
  exact h123.congr fun p _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
    simp only [fsigEchoLowerStep, bind_assoc])

private theorem fsigEchoDoublingSim_isPPT :
    fsigEchoDoublingSim.IsPPT (jucIdealNetPort 2)
      ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hcnt : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.secParam + 1) EArg encUnary := by realize_ppt [EArg, encHandlerCall]
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by realize_ppt [EArg, encHandlerCall]
  have hisAll : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      decide (x.1.corrupted = ({0, 1} : Finset (Fin 2)))) EArg encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin 2))) (encOut := encBool)
      (fun C : Finset (Fin 2) => decide (C = ({0, 1} : Finset (Fin 2))))).comp
      (by realize_ppt [EArg, encHandlerCall])
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (input := EArg)
    (stateEncoding := encBits) (step := fsigEchoLowerStep) hcnt (ComputableInPolyTime.const [true])
    fsigEchoDoublingSim_step_ppt
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun a _ next hnext => by
      simp only [fsigEchoLowerStep, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨_, _, _, ⟨w, -, rfl⟩, _, _, hEq⟩ := hnext
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hEq
      exact ((extractVerifySig_decode_length_le _).trans
        (List.length_take_le a.1.replyBound w)).trans (Nat.le_add_left _ _))
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (IsOraclePPTOn.cond hisAll
      (hloop.map (ComputableInPolyTime.const (([] : List Bool), [])))
      ((ComputableInPolyTime.const (encIn := EArg) (encOut := encProd encBits encBits)
        (([] : List Bool), [])).isOraclePPTOn (Operation := Unit))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [wordHandle, fsigEchoDoublingSim, punitWordCodec, StateT.run,
          ProbOracleComp.lowerWith]
        by_cases hC : x.1.corrupted = ({0, 1} : Finset (Fin 2))
        · simp only [hC, ↓reduceIte, decide_true, map_eq_bind_pure_comp, ProbOracleComp.simulate,
            OracleComp.substitute_eq_interpret, OracleComp.interpret_bind,
            OracleComp.interpret_pure, OracleComp.interpret_iterate, bind_assoc, pure_bind,
            Function.comp_def]
          refine congrArg (fun p => p >>= fun _ => pure (([] : List Bool), []))
            (congrArg (fun step => OracleComp.iterate (x.1.secParam + 1) step [true])
              (funext fun w => by
                rw [← OracleComp.substitute_eq_interpret]
                change _ = ProbOracleComp.simulate _ (fsigVerifyEchoStep w)
                simp only [fsigVerifyEchoStep, fsigEchoLowerStep, ProbOracleComp.simulate_bind,
                  ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
                  WordInterface.lowerQuery, WordInterface.net, query_verify_eq, bind_map_left]))
        · simp only [hC, ↓reduceIte, decide_false, ProbOracleComp.simulate_pure, map_pure]
          rfl)
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem multiSig_runFrom_echoIter (κ k : ℕ) (w : List Bool)
    (t : (corruptRouter ({0, 1} : Finset (Fin 2))
      ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})).State) :
    ∃ r t', (corruptRouter ({0, 1} : Finset (Fin 2))
        ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})).runFrom
        (OracleComp.iterate k (fun u =>
          Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
            (fsigVerifyEchoStep u)) w) t =
      pure (r, t') := by
  let M := corruptRouter ({0, 1} : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})
  have hnet (q : JucIdealQ 2) (s : M.State) :
      (M.handle (.inr q)).run s = pure (jucMultiNet {0, 1} q s : _ × M.State) :=
    multi_router_net 2 κ {0, 1} q s
  induction k generalizing w t with
  | zero => exact ⟨w, t, rfl⟩
  | succ k ih =>
    obtain ⟨r1, t1, h1⟩ := ih w t
    rw [OracleComp.iterate_succ, Machine.runFrom_bind, h1, pure_bind]
    simp only [fsigVerifyEchoStep, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.liftRightProgram_pure, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure]
    change ∃ r t', (((M.handle (.inr _)).run t1 >>= fun x =>
      (M.handle (.inr _)).run x.2 >>= fun y => (M.handle (.inr _)).run y.2 >>= fun z =>
        pure (extractVerifySig y.1, z.2))) = pure (r, t')
    simp only [hnet]
    exact ⟨_, _, rfl⟩

private theorem fst_map_runFrom_eq_of_intertwine {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    (M1 M2 : Machine I E) (prog : ProbOracleComp E α)
    (hstep : ∀ q x y (k1 : E q × M1.State → ProbOracleComp I α)
      (k2 : E q × M2.State → ProbOracleComp I α),
      (∀ r x' y', k1 (r, x') = k2 (r, y')) →
      ((M1.handle q).run x >>= k1) = ((M2.handle q).run y >>= k2))
    (s1 : M1.State) (s2 : M2.State) :
    Prod.fst <$> M1.runFrom prog s1 = Prod.fst <$> M2.runFrom prog s2 := by
  refine (map_eq_pure_bind _ _).trans (Eq.trans ?_ (map_eq_pure_bind _ _).symm)
  exact Machine.runFrom_intertwine M1 M2 (fun _ => True) (fun _ _ => True) prog
    (.of_forall (fun q => by cases q <;> trivial) _) s1 s2 trivial (fun p => pure p.1)
    (fun p => pure p.1) (fun _ _ _ _ => rfl) fun q x y k1 k2 _ _ hk =>
      hstep q x y k1 k2 fun r x' y' => hk r x' y' trivial

private theorem absorb_fsigEchoDoublingSim_of_ne {C : Finset (Fin 2)}
    (hC : C ≠ ({0, 1} : Finset (Fin 2)))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    absorbAdversary C fsigEchoDoublingSim Z κ z =
      absorbAdversary C (compSim (jucSigSim 2) silentUnitAdv) Z κ z := by
  let M1 := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (fsigEchoDoublingSim κ C)
  let M2 := liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (compSim (jucSigSim 2) silentUnitAdv κ C)
  let s1 : M1.State := PUnit.unit
  let s2 : M2.State := (PUnit.unit, { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
  have hi1 : M1.init = pure s1 := rfl
  have hi2 : M2.init = pure s2 := by
    simp [M2, s2, liftAdversary, compSim, Machine.liftRight, Machine.comp, silentUnitAdv, jucSigSim]
  change M1.link (Z κ z) = M2.link (Z κ z)
  rw [Machine.link, Machine.link, hi1, hi2, ProbOracleComp.sample_pure,
    ProbOracleComp.sample_pure, pure_bind, pure_bind]
  refine fst_map_runFrom_eq_of_intertwine M1 M2 (Z κ z) (fun q x y k1 k2 hk => ?_) s1 s2
  rcases q with pq | ⟨⟩
  · simp only [M1, M2, liftAdversary, Machine.liftRight, StateT.run, StateT.lift]
    exact congrArg _ (funext fun r => hk r x y)
  · rcases y with ⟨⟨⟩, y2⟩
    simp only [M1, M2, liftAdversary, compSim, Machine.liftRight, Machine.comp,
      fsigEchoDoublingSim, silentUnitAdv, StateT.run, hC, ↓reduceIte, Machine.runFrom_pure,
      map_pure, Machine.liftRightProgram_pure]
    exact hk () x (PUnit.unit, y2)

private theorem eval_exec_fsigEchoDoublingSim_all
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) silentUnitAdv {0, 1} Z κ z).eval =
      (exec (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim {0, 1} Z κ z).eval := by
  let M1 := (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (silentUnitAdv κ {0, 1})).comp
    (corruptRouter ({0, 1} : Finset (Fin 2)) (jucSigProtocol 2 κ {0, 1}))
  let M2 := (liftAdversary (n := 2) (In := SubSessionInput (Fin 2) SigInput) (Out := SigOutput)
    (fsigEchoDoublingSim κ {0, 1})).comp
    (corruptRouter ({0, 1} : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
  have hrun (s1 : M1.State) (s2 : M2.State) :
      Prod.fst <$> M1.runFrom (Z κ z) s1 = Prod.fst <$> M2.runFrom (Z κ z) s2 := by
    refine fst_map_runFrom_eq_of_intertwine M1 M2 (Z κ z) (fun q x y k1 k2 hk => ?_) s1 s2
    rcases q with ⟨i, req⟩ | ⟨⟩
    · have hi : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> decide
      rcases x with ⟨⟨⟩, x2⟩
      rcases y with ⟨⟨⟩, y2⟩
      simp only [M1, M2, Machine.comp, liftAdversary, Machine.liftRight, StateT.run, StateT.lift,
        Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_mem _ _ hi,
        Machine.runFrom_pure]
      exact hk none (PUnit.unit, x2) (PUnit.unit, y2)
    · rcases y with ⟨⟨⟩, y2⟩
      obtain ⟨_, t', ht'⟩ := multiSig_runFrom_echoIter κ (κ + 1) [true] y2
      let r0 : execSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit (.inr ()) := ()
      let y' : M2.State := (PUnit.unit, t')
      have h1 : (M1.handle (.inr ())).run x = pure (r0, x) := by
        rcases x with ⟨⟨⟩, x2⟩
        simp only [M1, r0, Machine.comp, liftAdversary, Machine.liftRight, silentUnitAdv,
          StateT.run, Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
        rfl
      have h2 : (M2.handle (.inr ())).run (PUnit.unit, y2) = pure (r0, y') := by
        simp only [M2, r0, y', Machine.comp, liftAdversary, Machine.liftRight, fsigEchoDoublingSim,
          StateT.run, ↓reduceIte, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
        rw [show Machine.liftRightProgram _ (OracleComp.iterate (κ + 1) fsigVerifyEchoStep [true]) =
            OracleComp.iterate (κ + 1) (fun u => Machine.liftRightProgram _ (fsigVerifyEchoStep u))
              [true] from OracleComp.interpret_iterate _ (κ + 1) fsigVerifyEchoStep [true],
          Machine.runFrom_bind, ht', pure_bind, Machine.runFrom_pure, map_pure]
        rfl
      rw [h1, h2, pure_bind, pure_bind]
      exact hk r0 x y'
  obtain ⟨s1, _⟩ := M1.init.eval.support_nonempty
  obtain ⟨s2, _⟩ := M2.init.eval.support_nonempty
  have he1 (s : M1.State) := congrArg (fun p => (Machine.closeProgram p).eval) (hrun s s2)
  have he2 (s : M2.State) := congrArg (fun p => (Machine.closeProgram p).eval)
    ((hrun s1 s).symm.trans (hrun s1 s2))
  change (Machine.closeProgram (M1.link (Z κ z))).eval =
    (Machine.closeProgram (M2.link (Z κ z))).eval
  simp only [Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, he1, he2, PMF.bind_const]

private theorem eval_exec_fsigEchoDoublingSim_eq (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit)
    (κ : ℕ) (z : List Bool) :
    (exec (jucSigProtocol 2) silentUnitAdv C Z κ z).eval =
      (exec (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim C Z κ z).eval := by
  by_cases hC : C = ({0, 1} : Finset (Fin 2))
  · exact hC ▸ eval_exec_fsigEchoDoublingSim_all Z κ z
  · have hAbs : absorbAdversary C fsigEchoDoublingSim Z =
        absorbAdversary C (compSim (jucSigSim 2) silentUnitAdv) Z :=
      funext fun κ' => funext fun z' => absorb_fsigEchoDoublingSim_of_ne hC Z κ' z'
    rw [congrArg ProbComp.eval (exec_eq_exec_dummy _ silentUnitAdv C Z κ z),
      eval_exec_jucSig_eq 2 C (absorbAdversary C silentUnitAdv Z) κ z,
      ← congrArg ProbComp.eval (exec_compSim _ (jucSigSim 2) silentUnitAdv C Z κ z),
      congrArg ProbComp.eval
        (exec_eq_exec_dummy _ (compSim (jucSigSim 2) silentUnitAdv) C Z κ z),
      ← hAbs, ← congrArg ProbComp.eval (exec_eq_exec_dummy _ fsigEchoDoublingSim C Z κ z)]

/-- Single-query environment that pings the adversary once on the unit control port and outputs
`true`. -/
private def jucPingEnv :
    Environment 2 (SubSessionInput (Fin 2) SigInput) SigOutput Unit Unit := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Unit Unit) (Sum.inr ())
  pure true

private theorem jucPingEnv_isPPT :
    jucPingEnv.IsPPT (jucPartyPort 2) ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩ := by
  let uPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩
  let iE := WordInterface.exec (jucPartyPort 2) uPort
  have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBits) (uPort.query ()))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  refine (hq.map (ComputableInPolyTime.const (encIn := encBits) (encOut := encBool) true)).congr
    fun e _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      rw [Functor.map_map, map_eq_bind_pure_comp]
      simp only [jucPingEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inr, Sum.elim_inr,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rfl)

private theorem repliesFitOn_fsigEchoStep (κ L : ℕ) (w : List Bool) {α : Type}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucIdealQ 2)
        (RoutedNetR SigOutput SigBackR)) α)
    (t : MultiSessionState 2 (Fin 2) SigState)
    (hpv0 : (jucCopy t 0).pendingVerify = none)
    (hfit : RepliesFitOn (corruptRouter ({0, 1} : Finset (Fin 2))
        ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
      WordInterface.empty (WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)) 0 L
      (fun q => q.1.elim)
      (Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
        (fsigVerifyEchoStep w) >>= cont) t PUnit.unit) :
    ∃ t', (jucCopy t' 0).pendingVerify = none ∧ (w ++ w).length + 7 ≤ L ∧
      RepliesFitOn (corruptRouter ({0, 1} : Finset (Fin 2))
          ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
        WordInterface.empty (WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)) 0 L
        (fun q => q.1.elim) (cont (w ++ w)) t' PUnit.unit := by
  let M := corruptRouter ({0, 1} : Finset (Fin 2)) ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1})
  let iE := WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)
  have step : ∀ {q : JucIdealQ 2} {k : _ → ProbOracleComp _ α} {s0},
      RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim)
        (ProbOracleComp.query (.inr q) >>= k) s0 PUnit.unit →
      ((jucIdealNetPort 2).reply (jucMultiNet {0, 1} q s0).1).length ≤ L ∧
        RepliesFitOn M WordInterface.empty iE 0 L (fun q => q.1.elim)
          (k (jucMultiNet {0, 1} q s0).1) (jucMultiNet {0, 1} q s0).2 PUnit.unit := by
    intro q k s0 h
    generalize hp : (ProbOracleComp.query (spec := protocolSpec 2 _ _ _ _) (Sum.inr q) >>= k) =
      prog at h
    cases h with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hnet : (M.handle (.inr q)).run s0 = pure (jucMultiNet {0, 1} q s0 : _ × M.State) :=
        multi_router_net 2 κ {0, 1} q s0
      have hm : ((jucMultiNet {0, 1} q s0 : _ × M.State), PUnit.unit) ∈
          (ProbOracleComp.runWith (fun q => q.1.elim)
            (ProbOracleComp.lowerWith WordInterface.empty 0 ((M.handle (.inr q)).run s0))
            PUnit.unit).support := by
        rw [runWith_lowerWith_empty, hnet]
        exact (PMF.mem_support_map_iff _ _ _).mpr
          ⟨_, Machine.mem_support_closeEval_pure.mpr rfl, rfl⟩
      exact ⟨fits _ hm, next _ hm⟩
  simp only [fsigVerifyEchoStep, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    Machine.liftRightProgram_pure, bind_assoc, pure_bind] at hfit
  let t1 := (jucMultiNet {0, 1} (.inl ((1 : Fin 2), ⟨(0 : Fin 2), .verify [] [] (w ++ w)⟩)) t).2
  obtain ⟨hlen, hfit3⟩ := step (step hfit).2
  have hpv : (jucCopy t1 0).pendingVerify = some ([], [], w ++ w) := by
    simp only [t1, jucMultiNet_inl, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte,
      jucMultiInput, jucCopy_update, Function.update_self, fsigOnInput_one,
      SigSlots.onVerifier, hpv0, Option.isNone_none]
  have hrep : (jucMultiNet {0, 1} (.inr ⟨(0 : Fin 2), .pollVerify⟩) t1).1 =
      .inr (.verifyPending (some ([], [], w ++ w))) := by
    change Sum.inr (SigBackR.verifyPending (jucCopy t1 0).pendingVerify) = _
    rw [hpv]
  rw [hrep] at hlen
  have hlen7 : ((jucIdealNetPort 2).reply (.inr (.verifyPending (some ([], [], w ++ w))))).length =
      (w ++ w).length + 7 := rfl
  let t2 := (jucMultiNet {0, 1} (.inr ⟨(0 : Fin 2), .pollVerify⟩) t1).2
  have hpv2 : (jucCopy t2 0).pendingVerify = some ([], [], w ++ w) := by
    change (jucCopy { t1 with sessions := Function.update t1.sessions 0 (some (jucCopy t1 0)) }
      0).pendingVerify = _
    rw [jucCopy_update, Function.update_self, hpv]
  have hpv3 : (jucCopy (jucMultiNet {0, 1} (.inr ⟨(0 : Fin 2), .deliverVerify false⟩) t2).2
      0).pendingVerify = none := by
    let upd := Function.update t2.sessions 0
      (some (fsigOnBackdoor (.deliverVerify false) (jucCopy t2 0)).2)
    change (jucCopy { t2 with sessions := upd } 0).pendingVerify = none
    dsimp only [upd]
    rw [jucCopy_update, Function.update_self]
    simp only [fsigOnBackdoor, hpv2]
  exact ⟨_, hpv3, by omega, by
    simpa only [t1, t2, hrep, extractVerifySig] using (step hfit3).2⟩

private theorem repliesFitOn_fsigEchoIter (κ L k : ℕ) (w : List Bool) {α : Type}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput (JucIdealQ 2)
        (RoutedNetR SigOutput SigBackR)) α)
    (t : MultiSessionState 2 (Fin 2) SigState)
    (hpv0 : (jucCopy t 0).pendingVerify = none)
    (hfit : RepliesFitOn (corruptRouter ({0, 1} : Finset (Fin 2))
        ((fsig.multiSession (Fin 2)).toProtocol κ {0, 1}))
      WordInterface.empty (WordInterface.exec (jucPartyPort 2) (jucIdealNetPort 2)) 0 L
      (fun q => q.1.elim)
      (OracleComp.iterate k (fun u =>
        Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
          (fsigVerifyEchoStep u)) w >>= cont) t PUnit.unit)
    (hk : 0 < k) :
    2 ^ k * w.length + 7 ≤ L := by
  induction k generalizing w t with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    obtain ⟨t1, hpv1, hlen, hnext⟩ := repliesFitOn_fsigEchoStep κ L w _ t hpv0 hfit
    cases k with
    | zero =>
      simp only [List.length_append] at hlen ⊢
      omega
    | succ k' =>
      have hrec := ih (w ++ w) t1 hpv1 hnext (Nat.succ_pos k')
      simp only [List.length_append, pow_succ] at hrec ⊢
      linarith

private theorem not_protocolCap_fsigEchoDoublingSim :
    ¬ Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
        (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim {0, 1} jucPingEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hcap_le : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  let t0 : MultiSessionState 2 (Fin 2) SigState :=
    { secParam := κ, corrupted := {0, 1}, sessions := fun _ => none }
  have hfit := hreach ⟨κ, 0, []⟩ PUnit (fun q => q.1.elim) PUnit.unit t0
    ((PMF.mem_support_pure_iff _ _).mpr rfl)
  have habs : absorbAdversary ({0, 1} : Finset (Fin 2)) fsigEchoDoublingSim jucPingEnv κ [] =
      OracleComp.iterate (κ + 1) (fun u =>
        Machine.liftRightProgram (partySpec 2 (SubSessionInput (Fin 2) SigInput) SigOutput)
          (fsigVerifyEchoStep u)) [true] >>= fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, jucPingEnv, fsigEchoDoublingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, ↓reduceIte,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_pure, map_bind, map_pure, bind_assoc]
    rw [show Machine.liftRightProgram _ (OracleComp.iterate (κ + 1) fsigVerifyEchoStep [true]) =
        OracleComp.iterate (κ + 1) (fun u => Machine.liftRightProgram _ (fsigVerifyEchoStep u))
          [true] from OracleComp.interpret_iterate _ (κ + 1) fsigVerifyEchoStep [true]]
  rw [habs] at hfit
  have hlow := repliesFitOn_fsigEchoIter κ (cap ⟨κ, 0, []⟩) (κ + 1) [true]
    (fun _ => pure true) t0 rfl hfit (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hlow
  omega

-- Negative `#10521` self-echoing witness against `fsig.multiSession (Fin 2)`:
-- `fsigEchoDoublingSim` is a valid `Computational.Witness` for `jucSigSource 2` to uncapped
-- `jucSigTarget 2 Unit Unit` (`Profile.all`) against `silentUnitAdv` (advantage 0 for every
-- `C, Z, κ, z`, and `jucPingEnv` is tested by `jucSigSource 2`), yet fails `ProtocolCap` on
-- `fsig.multiSession (Fin 2)` and is rejected by `jucSigExecCutTarget 2` (`Profile.execCut`).
example :
    let uPort : WordPort Unit Unit := ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩
    (jucSigSource 2 uPort).Eligible uPort silentUnitAdv ∧
    (jucSigSource 2 uPort).Tests (jucPartyPort 2) uPort silentUnitAdv {0, 1} jucPingEnv ∧
    Computational.Witness (jucPartyPort 2) uPort
      (jucSigSource 2 uPort) (jucSigTarget 2 Unit Unit)
      (jucSigProtocol 2) (fsig.multiSession (Fin 2)).toProtocol
      silentUnitAdv fsigEchoDoublingSim ∧
    ¬ Computational.ProtocolCap (jucPartyPort 2) (jucBackPort 2)
      (fsig.multiSession (Fin 2)).toProtocol fsigEchoDoublingSim {0, 1} jucPingEnv ∧
    ¬ (jucSigExecCutTarget 2 uPort).Tests (jucPartyPort 2) uPort
      fsigEchoDoublingSim {0, 1} jucPingEnv :=
  ⟨⟨silentUnitAdv_isPPT, silentUnitAdv_admissible⟩,
    ⟨jucPingEnv_isPPT, trivial⟩,
    { eligible := ⟨fsigEchoDoublingSim_isPPT, trivial⟩
      carry _ _ h := ⟨h.1, trivial⟩
      close C Z _ := Computational.Close.of_eval_eq (eval_exec_fsigEchoDoublingSim_eq C Z) },
    not_protocolCap_fsigEchoDoublingSim,
    fun h => not_protocolCap_fsigEchoDoublingSim h.2.2⟩

end ExecCutHardening

end CslibFrontierTests.Crypto.UCJointStateComposed
