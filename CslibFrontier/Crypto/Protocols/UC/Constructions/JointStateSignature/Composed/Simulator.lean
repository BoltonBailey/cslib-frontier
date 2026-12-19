/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-model dummy simulator and execution-law equivalence for JUC signatures

Defines the state record `JucPlainSimState` and explicit plain-model dummy simulator
`jucSigPlainDummySim m S` (clamping key words via shared `clampWord` and maintaining an amortized
unary `pendingSignLen` reserve so rejected deliveries preserve the cached reserve). Cross-module
internal helpers consumed by `SimulatorCert` and `Realize` (`keyBound`, `computable_keyBound`,
`keyGen_le_keyBound`, `plainFwdR`, `optSignLen`, `compSim_hybridSim_sigSim_isPPT`,
`eval_exec_compSim_plainDummySim_eq`) live under `Cslib.Crypto.Protocols.UC.JucPlainInternal`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Strict PPT of `hybridSim (sigSim S)` (opaque `sigSimCertificate`) -/

section HybridSimPPT

private theorem sigSim_handle_snd_eq (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigNetQ) (k : List Bool × List Bool) :
    ((sigSim S κ C).handle q).run k =
      (fun r => (r.1, k)) <$> ((sigSim S κ C).handle q).run k := by
  rcases q with p | (_ | _ | _)
  · simp [sigSim, StateT.run]
  · simp [sigSim, StateT.run]
  · simp only [sigSim, StateT.run, map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | (_ | (_ | msg) | _ | _) <;> simp [map_bind, map_pure]
  · simp only [sigSim, StateT.run, map_bind]
    refine bind_congr fun r => ?_
    rcases r with _ | (_ | _ | (_ | ⟨pk, msg, sig⟩) | _) <;> simp [map_pure]

private theorem hybridSim_sigSim_snd_eq (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (s : List Bool × List Bool)
    (y : JucPlainRoutedR × (List Bool × List Bool))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucRealNetPort m))
      p.replyBound (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) p.secParam p.corrupted).handle q).run s))) :
    y.2 = s := by
  rcases q with p' | q' | q'
  · supp_cases hy [hybridSim, hybridSimMachine, StateT.run, StateT.lift, map_eq_bind_pure_comp,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
    rfl
  · supp_cases hy [hybridSim, hybridSimMachine, StateT.run, StateT.lift, map_eq_bind_pure_comp,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
    rfl
  · supp_cases hy [hybridSim, hybridSimMachine, StateT.run, Functor.map, StateT.map, liftSubNet,
      OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨z, hz, rfl⟩
    have hz' : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
        (p.replyBound + (sigIdealNetPort.reply (.inl none)).length)
        (((sigSim S p.secParam p.corrupted).handle q').run s)) :=
      support_lowerWith_liftSubNet (jucPartyPort m) (jucTickPort m) sigPartyPort
        sigBackPort p.replyBound _ hz
    dsimp only [ProbOracleComp.lowerWith] at hz'
    rw [sigSim_handle_snd_eq S p.secParam p.corrupted q' s] at hz'
    have hz'' := (congrArg (fun p => z ∈ OracleComp.support p)
      (ProbOracleComp.simulate_map ((WordInterface.net sigIdealNetPort).lowerQuery
          (p.replyBound + (sigIdealNetPort.reply (.inl none)).length))
        (fun y : RoutedNetR SigOutput Unit × (List Bool × List Bool) => (y.1, s))
        (((sigSim S p.secParam p.corrupted).handle q').run s))).mp hz'
    supp_cases hz''
    rfl

/-- Internal certificate (consumed by `Realize`): `compSim (hybridSim (sigSim S)) A` is
strict-PPT whenever `A` is strict-PPT. -/
theorem JucPlainInternal.compSim_hybridSim_sigSim_isPPT (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : A.IsPPT (jucSigPlainNetPort m) control) :
    (compSim (hybridSim (sigSim S)) A).IsPPT (jucRealNetPort m) control := by
  obtain ⟨a⟩ := hA
  exact a.isPPT_comp_of_replyBounded_nongrowing
    ((sigSimCertificate S).hybridSim (jucPartyPort m) (jucTickPort m)
      sigPartyPort sigTickPort sigBackPort)
    ((sigSim_isReplyBounded S).hybridSim (jucPartyPort m) (jucTickPort m))
    fun p q s y hy => by
      rw [hybridSim_sigSim_snd_eq m S p q s y hy]

end HybridSimPPT

/-! ### Plain-model dummy simulator via opaque `jucSigSimCertificate` and amortized potential -/

/-- State of `jucSigPlainDummySim m S`: inner `jucSigSim` state, sampled signature key pair, and
cached unary length reserve `pendingSignLen` (`0` when no signature is pending, `msg.length + 1`
when `msg` is pending) used to amortize superlinear signature-length growth across `.tickSign`
activations. -/
structure JucPlainSimState where
  /-- Inner `jucSigSim` state tracking `fsig` verification key, pending slots, and tables. -/
  sigState : SigState
  /-- Public verification key sampled by `S.keyGen κ`. -/
  pk : List Bool
  /-- Secret signing key sampled by `S.keyGen κ`. -/
  sk : List Bool
  /-- Amortized unary pending-signature length reserve (`0` or `msg.length + 1`). -/
  pendingSignLen : ℕ

section PlainDummySim

private theorem exists_key_bound (S : WordSignatureScheme) :
    ∃ ck dk : ℕ, ∀ κ (k : List Bool × List Bool), k ∈ (S.keyGen κ).eval.support →
      k.1.length ≤ ck * (κ + 1) ^ dk ∧ k.2.length ≤ ck * (κ + 1) ^ dk := by
  obtain ⟨ck, dk, hck⟩ := S.keyGen_ppt.length_le
  refine ⟨ck, dk, fun κ k hk => ?_⟩
  have h := hck κ k hk
  simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at h
  exact ⟨by omega, by omega⟩

/-- Internal polynomial key-length bound extracted from `S.keyGen_ppt`. -/
noncomputable def JucPlainInternal.keyBound (S : WordSignatureScheme) (κ : ℕ) : ℕ :=
  let b := exists_key_bound S; b.choose * (κ + 1) ^ b.choose_spec.choose

/-- Internal polytime computability of `JucPlainInternal.keyBound S` in unary. -/
theorem JucPlainInternal.computable_keyBound (S : WordSignatureScheme) :
    ComputableInPolyTime (JucPlainInternal.keyBound S) encUnary encUnary := by
  unfold JucPlainInternal.keyBound; fun_prop

/-- Internal key-length bound guarantee for `S.keyGen_ppt`: every supported key pair fits
componentwise within `JucPlainInternal.keyBound S κ`. -/
theorem JucPlainInternal.keyGen_le_keyBound (S : WordSignatureScheme) {κ : ℕ}
    {k : List Bool × List Bool} (hk : k ∈ (S.keyGen κ).eval.support) :
    k.1.length ≤ JucPlainInternal.keyBound S κ ∧ k.2.length ≤ JucPlainInternal.keyBound S κ :=
  (exists_key_bound S).choose_spec.choose_spec κ k hk

/-- Internal reply map from `JucRoutedR` to `JucPlainRoutedR` for forwarded activations. -/
@[expose] def JucPlainInternal.plainFwdR : JucRoutedR → JucPlainRoutedR
  | .inl o => .inl o
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr (.inl o)) => .inr (.inr (.inl o))
  | .inr (.inr (.inr _)) => .inr (.inr (.inl none))

/-- Internal unary cache encoding `none ↦ 0` and `some msg ↦ msg.length + 1`. -/
@[expose] def JucPlainInternal.optSignLen : Option (List Bool) → ℕ
  | none => 0
  | some msg => msg.length + 1

/-- Plain-model simulator for `dummyAdversary` against `jucSigPlainProtocol m S`. Identically
distributed to `compSim (jucSigSim m) (hybridSim (sigSim S))` on every execution, while clamping
key words at `JucPlainInternal.keyBound S κ` and caching `pendingSign` length so its strict-PPT
certificate invokes `jucSigSimCertificate m` as an opaque codec/certificate with an amortized
unary potential (while operational equivalence inspects `jucSigSim`). -/
@[expose] noncomputable def jucSigPlainDummySim (m : ℕ) (S : WordSignatureScheme) :
    ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR :=
  fun κ C =>
    let jcall (q : JucRoutedQ m) (e : SigState) := ((jucSigSim m κ C).handle q).run e
    let runFwd (fq : JucRoutedQ m) :
        StateT JucPlainSimState
          (ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR)))
          JucPlainRoutedR := fun st => do
      let (r0, e0) ← jcall (.inr (.inr (.inr .pollSign))) st.sigState
      let (r, e1) ← jcall fq e0
      let (r1, e2) ← jcall (.inr (.inr (.inr .pollSign))) e1
      let cs' := if (signRequest (subReply r0)).isNone then
          JucPlainInternal.optSignLen (signRequest (subReply r1))
        else st.pendingSignLen
      return (JucPlainInternal.plainFwdR r, { st with sigState := e2, pendingSignLen := cs' })
    { State := JucPlainSimState
      init := do
        let keys ← S.keyGen κ
        return ⟨{ signerCorrupt := decide ((0 : Fin 2) ∈ C) }, keys.1, keys.2, 0⟩
      handle
        | .inl p => runFwd (.inl p)
        | .inr (.inl jn) => runFwd (.inr (.inl jn))
        | .inr (.inr (.inl p)) => runFwd (.inr (.inr (.inl p)))
        | .inr (.inr (.inr .tickKeyGen)) => fun st => do
          let pk := clampWord (JucPlainInternal.keyBound S κ) st.pk
          let (_, e') ← jcall (.inr (.inr (.inr (.deliverKeyGen pk)))) st.sigState
          return (.inr (.inr (.inr ())), { st with sigState := e' })
        | .inr (.inr (.inr .tickSign)) => fun st => do
          let (r0, e0) ← jcall (.inr (.inr (.inr .pollSign))) st.sigState
          match signRequest (subReply r0) with
          | some msg =>
            if msg.length + 1 ≤ st.pendingSignLen then do
              let sig ← ProbOracleComp.sample
                (S.sign (clampWord (JucPlainInternal.keyBound S κ) st.sk) msg)
              let (_, e') ← jcall (.inr (.inr (.inr (.deliverSign sig)))) e0
              let (r1, e'') ← jcall (.inr (.inr (.inr .pollSign))) e'
              let cs' := if (signRequest (subReply r1)).isNone then 0 else st.pendingSignLen
              return (.inr (.inr (.inr ())), { st with sigState := e'', pendingSignLen := cs' })
            else return (.inr (.inr (.inr ())), { st with sigState := e0 })
          | none => return (.inr (.inr (.inr ())), { st with sigState := e0 })
        | .inr (.inr (.inr .tickVerify)) => fun st => do
          let (r0, e0) ← jcall (.inr (.inr (.inr .pollVerify))) st.sigState
          match verifyRequest (subReply r0) with
          | some (pk, msg, sig) => do
            let (_, e') ← jcall (.inr (.inr (.inr (.deliverVerify (S.verify pk msg sig))))) e0
            return (.inr (.inr (.inr ())), { st with sigState := e' })
          | none => return (.inr (.inr (.inr ())), { st with sigState := e0 }) }

/-! ### Execution-law bridge via `Machine.runFrom_map_state` -/

open JucPlainInternal (keyBound plainFwdR optSignLen)

attribute [local uc_norm] jucSigSim_handle_pollSign jucSigSim_handle_pollVerify

private def liftPlainState (keys : List Bool × List Bool) (e : SigState) : JucPlainSimState :=
  ⟨e, keys.1, keys.2, optSignLen e.pendingSign⟩

private theorem compSim_jucSig_handle_run (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool) (e : SigState) :
    ((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e) =
      (fun p => (p.1.1, (p.1.2, p.2))) <$>
        (jucSigSim m κ C).runFrom
          (((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle q).run keys) e := rfl

private theorem compSim_jucSig_run_pass (m κ : ℕ)
    (C : Finset (Fin 2)) (fq : JucRoutedQ m) (keys : List Bool × List Bool) (e : SigState) :
    (fun p : (JucPlainRoutedR × (List Bool × List Bool)) × SigState => (p.1.1, (p.1.2, p.2))) <$>
      (jucSigSim m κ C).runFrom
        (queryNet fq >>= fun a => pure (outerReply a, keys)) e =
      (fun y : JucRoutedR × SigState => (outerReply y.1, (keys, y.2))) <$>
        ((jucSigSim m κ C).handle fq).run e := by
  uc_norm [queryNet]
  exact (map_eq_bind_pure_comp _ _ _).symm

private theorem jucSim_runFrom_liftSubNet_query (m κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 SigInput SigBackQ) {α : Type}
    (k : RoutedNetR SigOutput SigBackR → ProbOracleComp (netSpec (JucRoutedQ m) JucRoutedR) α)
    (e : SigState) :
    (jucSigSim m κ C).runFrom
      (liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (queryNet sq) >>= k) e =
      ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= fun y =>
        (jucSigSim m κ C).runFrom (k (subReply y.1)) y.2 := by
  have hq : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (queryNet sq) =
      (subReply : JucRoutedR → RoutedNetR SigOutput SigBackR) <$>
        queryNet (NetQ := JucRoutedQ m) (.inr (.inr sq)) :=
    OracleComp.interpret_query _ (Sum.inr sq)
  uc_norm [hq, queryNet]

private theorem compSim_hybridSim_sigSim_keys_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool) (e : SigState) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) =
      (fun y => (y.1, (keys, y.2.2))) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) := by
  rw [compSim_jucSig_handle_run]
  rcases q with pr | jn | sq
  · uc_norm [compSim_jucSig_run_pass]
  · refine (compSim_jucSig_run_pass m κ C (.inr (.inl jn)) keys e).trans ?_
    exact (Functor.map_map _ (fun y : JucPlainRoutedR × ((List Bool × List Bool) × SigState) =>
      (y.1, (keys, y.2.2))) _).symm.trans
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl jn)) keys e).symm)
  · have hsub : ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle (.inr (.inr sq))).run keys =
        Prod.map (fun r => (.inr (.inr r) : JucPlainRoutedR)) id <$>
          liftSubNet (((sigSim S κ C).handle sq).run keys) :=
      (OracleComp.interpret_bind _ _ _).trans
        ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans
          (map_eq_bind_pure_comp _ _ _).symm)
    have hp : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit) (((sigSim S κ C).handle sq).run keys) =
        (fun y : RoutedNetR SigOutput Unit × (List Bool × List Bool) => (y.1, keys)) <$>
          liftSubNet (((sigSim S κ C).handle sq).run keys) :=
      (congrArg liftSubNet (sigSim_handle_snd_eq S κ C sq keys)).trans
        (OracleComp.interpret_map _ _ _)
    rw [hsub]
    conv_lhs => rw [hp]
    uc_norm [Machine.runFrom_map]

private theorem compSim_jucSig_run_sub_query (m κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 SigInput SigBackQ)
    (f : RoutedNetR SigOutput SigBackR → RoutedNetR SigOutput Unit)
    (keys : List Bool × List Bool) (e : SigState) :
    (fun p : (JucPlainRoutedR × (List Bool × List Bool)) × SigState => (p.1.1, (p.1.2, p.2))) <$>
      (jucSigSim m κ C).runFrom
        (liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit)
          ((queryNet sq >>= fun r => pure (f r, keys)) >>= fun y =>
            pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2))) e =
      ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= fun y =>
        pure (.inr (.inr (f (subReply y.1))), (keys, y.2)) := by
  have hi : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit)
      ((queryNet sq >>= fun r => pure (f r, keys)) >>= fun y =>
        pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2)) =
      liftSubNet (queryNet sq) >>= fun r => pure (.inr (.inr (f r)), keys) := by
    uc_norm [liftSubNet]
  uc_norm [hi, jucSim_runFrom_liftSubNet_query]

private theorem jucSigSim_inr_inr_bind {α : Type} (m κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 SigInput SigBackQ) (e : SigState)
    (f g : JucRoutedR × SigState → ProbOracleComp (netSpec (JucIdealQ m)
      (RoutedNetR SigOutput SigBackR)) α)
    (h : f (.inr (.inr (sigRoutedNet C sq e).1), (sigRoutedNet C sq e).2) =
      g (.inr (.inr (sigRoutedNet C sq e).1), (sigRoutedNet C sq e).2)) :
    ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= f =
      ((jucSigSim m κ C).handle (.inr (.inr sq))).run e >>= g := by
  simp only [jucSigSim, StateT.run]
  cases jucForward (m := m) C e sq <;>
    simp only [bind_assoc, pure_bind, h]

private theorem sigRoutedCall_pendingSign_of_some (C : Finset (Fin 2)) (i : Fin 2)
    (x : SigInput) {e : SigState} {msg : List Bool} (he : e.pendingSign = some msg) :
    (sigRoutedCall C i x e).2.pendingSign = some msg := by
  by_cases hc : i ∈ C
  · simp only [sigRoutedCall, hc, ↓reduceIte, he]
  · simp only [sigRoutedCall, hc, ↓reduceIte, fsigOnInput]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        simp only [SigSlots.onInput, ↓reduceIte, SigSlots.onSigner, he,
          Option.isNone_some, Bool.and_false, Bool.false_eq_true]
      split_ifs <;> first | rfl | exact he
    · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
        simp only [SigSlots.onInput, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
          SigSlots.onVerifier, he]
      split_ifs <;> first | rfl | exact he

private theorem compSim_jucSig_run_sub_poll (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (t : SigNetQ) (sq : RoutedNetQ 2 SigInput SigBackQ)
    (body : RoutedNetR SigOutput SigBackR →
      ProbOracleComp (netSpec (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR))
        (RoutedNetR SigOutput Unit × (List Bool × List Bool)))
    (keys : List Bool × List Bool) (e : SigState) (pollVal : JucRoutedR)
    (hsim : ((sigSim S κ C).handle (.inr t)).run keys = queryNet sq >>= body)
    (hpoll : ((jucSigSim m κ C).handle (.inr (.inr sq))).run e = pure (pollVal, e)) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
      (.inr (.inr (.inr t)))).run (keys, e)) =
      (fun p => (p.1.1, (p.1.2, p.2))) <$>
        (jucSigSim m κ C).runFrom
          (liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
            (NetQ := JucNetQ m) (NetR := Unit)
            (body (subReply pollVal) >>= fun y =>
              pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2))) e := by
  rw [compSim_jucSig_handle_run]
  have hq : ((hybridSim (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (NetQ := JucNetQ m) (NetR := Unit) (sigSim S) κ C).handle
      (.inr (.inr (.inr t)))).run keys =
      liftSubNet (queryNet sq) >>= fun r =>
        liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (NetQ := JucNetQ m) (NetR := Unit)
          (body r >>= fun y => pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2)) := by
    change liftSubNet ((((sigSim S κ C).handle (.inr t)).run keys) >>= _) = _
    rw [hsim]
    uc_norm [liftSubNet]
  refine (congrArg _ (congrArg (fun p => (jucSigSim m κ C).runFrom p e) hq)).trans ?_
  refine (congrArg _ (jucSim_runFrom_liftSubNet_query m κ C sq _ e)).trans ?_
  uc_norm [hpoll]

private theorem compSim_jucSig_run_tickSign (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool) (e : SigState) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
      (.inr (.inr (.inr .tickSign)))).run (keys, e)) =
      match e.pendingSign with
      | none => pure (.inr (.inr (.inr ())), (keys, e))
      | some msg =>
        ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          ((jucSigSim m κ C).handle (.inr (.inr (.inr (.deliverSign sig))))).run e >>= fun y =>
            pure (.inr (.inr (.inr ())), (keys, y.2)) := by
  refine (compSim_jucSig_run_sub_poll m S κ C .tickSign (.inr .pollSign) _ keys e
    (.inr (.inr (.inr (.signPending e.pendingSign)))) rfl rfl).trans ?_
  dsimp only [subReply, signRequest]
  cases e.pendingSign with
  | none => uc_norm [liftSubNet]
  | some msg =>
    have hsamp : liftSubNet (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (NetQ := JucNetQ m) (NetR := Unit)
        (((ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          (queryNet (.inr (.deliverSign sig)) :
            ProbOracleComp (netSpec (RoutedNetQ 2 SigInput SigBackQ)
              (RoutedNetR SigOutput SigBackR)) _) >>= fun _ => pure (.inr (), keys)) >>= fun y =>
          pure ((.inr (.inr y.1) : JucPlainRoutedR), y.2))) =
        ProbOracleComp.sample (S.sign keys.2 msg) >>= fun sig =>
          liftSubNet (queryNet (.inr (.deliverSign sig))) >>= fun _ =>
            pure (.inr (.inr (.inr ())), keys) := by
      simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure,
        bind_assoc, pure_bind]
      congr 1
      exact (ProbOracleComp.interpret_sample _ _ _).trans
        (OracleComp.substitute_eq_interpret _ _).symm
    uc_norm [hsamp, Machine.runFrom_sample_bind, jucSim_runFrom_liftSubNet_query]

private theorem plainDummySim_handle_lift_tickSign (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr .tickSign)))).run
        (liftPlainState keys e) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr .tickSign)))).run (keys, e)) := by
  rw [compSim_jucSig_run_tickSign]
  uc_norm [jucSigPlainDummySim]
  dsimp only [StateT.run, subReply, signRequest, liftPlainState]
  rcases e with ⟨⟨kgp, ps, so, pv, vo⟩, sc, vk, sp, vt⟩
  cases ps with
  | none => uc_norm
  | some msg =>
    let e : SigState := ⟨⟨kgp, some msg, so, pv, vo⟩, sc, vk, sp, vt⟩
    uc_norm [optSignLen, le_refl, ↓reduceIte, clampWord_of_le hsk]
    refine bind_congr fun sig => jucSigSim_inr_inr_bind m κ C (.inr (.deliverSign sig)) e _ _ ?_
    uc_norm [subReply, signRequest, liftPlainState, sigRoutedNet_inr, fsigOnBackdoor, e]
    cases e.acceptsSig msg sig <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Option.isNone_some]

private theorem compSim_jucSig_run_tickVerify (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool) (e : SigState) :
    (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
      (.inr (.inr (.inr .tickVerify)))).run (keys, e)) =
      match e.pendingVerify with
      | none => pure (.inr (.inr (.inr ())), (keys, e))
      | some trip =>
        ((jucSigSim m κ C).handle
            (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2)))))).run e >>=
          fun y => pure (.inr (.inr (.inr ())), (keys, y.2)) := by
  refine (compSim_jucSig_run_sub_poll m S κ C .tickVerify (.inr .pollVerify) _ keys e
    (.inr (.inr (.inr (.verifyPending e.pendingVerify)))) rfl rfl).trans ?_
  dsimp only [subReply, verifyRequest]
  cases e.pendingVerify with
  | none => uc_norm [liftSubNet]
  | some trip =>
    exact compSim_jucSig_run_sub_query m κ C
      (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2))) (fun _ => .inr ()) keys e

private theorem plainDummySim_handle_lift_ticks (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (tk : SigNetQ) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ) (e : SigState) :
    ((jucSigPlainDummySim m S κ C).handle (.inr (.inr (.inr tk)))).run (liftPlainState keys e) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle
        (.inr (.inr (.inr tk)))).run (keys, e)) := by
  cases tk with
  | tickKeyGen =>
    have hps : (sigRoutedNet C (.inr (.deliverKeyGen keys.1)) e).2.pendingSign = e.pendingSign := by
      by_cases hc : e.signerCorrupt <;> cases e.vk <;>
        simp only [sigRoutedNet_inr, fsigOnBackdoor, hc]
      all_goals split_ifs
      all_goals rfl
    have hR := compSim_jucSig_run_sub_query m κ C (.inr (.deliverKeyGen keys.1))
      (fun _ => .inr ()) keys e
    refine Eq.trans ?_ (congrArg _ hR.symm)
    dsimp only [jucSigPlainDummySim, StateT.run, liftPlainState]
    rw [clampWord_of_le hpk]
    uc_norm
    refine jucSigSim_inr_inr_bind m κ C (.inr (.deliverKeyGen keys.1)) e _ _ ?_
    uc_norm [hps]
  | tickSign => exact plainDummySim_handle_lift_tickSign m S κ C keys hsk e
  | tickVerify =>
    rw [compSim_jucSig_run_tickVerify m S κ C keys e]
    uc_norm [jucSigPlainDummySim]
    dsimp only [StateT.run, subReply, verifyRequest, liftPlainState]
    cases he : e.pendingVerify with
    | none => uc_norm
    | some trip =>
      rcases trip with ⟨pk, msg, sig⟩
      uc_norm
      refine jucSigSim_inr_inr_bind m κ C
        (.inr (.deliverVerify (S.verify pk msg sig))) e _ _ ?_
      uc_norm [liftPlainState, sigRoutedNet_inr, fsigOnBackdoor, he]

private theorem plainDummySim_runFwd_eq (m : ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (keys : List Bool × List Bool) (e : SigState) (fq : JucRoutedQ m) :
    (do
      let (r0, e0) ← ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e
      let (r, e1) ← ((jucSigSim m κ C).handle fq).run e0
      let (r1, e2) ← ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e1
      let cs' := if (signRequest (subReply r0)).isNone then
          optSignLen (signRequest (subReply r1))
        else optSignLen e.pendingSign
      return (plainFwdR r, (⟨e2, keys.1, keys.2, cs'⟩ : JucPlainSimState))) =
    ((jucSigSim m κ C).handle fq).run e >>= fun y =>
      pure (plainFwdR y.1, ⟨y.2, keys.1, keys.2,
        if e.pendingSign.isNone then optSignLen y.2.pendingSign
        else optSignLen e.pendingSign⟩) := by
  uc_norm [subReply, signRequest]

private theorem optSignLen_ite_eq {e e' : SigState}
    (h : ∀ msg, e.pendingSign = some msg → e'.pendingSign = some msg) :
    (if e.pendingSign.isNone then optSignLen e'.pendingSign else optSignLen e.pendingSign) =
      optSignLen e'.pendingSign := by
  cases he : e.pendingSign with
  | none => simp only [Option.isNone_none, ↓reduceIte]
  | some msg => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, h msg he]

private theorem optSignLen_ite_submit {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    {e : SigState} (hu : ¬(e.unanswered i).isSome = true)
    (r : RoutedNetR SigOutput SigBackR) :
    (if e.pendingSign.isNone then
      optSignLen ((jucReported r).elim e
        fun inp => (sigRoutedCall C i (tagInput j inp) e).2).pendingSign
    else optSignLen e.pendingSign) =
      optSignLen ((jucReported r).elim e
        fun inp => (sigRoutedCall C i (tagInput j inp) e).2).pendingSign :=
  optSignLen_ite_eq fun _ he => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [SigSlots.unanswered, he] at hu
    · cases jucReported r with
      | none => exact he
      | some inp => exact sigRoutedCall_pendingSign_of_some C 1 (tagInput j inp) he

private theorem plainDummySim_handle_lift_fwd (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (q : JucPlainRoutedQ m) (keys : List Bool × List Bool) (e : SigState)
    (hnotTick : ∀ tk, q ≠ .inr (.inr (.inr tk))) :
    ((jucSigPlainDummySim m S κ C).handle q).run (liftPlainState keys e) =
      Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
      (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle q).run (keys, e)) := by
  have hstay : (if e.pendingSign.isNone then optSignLen e.pendingSign
      else optSignLen e.pendingSign) = optSignLen e.pendingSign :=
    optSignLen_ite_eq fun _ h => h
  rcases q with pr | (j | ⟨i, j⟩) | (⟨i, x⟩ | tk)
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inl pr)).trans ?_
    refine Eq.trans ?_ (congrArg _ (compSim_jucSig_run_pass m κ C (.inl pr) keys e).symm)
    uc_norm [map_eq_bind_pure_comp, jucSigSim, StateT.run, plainFwdR, outerReply, liftPlainState,
      hstay]
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inl (.key j)))).trans ?_
    refine Eq.trans ?_
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl (.key j))) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run, bind_assoc]
    refine bind_congr fun r => ?_
    by_cases hr : r = Sum.inr (SigBackR.keyGenPending true)
    · have hps := optSignLen_ite_eq (e := e) (e' := (sigRoutedCall C 0 .keyGen e).2)
        fun _ => sigRoutedCall_pendingSign_of_some C 0 .keyGen
      simp only [hr, ↓reduceIte]
      cases sigKeyOf (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1 <;>
        uc_norm [hps, plainFwdR, outerReply, liftPlainState]
    · uc_norm [hr, ↓reduceIte, plainFwdR, outerReply, liftPlainState, hstay]
  · refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inl (.submit i j)))).trans ?_
    refine Eq.trans ?_
      (congrArg _ (compSim_jucSig_run_pass m κ C (.inr (.inl (.submit i j))) keys e).symm)
    simp only [map_eq_bind_pure_comp, Function.comp_def, jucSigSim, StateT.run]
    by_cases hu : (e.unanswered i).isSome
    · simp only [hu, ↓reduceIte, pure_bind, plainFwdR, outerReply, Prod.map_apply, id_eq,
        liftPlainState, hstay]
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine bind_congr fun r => ?_
      have hps := optSignLen_ite_submit C i j hu r
      dsimp only [plainFwdR, outerReply, Prod.map, id_eq, liftPlainState]
      cases hr' : jucReported r with
      | none => simp only [Option.map_none, Option.elim_none, hstay]
      | some inp =>
        simp only [hr', Option.elim_some] at hps
        simp only [Option.map_some, Option.elim_some, hps]
  · have hps := optSignLen_ite_eq (e' := (sigRoutedNet C (.inl (i, x)) e).2) fun _ he => by
      by_cases hc : i ∈ C
      · have h0 := sigRoutedCall_pendingSign_of_some (∅ : Finset (Fin 2)) i x he
        simp only [sigRoutedCall, Finset.notMem_empty, ↓reduceIte] at h0
        rw [sigRoutedNet_inl]; simp only [hc, ↓reduceIte]; exact h0
      · rw [sigRoutedNet_inl]; simp only [hc, ↓reduceIte]; exact he
    refine (plainDummySim_runFwd_eq m κ C keys e (.inr (.inr (.inl (i, x))))).trans ?_
    have hR := compSim_jucSig_run_sub_query m κ C (.inl (i, x))
      (fun r => match r with | .inl o => .inl o | .inr _ => .inl none) keys e
    refine Eq.trans ?_ (congrArg _ hR.symm)
    refine Eq.trans ?_ (map_bind _ _ _).symm
    refine jucSigSim_inr_inr_bind m κ C (.inl (i, x)) e _ _ ?_
    refine Eq.trans ?_ (map_pure _ _).symm
    dsimp only [Prod.map, id_eq, liftPlainState]; rw [hps]
    by_cases hc : i ∈ C <;> simp only [sigRoutedNet_inl, hc, ↓reduceIte, plainFwdR, subReply]
  · exact (hnotTick tk rfl).elim

private theorem liftRight_compSim_keys_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : JucPlainRoutedQ m) (keys : List Bool × List Bool) (s : SigState) :
    let L := partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
    let p₀ := ((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run (keys, s)
    Machine.liftRightProgram (L := L) p₀ =
      (fun y : JucPlainRoutedR × ((List Bool × List Bool) × SigState) =>
        (y.1, (keys, y.2.2))) <$> Machine.liftRightProgram (L := L) p₀ :=
  (congrArg (Machine.liftRightProgram (L := partySpec 2 (SubSessionInput (Fin m) SigInput)
    SigOutput)) (compSim_hybridSim_sigSim_keys_eq m S κ C nq keys s)).trans
    (OracleComp.interpret_map _ _ _)

private theorem runFrom_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (keys : List Bool × List Bool)
    (hpk : keys.1.length ≤ keyBound S κ) (hsk : keys.2.length ≤ keyBound S κ)
    {α : Type} (prog : ProbOracleComp
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m) JucPlainRoutedR)
      α) (e : SigState) :
    Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (jucSigPlainDummySim m S κ C)).runFrom prog (liftPlainState keys e) =
      Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
        (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).runFrom prog (keys, e) := by
  let M₁ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
    (jucSigPlainDummySim m S κ C)
  let M₂ := liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
    (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)
  let L := partySpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
  let M₂' : Machine
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucIdealQ m)
        (RoutedNetR SigOutput SigBackR))
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucPlainRoutedQ m)
        JucPlainRoutedR) :=
    { State := SigState
      init := pure { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
      handle q s := Prod.map id Prod.snd <$> (M₂.handle q).run (keys, s) }
  have hM₁ : ∀ q (s : M₂'.State), (M₁.handle q).run (liftPlainState keys s) =
      Prod.map id (liftPlainState keys) <$> (M₂'.handle q).run s := by
    intro q s; rcases q with pq | nq
    · uc_norm [M₁, M₂, M₂', liftAdversary, Machine.liftRight, StateT.run]
    · have hstep : ((jucSigPlainDummySim m S κ C).handle nq).run (liftPlainState keys s) =
          Prod.map id (fun st : (List Bool × List Bool) × SigState => liftPlainState st.1 st.2) <$>
            (((compSim (jucSigSim m) (hybridSim (sigSim S)) κ C).handle nq).run (keys, s)) := by
        rcases nq with _ | _ | (_ | tk)
        case inr.inr.inr => exact plainDummySim_handle_lift_ticks m S κ C tk keys hpk hsk s
        all_goals exact plainDummySim_handle_lift_fwd m S κ C _ keys s (fun _ h => nomatch h)
      have h1 := (congrArg (Machine.liftRightProgram (L := L)) hstep).trans
        (OracleComp.interpret_map _ _ _)
      exact h1.trans ((congrArg _ (liftRight_compSim_keys_eq m S κ C nq keys s)).trans
        ((Functor.map_map _ _ _).trans
          (Functor.map_map (Prod.map id Prod.snd) (Prod.map id (liftPlainState keys)) _).symm))
  have hM₂ : ∀ q (s : M₂'.State), (M₂.handle q).run (keys, s) =
      Prod.map id (Prod.mk keys) <$> (M₂'.handle q).run s := by
    intro q s; rcases q with pq | nq
    · uc_norm [M₂, M₂', liftAdversary, Machine.liftRight, StateT.run]
    · exact (liftRight_compSim_keys_eq m S κ C nq keys s).trans
        (Functor.map_map (Prod.map id Prod.snd) (Prod.map id (Prod.mk keys)) _).symm
  have h1 := Machine.runFrom_map_state M₁ M₂' (liftPlainState keys) hM₁ prog e
  have h2 := Machine.runFrom_map_state M₂ M₂' (Prod.mk keys) hM₂ prog e
  exact (congrArg (Functor.map Prod.fst) h1).trans
    ((Functor.map_map (Prod.map id (liftPlainState keys)) Prod.fst _).trans
      ((Functor.map_map (Prod.map id (Prod.mk keys)) Prod.fst _).symm.trans
        (congrArg (Functor.map Prod.fst) h2).symm))

private theorem eval_exec_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) (κ : ℕ) (z : List Bool) :
    (exec (fsig.multiSession (Fin m)).toProtocol (jucSigPlainDummySim m S) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigSim m) (hybridSim (sigSim S))) C Z κ z).eval := by
  rw [exec, exec, execMachine, execMachine, Machine.run, Machine.run,
    Machine.link_comp, Machine.link_comp]
  have hinit1 : (liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (jucSigPlainDummySim m S κ C)).link (Z κ z) =
      ProbOracleComp.sample (S.keyGen κ) >>= fun keys =>
        Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (jucSigPlainDummySim m S κ C)).runFrom (Z κ z)
          (liftPlainState keys { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) := by
    simp [Machine.link, liftAdversary, Machine.liftRight, jucSigPlainDummySim, jucSigSim,
      liftPlainState, optSignLen]
  have hinit2 : (liftAdversary (n := 2) (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
      (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).link (Z κ z) =
      ProbOracleComp.sample (S.keyGen κ) >>= fun keys =>
        Prod.fst <$> (liftAdversary (In := SubSessionInput (Fin m) SigInput) (Out := SigOutput)
          (compSim (jucSigSim m) (hybridSim (sigSim S)) κ C)).runFrom (Z κ z)
          (keys, { signerCorrupt := decide ((0 : Fin 2) ∈ C) }) := by
    simp [Machine.link, liftAdversary, Machine.liftRight, compSim, Machine.comp, hybridSim,
      hybridSimMachine, sigSim, jucSigSim, pure_bind]
  rw [hinit1, hinit2]
  simp only [Machine.link, Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
    map_bind, Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun s0 =>
    PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_)
  have ⟨hpk, hsk⟩ := JucPlainInternal.keyGen_le_keyBound S hkeys
  exact congrArg (fun prog => (Machine.closeProgram (Prod.fst <$>
    (corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)).runFrom prog s0)).eval)
    (runFrom_plainDummySim_eq m S κ C keys hpk hsk (Z κ z)
      { signerCorrupt := decide ((0 : Fin 2) ∈ C) })

/-- Internal execution-law equivalence (consumed by `Realize`):
`compSim (jucSigPlainDummySim m S) A` induces the exact same output PMF as
`compSim (jucSigSim m) (compSim (hybridSim (sigSim S)) A)` for every outer adversary `A`, corruption
set `C`, environment `Z`, `κ`, and `z`. -/
theorem JucPlainInternal.eval_exec_compSim_plainDummySim_eq (m : ℕ) (S : WordSignatureScheme)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigPlainDummySim m S) A) C Z κ z).eval =
      (exec (fsig.multiSession (Fin m)).toProtocol
        (compSim (jucSigSim m) (compSim (hybridSim (sigSim S)) A)) C Z κ z).eval := by
  rw [exec_compSim, eval_exec_plainDummySim_eq, exec_compSim, exec_compSim]
  congr 2; funext κ' z'
  simp [absorbAdversary, compSim, liftAdversary, Machine.liftRight_comp, Machine.link_comp]

end PlainDummySim

end Cslib.Crypto.Protocols.UC
