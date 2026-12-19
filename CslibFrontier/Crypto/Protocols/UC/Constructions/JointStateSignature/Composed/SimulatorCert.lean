/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Simulator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT certificates for `jucSigPlainDummySim` and admissible compositions

Proves local strict-PPT certificates (`JucPlainInternal.isPPT_jucSigPlainDummySim`,
`JucPlainInternal.isPPT_compSim_plainDummySim`) on lowered links using a private unary amortized
signing potential `sigPot` and private codec `plainSimCodec` over `JucPlainSimState`, invoking
`jucSigSimCertificate m` as an opaque certificate and composing via
`PPTCertificate.isPPT_comp_of_steady_budget` under `SteadyAdversaryAdmissible`. Handles arbitrary
superlinear polynomial degree in `WordSignatureScheme.sign` with no assumptions beyond the fields
of `WordSignatureScheme`. These local certificates bound lowered steps with reply prefix and encoded
starting state; they do not establish an unconditional raw ideal-side `ReplyCap`, a whole-closed-
execution `IsPPT` theorem, or `jucSigPlainProtocol.IsPPT`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open JucPlainInternal (keyBound computable_keyBound plainFwdR optSignLen)

section PlainDummySim

private theorem exists_sign_bound (S : WordSignatureScheme) :
    ∃ cs ds : ℕ, ∀ (sk msg sig : List Bool), sig ∈ (S.sign sk msg).eval.support →
      sig.length ≤ cs * (2 * sk.length + msg.length + 2) ^ ds := by
  obtain ⟨cs, ds, hcs⟩ := S.sign_ppt.length_le
  refine ⟨cs, ds, fun sk msg sig hsig => ?_⟩
  have h := hcs (sk, msg) sig hsig
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _))

private noncomputable def signBound (S : WordSignatureScheme) (κ l : ℕ) : ℕ :=
  let b := exists_sign_bound S
  b.choose * (2 * keyBound S κ + l + 2) ^ b.choose_spec.choose

@[local fun_prop]
private theorem computable_keyBound_comp (S : WordSignatureScheme) {α : Type}
    {encIn : α ↪ List Bool} {f : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => keyBound S (f a)) encIn encUnary :=
  (computable_keyBound S).comp hf

attribute [local fun_prop] computable_signRequest computable_verifyRequest

@[local fun_prop]
private theorem computable_signBound (S : WordSignatureScheme) {α : Type}
    {encIn : α ↪ List Bool} {fκ fl : α → ℕ}
    (hκ : ComputableInPolyTime fκ encIn encUnary)
    (hl : ComputableInPolyTime fl encIn encUnary) :
    ComputableInPolyTime (fun a => signBound S (fκ a) (fl a)) encIn encUnary := by
  realize_ppt [signBound]

private theorem sign_le_signBound (S : WordSignatureScheme) {κ : ℕ} {sk msg sig : List Bool}
    (hsk : sk.length ≤ keyBound S κ) (hsig : sig ∈ (S.sign sk msg).eval.support) :
    sig.length ≤ signBound S κ msg.length :=
  ((exists_sign_bound S).choose_spec.choose_spec sk msg sig hsig).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem signBound_mono (S : WordSignatureScheme) (κ : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    signBound S κ l₁ ≤ signBound S κ l₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private def plainFwdQ {m : ℕ} : JucPlainRoutedQ m → JucRoutedQ m
  | .inl p => .inl p
  | .inr (.inl jn) => .inr (.inl jn)
  | .inr (.inr (.inl p)) => .inr (.inr (.inl p))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr .pollSign))

private theorem jucSimCodec_decode_enc (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2))
    (e : SigState) :
    ((jucSigSimCertificate m).codec κ C).decode (((jucSigSimCertificate m).codec κ C).enc e) = e :=
  ((jucSigSimCertificate m).codec κ C).decode_enc e

private theorem simulate_bind_map_congr {ιI ιO α β γ δ : Type} {I : ιI → Type} {O : ιO → Type}
    (f : ∀ q, ProbOracleComp I (O q)) (p : ProbOracleComp O α) (h : α → β)
    (g₁ : β → ProbOracleComp I δ) (g₂ : α → ProbOracleComp O γ) (k : γ → δ)
    (hstep : ∀ a, g₁ (h a) = k <$> ProbOracleComp.simulate f (g₂ a)) :
    (h <$> ProbOracleComp.simulate f p) >>= g₁ = k <$> ProbOracleComp.simulate f (p >>= g₂) :=
  (bind_map_left h _ g₁).trans
    ((bind_congr hstep).trans
      ((map_bind k _ _).symm.trans
        (congrArg (Functor.map k) (ProbOracleComp.simulate_bind f p g₂).symm)))

private theorem pure_eq_map_simulate_pure {ιI ιO α β : Type} {I : ιI → Type} {O : ιO → Type}
    (f : ∀ q, ProbOracleComp I (O q)) (g : α → β) (x : α) {y : β} (h : y = g x) :
    pure y = g <$> ProbOracleComp.simulate f (pure x) :=
  (congrArg pure h).trans
    ((map_pure g x).symm.trans (congrArg (Functor.map g) (ProbOracleComp.simulate_pure f x).symm))

attribute [local uc_norm] jucSigSim_handle_pollSign jucSigSim_handle_pollVerify

private theorem jucSigSim_support_net_zero (m : ℕ) [NeZero m] (κ b : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) (y : JucRoutedR × SigState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      b (((jucSigSim m κ C).handle (.inr (.inr q))).run e))) :
    y = (.inr (.inr (sigRoutedNet C q e).1), (sigRoutedNet C q e).2) ∧
    y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      0 (((jucSigSim m κ C).handle (.inr (.inr q))).run e)) := by
  dsimp only [jucSigSim, StateT.run] at hy ⊢
  cases hf : jucForward (m := m) C e q with
  | none =>
    simp only [hf, pure_bind, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] at hy ⊢
    supp_cases hy
    exact ⟨rfl, Set.mem_singleton _⟩
  | some d =>
    simp only [hf, bind_assoc, pure_bind, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery] at hy ⊢
    supp_cases hy
    refine ⟨rfl, OracleComp.mem_supportWith_bind_iff.mpr
      ⟨(WordInterface.net (jucIdealNetPort m)).decodeReply (Sum.inr d) [],
        OracleComp.mem_supportWith_map_iff.mpr ⟨[],
          OracleComp.mem_supportWith_map_iff.mpr ⟨[], by simp [ProbOracleComp.query], rfl⟩, rfl⟩,
        Set.mem_singleton _⟩⟩

private noncomputable def jucK (m : ℕ) [NeZero m] : PPTParam 2 → ℕ :=
  (jucSigSim_activation_le m).choose

@[local fun_prop]
private theorem computable_jucK (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    {fp : α → PPTParam 2} (hp : ComputableInPolyTime fp encIn (encPPTParam 2)) :
    ComputableInPolyTime (fun a => jucK m (fp a)) encIn encUnary :=
  (jucSigSim_activation_le m).choose_spec.1.comp hp

private theorem jucK_step (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucRoutedQ m) (e : SigState)
    (y : JucRoutedR × SigState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle q).run e))) :
    ((jucRealNetPort m).reply y.1).length ≤
        (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e).length +
          jucK m p * (((jucRealNetPort m).query q).length + 1) ∧
      (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc y.2).length ≤
        (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc e).length +
          jucK m p * (((jucRealNetPort m).query q).length + 1) :=
  (jucSigSim_activation_le m).choose_spec.2 p q e y hy

private noncomputable def jucK0 (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2)) : ℕ :=
  jucK m ⟨κ, 0, C⟩

private noncomputable def sigPot (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (cs : ℕ) : ℕ :=
  if cs = 0 then 0 else 4 * jucK0 m κ C * (signBound S κ (cs - 1) + 16)

@[local fun_prop]
private theorem computable_sigPot (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {α : Type} {encIn : α ↪ List Bool}
    {fκ : α → ℕ} {fC : α → Finset (Fin 2)} {fcs : α → ℕ}
    (hκ : ComputableInPolyTime fκ encIn encUnary)
    (hC : ComputableInPolyTime fC encIn (encFinite (Finset (Fin 2))))
    (hcs : ComputableInPolyTime fcs encIn encUnary) :
    ComputableInPolyTime (fun a => sigPot m S (fκ a) (fC a) (fcs a)) encIn encUnary := by
  realize_ppt [sigPot, jucK0]

private noncomputable def plainPackWord (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (jcW keysW : List Bool) (cs : ℕ) : List Bool :=
  encProd encBits encBits
    (encProd encBits encBits (jcW, keysW), encProd encUnary encUnary (cs, sigPot m S κ C cs))

@[local fun_prop]
private theorem computable_plainPackWord (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {α : Type} {encIn : α ↪ List Bool}
    {fκ : α → ℕ} {fC : α → Finset (Fin 2)} {fjc fk : α → List Bool} {fcs : α → ℕ}
    (hκ : ComputableInPolyTime fκ encIn encUnary)
    (hC : ComputableInPolyTime fC encIn (encFinite (Finset (Fin 2))))
    (hjc : ComputableInPolyTime fjc encIn encBits)
    (hk : ComputableInPolyTime fk encIn encBits)
    (hcs : ComputableInPolyTime fcs encIn encUnary) :
    ComputableInPolyTime
      (fun a => plainPackWord m S (fκ a) (fC a) (fjc a) (fk a) (fcs a)) encIn encBits := by
  realize_ppt [plainPackWord]

private noncomputable def plainSimEnc (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : JucPlainSimState) : List Bool :=
  plainPackWord m S κ C (((jucSigSimCertificate m).codec κ C).enc st.sigState)
    (encProd encBits encBits (st.pk, st.sk)) st.pendingSignLen

private noncomputable def plainSimDec (m : ℕ) [NeZero m]
    (κ : ℕ) (C : Finset (Fin 2)) (w : List Bool) : JucPlainSimState :=
  let w1 := undelimit w
  let keys := (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited w1)
  ⟨((jucSigSimCertificate m).codec κ C).decode (undelimit w1),
    keys.1, keys.2, (undelimit (dropDelimited w)).length⟩

private theorem plainSimDec_enc (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : JucPlainSimState) :
    plainSimDec m κ C (plainSimEnc m S κ C st) = st := by
  rcases st with ⟨e, pk, sk, cs⟩
  simp only [plainSimDec, plainSimEnc, plainPackWord, encProd_apply, encBits_apply, Decoder.pair,
    Decoder.bits, undelimit_delimit_append, dropDelimited_delimit_append, jucSimCodec_decode_enc,
    encUnary_apply, List.length_replicate, id_eq]

private noncomputable def plainSimCodec (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) : WordCodec JucPlainSimState where
  enc := ⟨plainSimEnc m S κ C, Function.LeftInverse.injective (plainSimDec_enc m S κ C)⟩
  decode := plainSimDec m κ C
  decode_enc := plainSimDec_enc m S κ C

private theorem length_plainSimCodec (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (κ : ℕ) (C : Finset (Fin 2)) (st : JucPlainSimState) :
    ((plainSimCodec m S κ C).enc st).length =
      4 * (((jucSigSimCertificate m).codec κ C).enc st.sigState).length +
        2 * (encProd encBits encBits (st.pk, st.sk)).length +
        2 * st.pendingSignLen + sigPot m S κ C st.pendingSignLen + 4 := by
  enc_len [plainSimCodec, plainSimEnc, plainPackWord, Function.Embedding.coeFn_mk]

/-- Private handler-call record for `jucSigPlainDummySim`, packaging `(param, request, state)`
with the exact bit layout of `encHandlerCall (encPPTParam 2) (encFinite Unit) encBits`. -/
private structure PlainArg where
  /-- Security parameter, reply cap, and corruption set. -/
  param : PPTParam 2
  /-- Incoming channel and query word. -/
  request : Unit × List Bool
  /-- Encoded simulator state word. -/
  state : List Bool

noncomputable section

/-- Private right-nested encoding of `PlainArg`, agreeing bit-for-bit with
`encHandlerCall (encPPTParam 2) (encFinite Unit) encBits`. -/
private enc_structure encPlainArg : PlainArg where
  param : (encPPTParam 2),
  request : (encProd (encFinite Unit) encBits),
  state : encBits

private def plainArgKeys (x : PlainArg) : List Bool × List Bool :=
  (Decoder.pair Decoder.bits Decoder.bits).decode (dropDelimited (undelimit x.state))

private def plainArgLen (x : PlainArg) : ℕ :=
  (undelimit (dropDelimited x.state)).length

private noncomputable def plainStepAdd (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (ql : ℕ) : ℕ :=
  let L := ql + p.replyBound + m
  4 * jucK m p * (ql + 4) +
    4 * jucK0 m p.secParam p.corrupted *
      (keyBound S p.secParam + signBound S p.secParam L + 32) +
    2 * L + 16

@[local fun_prop]
private theorem computable_plainArgKeys {α : Type} {encIn : α ↪ List Bool} {fx : α → PlainArg}
    (hx : ComputableInPolyTime fx encIn encPlainArg) :
    ComputableInPolyTime (fun a => plainArgKeys (fx a)) encIn (encProd encBits encBits) :=
  (show ComputableInPolyTime plainArgKeys encPlainArg (encProd encBits encBits) by
    realize_ppt [plainArgKeys]).comp hx

@[local fun_prop]
private theorem computable_plainArgLen {α : Type} {encIn : α ↪ List Bool} {fx : α → PlainArg}
    (hx : ComputableInPolyTime fx encIn encPlainArg) :
    ComputableInPolyTime (fun a => plainArgLen (fx a)) encIn encUnary :=
  (show ComputableInPolyTime plainArgLen encPlainArg encUnary by
    realize_ppt [plainArgLen]).comp hx

@[local fun_prop]
private theorem computable_plainStepAdd (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {α : Type} {encIn : α ↪ List Bool} {fp : α → PPTParam 2} {fql : α → ℕ}
    (hp : ComputableInPolyTime fp encIn (encPPTParam 2))
    (hql : ComputableInPolyTime fql encIn encUnary) :
    ComputableInPolyTime (fun a => plainStepAdd m S (fp a) (fql a)) encIn encUnary := by
  realize_ppt [plainStepAdd, jucK0]

private noncomputable def jcStep (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucRoutedQ m)
    (s : List Bool) : FunctionOracleComp Unit (JucRoutedR × List Bool) :=
  (fun y => (y.1, ((jucSigSimCertificate m).codec p.secParam p.corrupted).enc y.2)) <$>
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) p.replyBound
      (((jucSigSim m p.secParam p.corrupted).handle q).run
        (((jucSigSimCertificate m).codec p.secParam p.corrupted).decode s))

@[local fun_prop]
private theorem isOraclePPTOn_jcStep (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    {fp : α → PPTParam 2} {fq : α → JucRoutedQ m} {fs : α → List Bool}
    (hp : ComputableInPolyTime fp encIn (encPPTParam 2))
    (hq : ComputableInPolyTime fq encIn (jucRealNetPort m).query)
    (hs : ComputableInPolyTime fs encIn encBits) :
    IsOraclePPTOn encIn (encProd (jucRealNetPort m).reply encBits)
      (fun a => jcStep m (fp a) (fq a) (fs a)) := by
  have hprep : ComputableInPolyTime
      (fun a => (fp a, ((), (jucRealNetPort m).query (fq a)), fs a)) encIn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) := by
    unfold encHandlerCall
    realize_ppt
  have hdec : ComputableInPolyTime
      (fun r : List Bool × List Bool => ((jucRealNetPort m).replyDecoder.decode r.1, r.2))
      (encProd encBits encBits) (encProd (jucRealNetPort m).reply encBits) := by
    realize_ppt
  exact (((jucSigSimCertificate m).handle.preprocess hprep).map hdec).congr fun a _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      have hqdec : (jucRealNetPort m).queryDecoder.decode ((jucRealNetPort m).query (fq a)) =
          fq a := (jucRealNetPort m).queryDecoder.decode_enc (fq a)
      have hrep : (fun y : JucRoutedR × SigState =>
            ((jucRealNetPort m).replyDecoder.decode ((jucRealNetPort m).reply y.1),
              ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) =
          (fun y : JucRoutedR × SigState =>
            (y.1, ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) :=
        funext fun y => Prod.ext ((jucRealNetPort m).replyDecoder.decode_enc y.1) rfl
      exact (Functor.map_map _ _ _).trans
        ((congrArg (fun f => f <$> _) hrep).trans
          (congrArg (fun q : JucRoutedQ m =>
            (fun y : JucRoutedR × SigState =>
              (y.1, ((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).enc y.2)) <$>
              ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) (fp a).replyBound
                (((jucSigSim m (fp a).secParam (fp a).corrupted).handle q).run
                  (((jucSigSimCertificate m).codec (fp a).secParam (fp a).corrupted).decode
                    (fs a)))) hqdec)))

@[local fun_prop]
private theorem computable_subReply (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    {fr : α → JucRoutedR} (hr : ComputableInPolyTime fr encIn (jucRealNetPort m).reply) :
    ComputableInPolyTime (fun a => subReply (fr a)) encIn sigIdealNetPort.reply := by
  have h : ComputableInPolyTime (fun r : JucRoutedR => subReply r)
      (jucRealNetPort m).reply sigIdealNetPort.reply :=
    (show ComputableInPolyTime
        (fun r : JucRoutedR =>
          Sum.elim (fun _ => (.inl none : RoutedNetR SigOutput SigBackR))
            (Sum.elim (fun _ => .inl none) id) r)
        (jucRealNetPort m).reply sigIdealNetPort.reply by
      unfold jucRealNetPort WordPort.sum
      realize_ppt).of_enc_eq fun r => by rcases r with _ | (_ | _) <;> rfl
  exact h.comp hr

@[local fun_prop]
private theorem computable_optSignLen {α : Type} {encIn : α ↪ List Bool}
    {fo : α → Option (List Bool)} (ho : ComputableInPolyTime fo encIn (encOption encBits)) :
    ComputableInPolyTime (fun a => optSignLen (fo a)) encIn encUnary := by
  realize_ppt [optSignLen]

@[local fun_prop]
private theorem computable_liftBack (m : ℕ) [NeZero m] {β : Type} {e : β ↪ List Bool}
    {f : β → SigBackQ} (hf : ComputableInPolyTime f e encSigBackQ) :
    ComputableInPolyTime (fun a => (.inr (.inr (.inr (f a))) : JucRoutedQ m))
      e (jucRealNetPort m).query := by
  unfold jucRealNetPort sigIdealNetPort WordPort.sum
  realize_ppt

@[local fun_prop]
private theorem computable_plainFwdR (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    {fr : α → JucRoutedR} (hr : ComputableInPolyTime fr encIn (jucRealNetPort m).reply) :
    ComputableInPolyTime (fun a => plainFwdR (fr a)) encIn (jucSigPlainNetPort m).reply :=
  (show ComputableInPolyTime plainFwdR (jucRealNetPort m).reply (jucSigPlainNetPort m).reply by
    unfold jucRealNetPort jucSigPlainNetPort Computational.outerNetPort WordPort.sum
    realize_ppt [plainFwdR]).comp hr

@[local fun_prop]
private theorem computable_plainFwdQ (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    {fq : α → JucPlainRoutedQ m}
    (hq : ComputableInPolyTime fq encIn (jucSigPlainNetPort m).query) :
    ComputableInPolyTime (fun a => plainFwdQ (fq a)) encIn (jucRealNetPort m).query :=
  (show ComputableInPolyTime (plainFwdQ (m := m))
      (jucSigPlainNetPort m).query (jucRealNetPort m).query by
    unfold jucRealNetPort jucSigPlainNetPort Computational.outerNetPort WordPort.sum
    realize_ppt [plainFwdQ]).comp hq

private theorem wordHandle_plainDummySim_tick (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (tk : SigNetQ) (x : PlainArg) :
    wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.param ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.state =
      (fun y => ((jucSigPlainNetPort m).reply y.1,
        (plainSimCodec m S x.param.secParam x.param.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.param.replyBound
          (((jucSigPlainDummySim m S x.param.secParam x.param.corrupted).handle
            (.inr (.inr (.inr tk)))).run
              (plainSimDec m x.param.secParam x.param.corrupted x.state)) := by
  dsimp only [wordHandle, WordInterface.net, plainSimCodec]
  rw [(jucSigPlainNetPort m).queryDecoder.decode_enc]
  rfl

private theorem isOraclePPTOn_plain_fwd (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      let jc := (jucSigSimCertificate m).codec x.param.secParam x.param.corrupted
      let fq := plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.request.2)
      (fun y => ((jucSigPlainNetPort m).reply y.1,
        (plainSimCodec m S x.param.secParam x.param.corrupted).enc y.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.param.replyBound (do
          let (r0, e0) ← ((jucSigSim m x.param.secParam x.param.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run (jc.decode (undelimit (undelimit x.state)))
          let (r, e1) ← ((jucSigSim m x.param.secParam x.param.corrupted).handle fq).run e0
          let (r1, e2) ← ((jucSigSim m x.param.secParam x.param.corrupted).handle
            (.inr (.inr (.inr .pollSign)))).run e1
          let cs' := if (signRequest (subReply r0)).isNone then
              optSignLen (signRequest (subReply r1))
            else plainArgLen x
          return (plainFwdR r, ⟨e2, (plainArgKeys x).1, (plainArgKeys x).2, cs'⟩))) := by
  have hprog : IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg => do
      let a ← jcStep m x.param (.inr (.inr (.inr .pollSign))) (undelimit (undelimit x.state))
      let b ← jcStep m x.param
        (plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.request.2)) a.2
      let c ← jcStep m x.param (.inr (.inr (.inr .pollSign))) b.2
      let cs' := if !(signRequest (subReply a.1)).isSome then
          optSignLen (signRequest (subReply c.1))
        else plainArgLen x
      pure ((jucSigPlainNetPort m).reply (plainFwdR b.1),
        plainPackWord m S x.param.secParam x.param.corrupted c.2
          (encProd encBits encBits (plainArgKeys x)) cs')) := by
    realize_ppt
  exact hprog.congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    dsimp only [jcStep, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    rw [jucSimCodec_decode_enc m x.param.secParam x.param.corrupted a.2]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun b => ?_
    rw [jucSimCodec_decode_enc m x.param.secParam x.param.corrupted b.2]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun c => ?_
    exact pure_eq_map_simulate_pure _ _ _ (by
      dsimp only [plainSimCodec, plainSimEnc]
      cases signRequest (subReply a.1) <;> rfl)

private theorem isOraclePPTOn_plain_tickKeyGen (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.param ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickKeyGen)))) x.state) := by
  have hprog : IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg => do
      let a ← jcStep m x.param
        (.inr (.inr (.inr (.deliverKeyGen (clampWord (keyBound S x.param.secParam)
          (plainArgKeys x).1)))))
        (undelimit (undelimit x.state))
      pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
        plainPackWord m S x.param.secParam x.param.corrupted a.2
          (encProd encBits encBits (plainArgKeys x)) (plainArgLen x))) := by
    realize_ppt
  exact hprog.congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    rw [wordHandle_plainDummySim_tick]
    dsimp only [jucSigPlainDummySim, plainSimCodec, plainSimDec, plainArgKeys, plainArgLen,
      jcStep, StateT.run, ProbOracleComp.lowerWith]
    exact simulate_bind_map_congr _ _ _ _ _ _ fun a =>
      pure_eq_map_simulate_pure _ _ _ rfl

private theorem isOraclePPTOn_plain_tickSign (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.param ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickSign)))) x.state) := by
  have hprog : IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg => do
      let a ← jcStep m x.param (.inr (.inr (.inr .pollSign))) (undelimit (undelimit x.state))
      let msgOpt := signRequest (subReply a.1)
      let keysW := encProd encBits encBits (plainArgKeys x)
      if msgOpt.isSome && decide ((msgOpt.getD []).length + 1 ≤ plainArgLen x) then do
        let sig ← ProbOracleComp.sample
          (S.sign (clampWord (keyBound S x.param.secParam) (plainArgKeys x).2) (msgOpt.getD []))
        let b ← jcStep m x.param (.inr (.inr (.inr (.deliverSign sig)))) a.2
        let c ← jcStep m x.param (.inr (.inr (.inr .pollSign))) b.2
        let cs' := if !(signRequest (subReply c.1)).isSome then 0 else plainArgLen x
        pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          plainPackWord m S x.param.secParam x.param.corrupted c.2 keysW cs')
      else
        pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          plainPackWord m S x.param.secParam x.param.corrupted a.2 keysW (plainArgLen x))) := by
    realize_ppt
  exact hprog.congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    rw [wordHandle_plainDummySim_tick]
    dsimp only [jucSigPlainDummySim, plainSimCodec, plainSimDec, plainArgKeys, plainArgLen,
      jcStep, StateT.run, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    cases signRequest (subReply a.1) with
    | none =>
      dsimp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact pure_eq_map_simulate_pure _ _ _ rfl
    | some msg =>
      dsimp only
      by_cases hle : msg.length + 1 ≤ (undelimit (dropDelimited x.state)).length
      · simp only [hle, ↓reduceIte, Bool.and_self, Option.isSome_some, Option.getD_some,
          decide_true]
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, map_bind]
        refine bind_congr fun sig => ?_
        rw [jucSimCodec_decode_enc m x.param.secParam x.param.corrupted a.2]
        refine simulate_bind_map_congr _ _ _ _ _ _ fun b => ?_
        rw [jucSimCodec_decode_enc m x.param.secParam x.param.corrupted b.2]
        refine simulate_bind_map_congr _ _ _ _ _ _ fun c => ?_
        exact pure_eq_map_simulate_pure _ _ _ (by
          dsimp only [plainSimCodec, plainSimEnc]
          cases signRequest (subReply c.1) <;> rfl)
      · simp only [hle, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_some,
          Option.getD_some, decide_false]
        exact pure_eq_map_simulate_pure _ _ _ rfl

private theorem isOraclePPTOn_plain_tickVerify (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.param ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr .tickVerify)))) x.state) := by
  have hprog : IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg => do
      let a ← jcStep m x.param (.inr (.inr (.inr .pollVerify))) (undelimit (undelimit x.state))
      let verOpt := verifyRequest (subReply a.1)
      let keysW := encProd encBits encBits (plainArgKeys x)
      if verOpt.isSome then do
        let trip := verOpt.getD ([], [], [])
        let c ← jcStep m x.param
          (.inr (.inr (.inr (.deliverVerify (S.verify trip.1 trip.2.1 trip.2.2))))) a.2
        pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          plainPackWord m S x.param.secParam x.param.corrupted c.2 keysW (plainArgLen x))
      else
        pure ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ()))),
          plainPackWord m S x.param.secParam x.param.corrupted a.2 keysW (plainArgLen x))) := by
    realize_ppt
  exact hprog.congr fun x _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    rw [wordHandle_plainDummySim_tick]
    dsimp only [jucSigPlainDummySim, plainSimCodec, plainSimDec, plainArgKeys, plainArgLen,
      jcStep, StateT.run, ProbOracleComp.lowerWith]
    refine simulate_bind_map_congr _ _ _ _ _ _ fun a => ?_
    cases verifyRequest (subReply a.1) with
    | none =>
      dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact pure_eq_map_simulate_pure _ _ _ rfl
    | some trip =>
      dsimp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
      rw [jucSimCodec_decode_enc m x.param.secParam x.param.corrupted a.2]
      exact simulate_bind_map_congr _ _ _ _ _ _ fun c =>
        pure_eq_map_simulate_pure _ _ _ rfl

private theorem length_sigBack_signPending_le (w msg : List Bool)
    (h : sigBackPort.replyDecoder.decode w = .signPending (some msg)) :
    msg.length ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · cases h
  · cases a <;> cases h
  · cases a <;> cases b <;> cases h
  · cases a <;> cases b <;> cases c
    case true.false.true | true.false.false =>
      dsimp [sigBackPort, decSigBackR, Decoder.sum, Decoder.option, Decoder.bits,
        Decoder.mapEquiv, sigBackREquiv] at h
      cases h; simp only [List.tail_cons, List.length_cons]; omega
    all_goals cases h

private theorem sigRoutedCall_verifier_pendingSign_none (C : Finset (Fin 2)) (x : SigInput)
    {e : SigState} (he : e.pendingSign = none) :
    (sigRoutedCall C 1 x e).2.pendingSign = none := by
  by_cases hc : (1 : Fin 2) ∈ C
  · simp only [sigRoutedCall, hc, ↓reduceIte, he]
  · rcases x with _ | _ | _ | _ | ⟨_, _, _⟩ | _ <;>
      simp only [sigRoutedCall, hc, ↓reduceIte, fsigOnInput, SigSlots.onInput,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, SigSlots.onVerifier, he]
    split_ifs <;> first | rfl | exact he

private theorem jucSigSim_fwd_submit_pendingSign_le (m : ℕ) [NeZero m] (p : PPTParam 2)
    (i : Fin 2) (j : Fin m) (e : SigState) (he : e.pendingSign = none)
    (y : JucRoutedR × SigState) (msg : List Bool)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle
        (plainFwdQ (.inr (.inl (.submit i j))))).run e)))
    (hm : y.2.pendingSign = some msg) :
    msg.length ≤ p.replyBound + m := by
  dsimp only [plainFwdQ, jucSigSim, StateT.run] at hy
  split_ifs at hy
  · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    simp [he] at hm
  · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery]
      with ⟨r, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
    dsimp only [WordInterface.net] at hm
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rcases hr' : (jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w) with
        _ | (_ | (_ | msg0) | (_ | ⟨_, _, _⟩) | _) <;>
        simp only [hr', jucReported, tagInput, Option.map_none, Option.map_some, Option.elim_none,
          Option.elim_some, sigRoutedCall, fsigOnInput, SigSlots.onInput, ↓reduceIte,
          SigSlots.onSigner, he] at hm
      all_goals try cases hm
      · by_cases hc : (0 : Fin 2) ∈ p.corrupted
        · simp [hc, he] at hm
        · simp only [hc, ↓reduceIte] at hm
          by_cases hvk : e.vk.isSome
          · simp only [hvk, Bool.true_and, Option.isNone_none, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hl : msg0.length ≤ (List.take p.replyBound w).length := by
              rcases htw : List.take p.replyBound w with _ | ⟨_ | _, u⟩
              · rw [htw] at hr'; cases hr'
              · rw [htw] at hr'; cases hr'
              · rw [htw] at hr'
                have hu : sigBackPort.replyDecoder.decode u = .signPending (some msg0) := by
                  simpa [jucIdealNetPort, WordPort.sum, Decoder.sum, jucBackPort] using hr'
                have := length_sigBack_signPending_le u msg0 hu
                simp only [List.length_cons]; omega
            have ht := List.length_take_le p.replyBound w
            grind
          · simp only [hvk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, he, reduceCtorEq] at hm
      · by_cases hc : (0 : Fin 2) ∈ p.corrupted <;> simp [hc, he] at hm
    · cases hr' : jucReported ((jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w))
      · simp [hr', he] at hm
      · simp [hr', sigRoutedCall_verifier_pendingSign_none p.corrupted _ he] at hm

private theorem jucSigSim_fwd_pendingSign_le (m : ℕ) [NeZero m] (p : PPTParam 2)
    (q : JucPlainRoutedQ m) (e : SigState) (he : e.pendingSign = none)
    (y : JucRoutedR × SigState) (msg : List Bool)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle (plainFwdQ q)).run e)))
    (hm : y.2.pendingSign = some msg) :
    msg.length ≤ ((jucSigPlainNetPort m).query q).length + p.replyBound + m := by
  rcases q with pr | (j | ⟨i, j⟩) | (⟨i, x⟩ | tk)
  · supp_cases hy [plainFwdQ, jucSigSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
    simp [he] at hm
  · supp_cases hy [plainFwdQ, jucSigSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind] with ⟨r, -, hy'⟩
    split_ifs at hy'
    · supp_cases hy' [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
      by_cases hc : (0 : Fin 2) ∈ p.corrupted
      · simp [sigRoutedCall, hc, he] at hm
      · simp only [sigRoutedCall, hc, ↓reduceIte, fsigOnInput, SigSlots.onInput,
          SigSlots.onSigner, he] at hm
        split_ifs at hm; simp [he] at hm
    · supp_cases hy' [ProbOracleComp.simulate_pure]
      simp [he] at hm
  · have := jucSigSim_fwd_submit_pendingSign_le m p i j e he y msg hy hm; omega
  · obtain ⟨rfl, _⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted
      (.inl (i, x)) e y hy
    by_cases hc : i ∈ p.corrupted
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rcases x with _ | _ | msg0 | _ | ⟨_, _, _⟩ | _ <;>
          simp only [sigRoutedNet_inl, hc, ↓reduceIte, fsigOnInput, SigSlots.onInput,
            SigSlots.onSigner, he, reduceCtorEq] at hm
        · split_ifs at hm; simp [he] at hm
        · split_ifs at hm
          · simp only [Option.some.injEq] at hm; subst hm
            have h1 : msg0.length ≤ (sigIOPort.query (.sign msg0)).length := Nat.le_add_right _ 3
            have h2 : (sigIOPort.query (.sign msg0)).length ≤
                ((jucSigPlainNetPort m).query (.inr (.inr (.inl (0, .sign msg0))))).length := by
              change _ ≤ (true :: true :: false :: encProd (encFinEnum (Fin 2)) sigIOPort.query
                (0, .sign msg0)).length
              enc_len
            omega
          · simp [he] at hm
      · have h0 := sigRoutedCall_verifier_pendingSign_none (∅ : Finset (Fin 2)) x he
        simp only [sigRoutedCall, Finset.notMem_empty, ↓reduceIte] at h0
        simp [sigRoutedNet_inl, hc, h0] at hm
    · simp [sigRoutedNet_inl, hc, he] at hm
  · obtain ⟨rfl, _⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted
      (.inr .pollSign) e y hy
    simp [sigRoutedNet_inr, fsigOnBackdoor, he] at hm

private theorem length_plainFwdR_le (m : ℕ) [NeZero m] (r : JucRoutedR) :
    ((jucSigPlainNetPort m).reply (plainFwdR r)).length ≤
      ((jucRealNetPort m).reply r).length + 3 := by
  rcases r with o | u | (o | b) <;> simp only [plainFwdR, juc_simps] <;> omega

private theorem plainDummySim_zeroNet_step_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (ql : ℕ) (sq : RoutedNetQ 2 SigInput SigBackQ)
    (st : JucPlainSimState) (z : JucRoutedR × SigState)
    (hz : z ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigSim m p.secParam p.corrupted).handle (.inr (.inr sq))).run
        st.sigState)))
    (hql : ((jucRealNetPort m).query (.inr (.inr sq))).length + 1 ≤
      keyBound S p.secParam + signBound S p.secParam (ql + p.replyBound + m) + 32) :
    ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())))).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc { st with sigState := z.2 }).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql := by
  have ⟨_, hz0⟩ := jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted sq _ z hz
  have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ st.sigState z hz0
  dsimp only at hs
  have hkm : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
      (((jucRealNetPort m).query (.inr (.inr sq))).length + 1)) ≤
      4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam + signBound S p.secParam (ql + p.replyBound + m) + 32) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
  simp only [length_jucSigPlainNetPort_reply_inr_inr, length_sigRealNetPort_reply_inr,
    length_plainSimCodec, plainStepAdd]
  omega

private theorem plainDummySim_step_fwd_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (st : JucPlainSimState)
    (hq : ((jucRealNetPort m).query (plainFwdQ q)).length = ((jucSigPlainNetPort m).query q).length)
    (y : JucPlainRoutedR × JucPlainSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (do
        let (r0, e0) ← ((jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run st.sigState
        let (r, e1) ← ((jucSigSim m p.secParam p.corrupted).handle (plainFwdQ q)).run e0
        let (r1, e2) ← ((jucSigSim m p.secParam p.corrupted).handle
          (.inr (.inr (.inr .pollSign)))).run e1
        let cs' := if (signRequest (subReply r0)).isNone then
            optSignLen (signRequest (subReply r1))
          else st.pendingSignLen
        return (plainFwdR r, { st with sigState := e2, pendingSignLen := cs' })))) :
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length := by
  uc_norm at hy
  supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure] with ⟨z, hz, rfl⟩
  have ⟨hr, hs⟩ := jucK_step m p (plainFwdQ q) st.sigState z hz
  rw [hq] at hr hs
  have hkm0 : 4 * (jucK m p * (((jucSigPlainNetPort m).query q).length + 1)) ≤
      4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left (4 * jucK m p) (by omega)
  have hr' := length_plainFwdR_le m z.1
  rw [length_plainSimCodec, length_plainSimCodec]
  simp only [plainStepAdd, subReply, signRequest]
  refine ⟨by omega, ?_⟩
  cases he : st.sigState.pendingSign with
  | some _ => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]; omega
  | none =>
    cases hzp : z.2.pendingSign with
    | none => simp only [Option.isNone_none, ↓reduceIte, optSignLen, sigPot]; omega
    | some msg =>
      have hml := jucSigSim_fwd_pendingSign_le m p q st.sigState he z msg hz hzp
      have hsm := signBound_mono S p.secParam hml
      have hkm : 4 * jucK0 m p.secParam p.corrupted * (signBound S p.secParam msg.length + 16) ≤
          4 * jucK0 m p.secParam p.corrupted *
            (keyBound S p.secParam +
              signBound S p.secParam (((jucSigPlainNetPort m).query q).length + p.replyBound + m) +
                32) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [Option.isNone_none, ↓reduceIte, optSignLen, sigPot,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      omega

private theorem plainDummySim_step_tickSign_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (st : JucPlainSimState) (y : JucPlainRoutedR × JucPlainSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        (.inr (.inr (.inr .tickSign)))).run st))) :
    let ql := ((jucSigPlainNetPort m).query (.inr (.inr (.inr .tickSign)))).length
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql := by
  intro ql
  have hnoop : ((jucSigPlainNetPort m).reply (.inr (.inr (.inr ())) : JucPlainRoutedR)).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc st).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length + plainStepAdd m S p ql := by
    simp only [juc_simps, length_plainSimCodec, plainStepAdd]
    omega
  uc_norm [jucSigPlainDummySim] at hy
  dsimp only [StateT.run, subReply, signRequest] at hy
  cases he : st.sigState.pendingSign with
  | none =>
    supp_cases hy [he, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact hnoop
  | some msg =>
    simp only [he] at hy
    split_ifs at hy with hle
    · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.support_sample,
        ProbOracleComp.simulate_pure] with ⟨sig, hsig, z, hz, rfl⟩
      have ⟨hz_eq, hz0⟩ :=
        jucSigSim_support_net_zero m p.secParam p.replyBound p.corrupted _ st.sigState z hz
      have he' : z.2 = (sigRoutedNet p.corrupted (.inr (.deliverSign sig)) st.sigState).2 :=
        congrArg Prod.snd hz_eq
      dsimp only [subReply, signRequest]
      rw [length_jucSigPlainNetPort_reply_inr_inr, length_sigRealNetPort_reply_inr]
      by_cases hacc : st.sigState.acceptsSig msg sig
      · have hpnone : z.2.pendingSign = none := by
          simp only [he', sigRoutedNet_inr, fsigOnBackdoor, he, hacc, ↓reduceIte]
        simp only [hpnone, Option.isNone_none, ↓reduceIte]
        have hsl := (sign_le_signBound S (length_clampWord_le _ _) hsig).trans
          (signBound_mono S p.secParam (show msg.length ≤ st.pendingSignLen - 1 by omega))
        have ⟨_, hs⟩ := jucK_step m ⟨p.secParam, 0, p.corrupted⟩ _ st.sigState z hz0
        dsimp only at hs
        have hql : ((jucRealNetPort m).query (.inr (.inr (.inr (.deliverSign sig))))).length + 1 ≤
            signBound S p.secParam (st.pendingSignLen - 1) + 16 := by
          change sig.length + 7 + 1 ≤ _
          omega
        have hkm : 4 * (jucK m ⟨p.secParam, 0, p.corrupted⟩ *
            (((jucRealNetPort m).query (.inr (.inr (.inr (.deliverSign sig))))).length + 1)) ≤
            sigPot m S p.secParam p.corrupted st.pendingSignLen := by
          rw [← mul_assoc]
          dsimp only [sigPot]
          simp only [show st.pendingSignLen ≠ 0 by omega, ↓reduceIte]
          exact Nat.mul_le_mul_left (4 * jucK0 m p.secParam p.corrupted) hql
        simp only [length_plainSimCodec, plainStepAdd, sigPot] at hkm ⊢
        split_ifs at hkm ⊢ <;> omega
      · have hstay : z.2 = st.sigState := by
          simp only [he', sigRoutedNet_inr, fsigOnBackdoor, he, hacc, Bool.false_eq_true,
            ↓reduceIte]
          rfl
        simp only [hstay, he, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          length_plainSimCodec, plainStepAdd]
        omega
    · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact hnoop

private theorem plainDummySim_step_le (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (q : JucPlainRoutedQ m) (st : JucPlainSimState)
    (y : JucPlainRoutedR × JucPlainSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle q).run st))) :
    ((jucSigPlainNetPort m).reply y.1).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length ∧
      ((plainSimCodec m S p.secParam p.corrupted).enc y.2).length ≤
        ((plainSimCodec m S p.secParam p.corrupted).enc st).length +
          plainStepAdd m S p ((jucSigPlainNetPort m).query q).length := by
  rcases q with pr | jn | (pr | tk)
  · exact plainDummySim_step_fwd_le m S p (.inl pr) st rfl y hy
  · exact plainDummySim_step_fwd_le m S p (.inr (.inl jn)) st rfl y hy
  · exact plainDummySim_step_fwd_le m S p (.inr (.inr (.inl pr))) st rfl y hy
  · cases tk with
    | tickKeyGen =>
      supp_cases hy [jucSigPlainDummySim, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] with ⟨z, hz, rfl⟩
      refine plainDummySim_zeroNet_step_le m S p _ _ st z hz ?_
      have := length_clampWord_le (keyBound S p.secParam) st.pk
      change (clampWord (keyBound S p.secParam) st.pk).length + 5 + 1 ≤ _; omega
    | tickSign => exact plainDummySim_step_tickSign_le m S p st y hy
    | tickVerify =>
      uc_norm [jucSigPlainDummySim] at hy
      dsimp only [StateT.run, subReply, verifyRequest] at hy
      cases he : st.sigState.pendingVerify with
      | none =>
        supp_cases hy [he, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        simp only [juc_simps, length_plainSimCodec, plainStepAdd]; omega
      | some trip =>
        rcases trip with ⟨pk, msg, sig⟩
        supp_cases hy [he, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_pure] with ⟨z, hz, rfl⟩
        refine plainDummySim_zeroNet_step_le m S p _ _ st z hz ?_
        have hql : ((jucRealNetPort m).query (.inr (.inr (.inr
            (.deliverVerify (S.verify pk msg sig)))))).length + 1 ≤ 16 := by
          cases S.verify pk msg sig <;>
            (simp only [jucRealNetPort, WordPort.sum, sigBackPort, encSum_inr, List.length_cons];
              decide)
        omega

private theorem isPPTOn_plainSim_init (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (plainSimCodec m S p.secParam p.corrupted).enc <$>
        (jucSigPlainDummySim m S p.secParam p.corrupted).init) := by
  have hjc := (jucSigSimCertificate m).init
  have hprog : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 => do
      let jcW ← ((jucSigSimCertificate m).codec p.secParam p.corrupted).enc <$>
        (jucSigSim m p.secParam p.corrupted).init
      let k ← S.keyGen p.secParam
      pure (plainPackWord m S p.secParam p.corrupted jcW (encProd encBits encBits k) 0)) := by
    realize_ppt
  exact hprog.congr fun p => by
    simp only [jucSigPlainDummySim, jucSigSim, plainSimCodec,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_bind, PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm

private theorem isOraclePPTOn_plainSim_handle (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) (fun x =>
        wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
          (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S) x.1 x.2.1 x.2.2) := by
  let tag : JucPlainRoutedQ m → Unit ⊕ SigNetQ :=
    Sum.elim (fun _ => .inl ()) (Sum.elim (fun _ => .inl ())
      (Sum.elim (fun _ => .inl ()) Sum.inr))
  have : Finite SigNetQ := Finite.of_equiv (Unit ⊕ Unit ⊕ Unit) sigNetQEquiv.symm
  have htag_aux : ComputableInPolyTime tag
      (jucSigPlainNetPort m).query (encSum encUnit sigTickPort.query) := by
    unfold jucSigPlainNetPort Computational.outerNetPort WordPort.sum
    realize_ppt [tag]
  have htag : ComputableInPolyTime
      (fun x : PlainArg => tag ((jucSigPlainNetPort m).queryDecoder.decode x.request.2))
      encPlainArg (encSum encUnit sigTickPort.query) := by
    realize_ppt
  have hticks (tk : SigNetQ) :
      IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
        wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
          (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
          x.param ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.state) := by
    cases tk with
    | tickKeyGen => exact isOraclePPTOn_plain_tickKeyGen m S
    | tickSign => exact isOraclePPTOn_plain_tickSign m S
    | tickVerify => exact isOraclePPTOn_plain_tickVerify m S
  have hstruct : IsOraclePPTOn encPlainArg (encProd encBits encBits) (fun x : PlainArg =>
      wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
        x.param x.request x.state) :=
    (IsOraclePPTOn.finite_cases (branch := fun (t : Unit ⊕ SigNetQ) (x : PlainArg) =>
      match t with
      | .inl _ =>
        let jc := (jucSigSimCertificate m).codec x.param.secParam x.param.corrupted
        let fq := plainFwdQ ((jucSigPlainNetPort m).queryDecoder.decode x.request.2)
        (fun y => ((jucSigPlainNetPort m).reply y.1,
          (plainSimCodec m S x.param.secParam x.param.corrupted).enc y.2)) <$>
          ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) x.param.replyBound (do
            let (r0, e0) ← ((jucSigSim m x.param.secParam x.param.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run (jc.decode (undelimit (undelimit x.state)))
            let (r, e1) ← ((jucSigSim m x.param.secParam x.param.corrupted).handle fq).run e0
            let (r1, e2) ← ((jucSigSim m x.param.secParam x.param.corrupted).handle
              (.inr (.inr (.inr .pollSign)))).run e1
            let cs' := if (signRequest (subReply r0)).isNone then
                optSignLen (signRequest (subReply r1))
              else plainArgLen x
            return (plainFwdR r, ⟨e2, (plainArgKeys x).1, (plainArgKeys x).2, cs'⟩))
      | .inr tk =>
        wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
          (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S)
          x.param ((), (jucSigPlainNetPort m).query (.inr (.inr (.inr tk)))) x.state)
      htag fun | .inl _ => isOraclePPTOn_plain_fwd m S | .inr tk => hticks tk
      ).congr fun x _ o t' => by
        apply congrArg (fun prog => ProbOracleComp.runWith o prog t')
        dsimp only [Function.comp_def, wordHandle, WordInterface.net]
        rcases hq : (jucSigPlainNetPort m).queryDecoder.decode x.request.2 with p | jn | (p | tk)
        · rfl
        · rfl
        · rfl
        · dsimp only [tag, Sum.elim_inr]
          rw [(jucSigPlainNetPort m).queryDecoder.decode_enc]
          rfl
  have hprep : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => (⟨x.1, x.2.1, x.2.2⟩ : PlainArg))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encPlainArg := by
    unfold encHandlerCall
    realize_ppt
  simpa only using hstruct.preprocess hprep

private theorem computable_plainSim_normalize (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (plainSimCodec m S x.1.secParam x.1.corrupted).enc
        ((plainSimCodec m S x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits := by
  have hnorm := (jucSigSimCertificate m).normalize
  dsimp only [plainSimCodec, plainSimEnc, plainSimDec, Function.Embedding.coeFn_mk]
  realize_ppt

private theorem polyBounded_plainSim_growth (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => plainStepAdd m S x.1
        ((jucSigPlainNetPort m).query
          ((jucSigPlainNetPort m).queryDecoder.decode x.2)).length) := by
  have h : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      plainStepAdd m S x.1
        ((jucSigPlainNetPort m).query
          ((jucSigPlainNetPort m).queryDecoder.decode x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt
  simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
    h.polyBounded_length

private theorem plainSim_preserve (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (p : PPTParam 2) (req : Unit × List Bool) (s : JucPlainSimState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucSigPlainNetPort m)) (plainSimCodec m S) p req
        ((plainSimCodec m S p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((plainSimCodec m S p.secParam p.corrupted).enc s).length +
      plainStepAdd m S p
        ((jucSigPlainNetPort m).query
          ((jucSigPlainNetPort m).queryDecoder.decode req.2)).length := by
  supp_cases hres [wordHandle] with ⟨y, hy, rfl⟩
  replace hy := (congrArg (fun st : JucPlainSimState =>
    y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
      p.replyBound (((jucSigPlainDummySim m S p.secParam p.corrupted).handle
        ((WordInterface.net (jucSigPlainNetPort m)).decodeQuery req.1 req.2)).run st)))
    ((plainSimCodec m S p.secParam p.corrupted).decode_enc s)).mp hy
  exact (plainDummySim_step_le m S p _ s y hy).2

private noncomputable def jucSigPlainDummySimCert (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    PPTCertificate (jucSigPlainDummySim m S) (WordInterface.net (jucIdealNetPort m))
      (WordInterface.net (jucSigPlainNetPort m)) where
  codec := plainSimCodec m S
  init := isPPTOn_plainSim_init m S
  handle := isOraclePPTOn_plainSim_handle m S
  normalize := computable_plainSim_normalize m S
  growth p w := plainStepAdd m S p
    ((jucSigPlainNetPort m).query ((jucSigPlainNetPort m).queryDecoder.decode w)).length
  growth_poly := polyBounded_plainSim_growth m S
  preserve := plainSim_preserve m S

/-- Internal strict-PPT certificate (consumed by `Realize`): `jucSigPlainDummySim m S` is
locally strict-PPT on lowered links (bounding encoded state and reply prefix per activation; not
an unconditional raw ideal-side `ReplyCap` or whole-closed-execution `IsPPT` theorem). -/
theorem JucPlainInternal.isPPT_jucSigPlainDummySim (m : ℕ) [NeZero m] (S : WordSignatureScheme) :
    (jucSigPlainDummySim m S).IsPPT (jucIdealNetPort m) (jucSigPlainNetPort m) :=
  ⟨jucSigPlainDummySimCert m S⟩

/-- Internal strict-PPT certificate (consumed by `Realize`): composing `jucSigPlainDummySim m S`
with any `SteadyAdversaryAdmissible` adversary `A` yields a locally strict-PPT simulator on lowered
links via `PPTCertificate.isPPT_comp_of_steady_budget` (not an unconditional raw ideal-side
`ReplyCap` or whole-closed-execution `IsPPT` theorem). -/
theorem JucPlainInternal.isPPT_compSim_plainDummySim (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R}
    (hA : SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A) :
    (compSim (jucSigPlainDummySim m S) A).IsPPT (jucIdealNetPort m) control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  let Keff (p : PPTParam 2) (w : List Bool) : ℕ :=
    plainStepAdd m S p (budget p w) + 12 * jucK m p
  have hKeff : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => Keff x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    realize_ppt [Keff]
  refine a.isPPT_comp_of_steady_budget (jucSigPlainDummySimCert m S) hsteady budget Keff hbudget
    hKeff (fun p req s => hsends p req.2 s) fun p w q s y hql hy => ?_
  have ⟨h1, h2⟩ := plainDummySim_step_le m S p q s y hy
  have hle : ((jucSigPlainNetPort m).query q).length ≤ budget p w := Nat.le_of_succ_le hql
  have hsm := signBound_mono S p.secParam (show
    ((jucSigPlainNetPort m).query q).length + p.replyBound + m ≤ budget p w + p.replyBound + m
    by omega)
  have hadd_le : plainStepAdd m S p ((jucSigPlainNetPort m).query q).length ≤
      Keff p w * (((jucSigPlainNetPort m).query q).length + 1) := by
    have h4 : 4 * jucK m p * (((jucSigPlainNetPort m).query q).length + 4) ≤
        (4 * jucK m p + 12 * jucK m p) * (((jucSigPlainNetPort m).query q).length + 1) := by
      have : 4 * (((jucSigPlainNetPort m).query q).length + 4) ≤
          16 * (((jucSigPlainNetPort m).query q).length + 1) := by omega
      have := Nat.mul_le_mul_left (jucK m p) this; linarith
    have hk0 : 4 * jucK0 m p.secParam p.corrupted *
        (keyBound S p.secParam +
          signBound S p.secParam (((jucSigPlainNetPort m).query q).length + p.replyBound + m) +
            32) ≤
        4 * jucK0 m p.secParam p.corrupted *
          (keyBound S p.secParam + signBound S p.secParam (budget p w + p.replyBound + m) + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4j : 4 * jucK m p ≤ 4 * jucK m p * (budget p w + 4) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hK_ge : 4 * jucK m p + 12 * jucK m p ≤ Keff p w := by
      dsimp only [Keff, plainStepAdd]; omega
    have hmul : (4 * jucK m p + 12 * jucK m p) * ((jucSigPlainNetPort m).query q).length ≤
        Keff p w * ((jucSigPlainNetPort m).query q).length :=
      Nat.mul_le_mul_right _ hK_ge
    have hK_split := Nat.mul_add_one (Keff p w) ((jucSigPlainNetPort m).query q).length
    have h4_split := Nat.mul_add_one (4 * jucK m p + 12 * jucK m p)
      ((jucSigPlainNetPort m).query q).length
    dsimp only [Keff, plainStepAdd] at hK_ge hmul hK_split ⊢
    omega
  exact ⟨h1.trans (Nat.add_le_add_left hadd_le _), h2.trans (Nat.add_le_add_left hadd_le _)⟩

end

end PlainDummySim

end Cslib.Crypto.Protocols.UC
