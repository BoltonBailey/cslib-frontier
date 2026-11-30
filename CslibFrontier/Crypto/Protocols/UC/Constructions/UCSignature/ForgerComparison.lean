/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate
import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# The two forgers of the signature protocol win equally often

The security reduction of the signature protocol (`advantage_sigProtocol_le_eufCma`) bounds the
advantage of an environment by the success probability of the forger `ucForger`, which has no
running-time bound in the word model of this library. The forger `sigCutForger` is the same run
on words, with the replies of the signing oracle read up to a cut and the replies to the
environment read up to a cap, and it is strict polynomial time (`isOraclePPT_sigCutForger`).
This module proves that the two forgers win the unforgeability experiment with the same
probability when the cut and the cap are a cap on the replies of the signature protocol to the
environment, which is the condition inside `SigReplyFit`.

## Main result

* `Cslib.Crypto.Protocols.UC.eval_eufCmaGame_sigCutForger`: the two experiments have the same
  output distribution.

## The proof

Both runs are runs of the environment against a step function on the joint state of the machine
under the forger and of the signing oracle.

* Until a forgery is recorded, an activation under the forger is an activation of the signature
  protocol with the key pair of the experiment, with the same reply. The agreement is stated on
  supports and carries the reply, so the derivation of `RepliesFitOn` for the protocol bounds
  the replies under the forger.
* A reply that fits the cap is read in full, and a prefix of a reply up to the cap does not see
  that a stored signature was cut at the cap.
* Once a forgery is recorded, the resource of the forger is frozen: the recorded forgery and the
  list of signed messages no longer change, whatever is read. Nothing else has to agree.

The statement about runs is an induction over the derivation of `RepliesFitOn`, proved from the
exported definitions of the signature protocol. The module is a construction of this library (no
cited result); the reduction that it supports is the one behind Theorem 2 of Canetti (2004).

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), August 15 revision, Sections 2.2 and 2.3: the
  signature functionality and its CMA equivalence.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Runs that agree until an observation freezes -/

/-- From a state in which an observation is frozen, the observation at the end of a run is the
observation of the starting state. -/
private theorem map_runWith_of_frozen {Q : Type} {spec : Q → Type} {T Ω β : Type}
    (step : (q : Q) → StateT T PMF (spec q)) (dead : T → Prop) (obs : T → Ω)
    (hdead : ∀ q t, dead t → ∀ a t', (a, t') ∈ (step q t).support → dead t' ∧ obs t' = obs t)
    (prog : ProbOracleComp spec β) (t : T) (ht : dead t) :
    (ProbOracleComp.runWith step prog t).map (fun x => obs x.2) = PMF.pure (obs t) :=
  (PMF.map_congr_on_support _ _ (Function.const _ (obs t)) fun x hx =>
    (ProbOracleComp.runWith_invariant step (fun t' => dead t' ∧ obs t' = obs t)
      (fun q s hs a s' h => ⟨(hdead q s hs.1 a s' h).1, (hdead q s hs.1 a s' h).2.trans hs.2⟩)
      prog t ⟨ht, rfl⟩ x.1 x.2 hx).2).trans (PMF.map_const _ _)

/-- Reading only the first `L` bits of every reply does not change an observation at the end of
a run, when a second machine matches the run for as long as the observation is live and the
replies of that machine fit `L` bits on the run (`RepliesFitOn`). Once the observation is not
live it is frozen, whatever the replies are. -/
private theorem map_runWith_window {ιI ιE α : Type} {I : ιI → Type} {E : ιE → Type}
    {mR : Machine I E} {iI : WordInterface I} (iE : WordInterface E) {b L : ℕ}
    {StateO : Type} {oracle : iI.Channel × List Bool → StateT StateO PMF (List Bool)}
    {T Ω : Type} (step : (q : ιE) → StateT T PMF (E q)) (live : T → Prop)
    (toR : T → mR.State) (obs : T → Ω)
    (hlive : ∀ q t, live t → ∀ r t' sO, (r, t') ∈ (step q t).support →
      ((r, toR t'), sO) ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((mR.handle q).run (toR t))) sO).support)
    (hdead : ∀ q t, ¬ live t → ∀ r t', (r, t') ∈ (step q t).support →
      ¬ live t' ∧ obs t' = obs t)
    {prog : ProbOracleComp E α} {sR : mR.State} {sO : StateO}
    (hfit : RepliesFitOn mR iI iE b L oracle prog sR sO) (t : T) (ht : toR t = sR)
    (hl : live t) :
    (ProbOracleComp.runWith
        (fun q t => (step q t).map fun x => (iE.decodeReply q ((iE.reply q x.1).take L), x.2))
        prog t).map (fun x => obs x.2) =
      (ProbOracleComp.runWith step prog t).map (fun x => obs x.2) := by
  have hdeadW : ∀ q t, ¬ live t → ∀ a t',
      (a, t') ∈ ((step q t).map fun x =>
        (iE.decodeReply q ((iE.reply q x.1).take L), x.2)).support →
      ¬ live t' ∧ obs t' = obs t := by
    intro q t h a t' hmem
    obtain ⟨y, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    obtain rfl := (Prod.mk.inj heq).2
    exact hdead q t h y.1 y.2 hy
  induction hfit generalizing t with
  | pure a s0 s =>
    exact congrArg (PMF.map _) ((ProbOracleComp.runWith_pure _ a t).trans
      (ProbOracleComp.runWith_pure _ a t).symm)
  | @coin k cont s0 s _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    rw [hk, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind,
      PMF.map_bind, PMF.map_bind]
    exact congrArg _ (funext fun a => ih a t ht hl)
  | @query q cont s0 s fits _ ih =>
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    subst ht
    simp only [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    have hmem := hlive q t hl x.1 x.2 s hx
    have hwin : iE.decodeReply q ((iE.reply q x.1).take L) = x.1 := by
      rw [List.take_of_length_le (fits _ hmem), iE.decodeReply_reply]
    simp only [Function.comp_apply, hwin]
    by_cases hl' : live x.2
    · exact ih _ hmem x.2 rfl hl'
    · rw [map_runWith_of_frozen _ (fun t => ¬ live t) obs hdeadW _ _ hl',
        map_runWith_of_frozen step (fun t => ¬ live t) obs hdead _ _ hl']

/-! ### The routed scheduling machine: one call per activation, and cut signatures -/

/-- The queries of the routed signature protocol. -/
private abbrev SigExecQ : Type := (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ

/-- The ports of the routed signature protocol. -/
private abbrev sigExecSpec : SigExecQ → Type :=
  protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)

/-- The routed scheduling machine of the signature protocol, to be put over a resource. -/
private abbrev sigRouted (κ : ℕ) (C : Finset (Fin 2)) : Machine sigResSpec sigExecSpec :=
  routeCorrupt C (sigHybrid.toMachine κ C)

/-- An activation of the routed scheduling machine, with its state type spelled out. -/
private def hybAct (κ : ℕ) (C : Finset (Fin 2)) (q : SigExecQ) (p : SigSlots) :
    ProbOracleComp sigResSpec (sigExecSpec q × SigSlots) :=
  ((sigRouted κ C).handle q).run p

/-- Cut the signature in a reply of the resource at `b` bits. -/
private def cutRes (b : ℕ) : (rq : SigResQ) → sigResSpec rq → sigResSpec rq
  | .getKey => id
  | .register => id
  | .sign _ => Option.map (List.take b)
  | .verify .. => id

/-- Cut the signature in a party output at `b` bits. -/
private def cutOut (b : ℕ) : SigOutput → SigOutput
  | .signature sig => .signature (sig.take b)
  | out => out

/-- Cut the signature in a reply to the environment at `b` bits. -/
private def cutReply (b : ℕ) : (q : SigExecQ) → sigExecSpec q → sigExecSpec q
  | .inl _ => Option.map (cutOut b)
  | .inr _ => Sum.map (Option.map (cutOut b)) id

/-- Cut the stored signature at `b` bits. -/
private def cutSlots (b : ℕ) (p : SigSlots) : SigSlots :=
  { p with sigOut := p.sigOut.map (List.take b) }

/-- An activation of the routed scheduling machine returns at once, or makes one call to the
resource and returns. From slots with a cut signature it makes the same call, and its result on
the cut reply is the cut result. -/
private theorem hybAct_step (κ : ℕ) (C : Finset (Fin 2)) (b : ℕ) (q : SigExecQ)
    (p : SigSlots) :
    (∃ x, hybAct κ C q p = pure x ∧
        hybAct κ C q (cutSlots b p) = pure (cutReply b q x.1, cutSlots b x.2)) ∨
      ∃ (rq : SigResQ) (f f' : sigResSpec rq → sigExecSpec q × SigSlots),
        hybAct κ C q p =
          (ProbOracleComp.query (spec := sigResSpec) rq >>= fun r => pure (f r)) ∧
        hybAct κ C q (cutSlots b p) =
          (ProbOracleComp.query (spec := sigResSpec) rq >>= fun r => pure (f' r)) ∧
        ∀ r, f' (cutRes b rq r) = (cutReply b q (f r).1, cutSlots b (f r).2) := by
  have input : ∀ (i : Fin 2) (x : SigInput) (vk : Option (List Bool)),
      (cutSlots b p).onInput vk i x =
        ((p.onInput vk i x).1.map (cutOut b), cutSlots b (p.onInput vk i x).2) := by
    intro i x vk
    obtain ⟨kp, ps, so, pv, vo⟩ := p
    rcases x with _ | _ | msg | _ | ⟨pk', msg, sig⟩ | _ <;> fin_cases i <;>
      rcases vk with _ | k <;> cases kp <;> rcases ps with _ | m <;> rcases so with _ | σ <;>
      rcases pv with _ | r <;> rcases vo with _ | v <;> rfl
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | t
  · by_cases hi : i ∈ C
    · refine Or.inl ⟨(none, p), ?_, ?_⟩ <;>
        simp only [hybAct, sigRouted, routeCorrupt, hi, ↓reduceIte] <;> rfl
    · refine Or.inr ⟨.getKey, fun vk => p.onInput vk i x,
        fun vk => (cutSlots b p).onInput vk i x, ?_, ?_, fun vk => input i x vk⟩ <;>
        simp only [hybAct, sigRouted, routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C
    · refine Or.inr ⟨.getKey, fun vk => (Sum.inl (p.onInput vk i x).1, (p.onInput vk i x).2),
        fun vk => (Sum.inl ((cutSlots b p).onInput vk i x).1,
          ((cutSlots b p).onInput vk i x).2), ?_, ?_, fun vk =>
          congrArg (fun y : Option SigOutput × SigSlots =>
            ((Sum.inl y.1 : RoutedNetR SigOutput Unit), y.2)) (input i x vk)⟩ <;>
        simp only [hybAct, sigRouted, routeCorrupt, routeNet, hi, ↓reduceIte] <;> rfl
    · refine Or.inl ⟨(Sum.inl none, p), ?_, ?_⟩ <;>
        simp only [hybAct, sigRouted, routeCorrupt, routeNet, hi, ↓reduceIte] <;> rfl
  · obtain ⟨kp, ps, so, pv, vo⟩ := p
    rcases t with _ | _ | _
    · cases kp
      · exact Or.inl ⟨(Sum.inr (), ⟨false, ps, so, pv, vo⟩), rfl, rfl⟩
      · exact Or.inr ⟨.register,
          fun ok : Bool => (Sum.inr (), if ok then ⟨false, ps, so, pv, vo⟩
            else ⟨true, ps, so, pv, vo⟩),
          fun ok : Bool => (Sum.inr (), if ok then ⟨false, ps, so.map (List.take b), pv, vo⟩
            else ⟨true, ps, so.map (List.take b), pv, vo⟩),
          rfl, rfl, fun ok => by cases ok <;> rfl⟩
    · rcases ps with _ | msg
      · exact Or.inl ⟨(Sum.inr (), ⟨kp, none, so, pv, vo⟩), rfl, rfl⟩
      · exact Or.inr ⟨.sign msg,
          fun r : Option (List Bool) => (Sum.inr (), match r with
            | some sig => ⟨kp, none, some sig, pv, vo⟩
            | none => ⟨kp, some msg, so, pv, vo⟩),
          fun r : Option (List Bool) => (Sum.inr (), match r with
            | some sig => ⟨kp, none, some sig, pv, vo⟩
            | none => ⟨kp, some msg, so.map (List.take b), pv, vo⟩),
          rfl, rfl, fun r => by cases r <;> rfl⟩
    · rcases pv with _ | ⟨pk', msg, sig⟩
      · exact Or.inl ⟨(Sum.inr (), ⟨kp, ps, so, none, vo⟩), rfl, rfl⟩
      · exact Or.inr ⟨.verify pk' msg sig,
          fun ok : Bool => (Sum.inr (), ⟨kp, ps, so, none, some ok⟩),
          fun ok : Bool => (Sum.inr (), ⟨kp, ps, so.map (List.take b), none, some ok⟩),
          rfl, rfl, fun _ => rfl⟩

/-! ### Activations of a composition -/

/-- An activation of a composition whose outer activation returns at once. -/
private theorem comp_handle_of_pure {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} (A : Machine J E) (P : Machine I J) {q : ιE} {sA : A.State}
    {x : E q × A.State} (h : (A.handle q).run sA = pure x) (sP : P.State) :
    ((A.comp P).handle q).run (sA, sP) = pure (x.1, (x.2, sP)) := by
  change Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP = _
  rw [h, Machine.runFrom_pure, map_pure]
  rfl

/-- An activation of a composition whose outer activation makes one call and returns. -/
private theorem comp_handle_of_query {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} (A : Machine J E) (P : Machine I J) {q : ιE} {sA : A.State} {rq : ιJ}
    {f : J rq → E q × A.State}
    (h : (A.handle q).run sA = ProbOracleComp.query rq >>= fun r => pure (f r))
    (sP : P.State) :
    ((A.comp P).handle q).run (sA, sP) =
      (P.handle rq).run sP >>= fun y => pure ((f y.1).1, ((f y.1).2, y.2)) := by
  change Equiv.prodAssoc _ _ _ <$> P.runFrom ((A.handle q).run sA) sP = _
  rw [h, Machine.runFrom_bind, Machine.runFrom_query]
  simp only [Machine.runFrom_pure, map_bind, map_pure]
  rfl

/-! ### The resources: cut replies, the real resource, frozen states -/

/-- An activation of the forger's resource, with its state type spelled out. -/
private def forgeRes (S : WordSignatureScheme) (rq : SigResQ) (s : List Bool × ForgeState) :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool)
      (sigResSpec rq × (List Bool × ForgeState)) :=
  ((sigForgeResource S).handle rq).run s

/-- An activation of the resource of the signature protocol, with its state type spelled out. -/
private def realRes (S : WordSignatureScheme) (κ : ℕ) (rq : SigResQ)
    (s : (List Bool × List Bool) × Bool) :
    ProbOracleComp OracleSpec.empty (sigResSpec rq × ((List Bool × List Bool) × Bool)) :=
  ((sigResource S κ).handle rq).run s

/-- Lowering the forger's resource at the reply bound `b` cuts the signature that it returns. -/
private theorem lowerWith_forgeRes (S : WordSignatureScheme) (b : ℕ) (rq : SigResQ)
    (s : List Bool × ForgeState) :
    ProbOracleComp.lowerWith sigOracleInterface b (forgeRes S rq s) =
      (fun y => (cutRes b rq y.1, y.2)) <$> forgeRes S rq s := by
  obtain ⟨pk, ⟨reg, signed, latch⟩⟩ := s
  rcases latch with _ | l <;> rcases rq with _ | _ | msg | ⟨pk', msg, sig⟩ <;> cases reg <;>
    simp only [forgeRes, sigForgeResource, sigForgeMachine, ForgeState.getKey, ForgeState.register,
      ForgeState.verify, StateT.run, Option.isSome_none, Option.isSome_some,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] <;> rfl

/-- Once a forgery is recorded, the forger's resource answers with the default reply and does
not change its state. -/
private theorem forgeRes_frozen (S : WordSignatureScheme) (rq : SigResQ) (pk : List Bool)
    (f : ForgeState) (hf : f.latch.isSome) :
    forgeRes S rq (pk, f) = pure (sigResDefault rq, (pk, f)) := by
  rcases rq with _ | _ | msg | ⟨pk', msg, sig⟩ <;>
    simp only [forgeRes, sigForgeResource, sigForgeMachine, ForgeState.getKey, ForgeState.register,
      ForgeState.verify, sigResDefault, StateT.run, hf, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, map_pure]

/-- Answer a call to the signing oracle by signing with `sk`. -/
private abbrev signCall (S : WordSignatureScheme) (sk : List Bool) (q : Unit × List Bool) :
    ProbOracleComp OracleSpec.empty (List Bool) :=
  ProbOracleComp.sample (S.sign sk q.2)

/-- Until a forgery is recorded, the forger's resource with its oracle calls answered by signing
with `sk` is the resource of the signature protocol with the key pair `(pk, sk)`. -/
private theorem simulate_sign_forgeRes (S : WordSignatureScheme) (κ : ℕ) (sk : List Bool)
    (rq : SigResQ) (pk : List Bool) (f : ForgeState) (hf : f.latch = none) :
    (fun y => (y.1, ((y.2.1, sk), y.2.2.reg))) <$>
        ProbOracleComp.simulate (signCall S sk) (forgeRes S rq (pk, f)) =
      realRes S κ rq ((pk, sk), f.reg) := by
  obtain ⟨reg, signed, latch⟩ := f
  obtain rfl : latch = none := hf
  rcases rq with _ | _ | msg | ⟨pk', msg, sig⟩ <;> cases reg <;>
    simp only [forgeRes, realRes, sigForgeResource, sigForgeMachine, ForgeState.getKey,
      ForgeState.register, ForgeState.verify, sigResource, signCall, StateT.run, Option.isSome_none,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.simulate_pure,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def] <;>
    split_ifs <;> rfl

/-! ### Activations of the scheduling machine over a resource -/

/-- An activation of the machine under `sigCutForger`, with its state type spelled out. -/
private def forgeAct (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (q : SigExecQ)
    (s : SigSlots × (List Bool × ForgeState)) :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool)
      (sigExecSpec q × (SigSlots × (List Bool × ForgeState))) :=
  ((routeCorrupt C (sigForgeFamily S κ C)).handle q).run s

/-- An activation of the routed signature protocol, with its state type spelled out. -/
private def realAct (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (q : SigExecQ)
    (s : SigSlots × ((List Bool × List Bool) × Bool)) :
    ProbOracleComp OracleSpec.empty
      (sigExecSpec q × (SigSlots × ((List Bool × List Bool) × Bool))) :=
  ((corruptRouter C (sigProtocol S κ C)).handle q).run s

/-- An activation of the machine under `sigCutForger` is an activation of the routed scheduling
machine over the forger's resource. -/
private theorem forgeAct_eq (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : SigExecQ) (p : SigSlots) (sP : List Bool × ForgeState) :
    forgeAct S κ C q (p, sP) =
      (((sigRouted κ C).comp (sigForgeResource S)).handle q).run (p, sP) :=
  routeCorrupt_comp_handle C (sigHybrid.toMachine κ C) (sigForgeResource S) q (p, sP)

/-- An activation of the routed signature protocol is an activation of the routed scheduling
machine over the resource of the protocol. -/
private theorem realAct_eq (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : SigExecQ) (p : SigSlots) (sR : (List Bool × List Bool) × Bool) :
    realAct S κ C q (p, sR) =
      (((sigRouted κ C).comp (sigResource S κ)).handle q).run (p, sR) :=
  routeCorrupt_comp_handle C (sigHybrid.toMachine κ C) (sigResource S κ) q (p, sR)

private theorem forgeAct_of_pure (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {q : SigExecQ} {p : SigSlots} {x : sigExecSpec q × SigSlots} (h : hybAct κ C q p = pure x)
    (sP : List Bool × ForgeState) :
    forgeAct S κ C q (p, sP) = pure (x.1, (x.2, sP)) :=
  (forgeAct_eq S κ C q p sP).trans (comp_handle_of_pure (sigRouted κ C) (sigForgeResource S) h sP)

private theorem forgeAct_of_query (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {q : SigExecQ} {p : SigSlots} {rq : SigResQ} {f : sigResSpec rq → sigExecSpec q × SigSlots}
    (h : hybAct κ C q p = ProbOracleComp.query (spec := sigResSpec) rq >>= fun r => pure (f r))
    (sP : List Bool × ForgeState) :
    forgeAct S κ C q (p, sP) =
      forgeRes S rq sP >>= fun y => pure ((f y.1).1, ((f y.1).2, y.2)) :=
  (forgeAct_eq S κ C q p sP).trans (comp_handle_of_query (sigRouted κ C) (sigForgeResource S) h sP)

private theorem realAct_of_pure (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {q : SigExecQ} {p : SigSlots} {x : sigExecSpec q × SigSlots} (h : hybAct κ C q p = pure x)
    (sR : (List Bool × List Bool) × Bool) :
    realAct S κ C q (p, sR) = pure (x.1, (x.2, sR)) :=
  (realAct_eq S κ C q p sR).trans (comp_handle_of_pure (sigRouted κ C) (sigResource S κ) h sR)

private theorem realAct_of_query (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    {q : SigExecQ} {p : SigSlots} {rq : SigResQ} {f : sigResSpec rq → sigExecSpec q × SigSlots}
    (h : hybAct κ C q p = ProbOracleComp.query (spec := sigResSpec) rq >>= fun r => pure (f r))
    (sR : (List Bool × List Bool) × Bool) :
    realAct S κ C q (p, sR) =
      realRes S κ rq sR >>= fun y => pure ((f y.1).1, ((f y.1).2, y.2)) :=
  (realAct_eq S κ C q p sR).trans (comp_handle_of_query (sigRouted κ C) (sigResource S κ) h sR)

/-- Once a forgery is recorded, an activation returns at once and leaves the key and the
forger's bookkeeping unchanged. -/
private theorem forgeAct_frozen (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : SigExecQ) (p : SigSlots) (pk : List Bool) (f : ForgeState) (hf : f.latch.isSome) :
    ∃ x : sigExecSpec q × SigSlots,
      forgeAct S κ C q (p, (pk, f)) = pure (x.1, (x.2, (pk, f))) := by
  rcases hybAct_step κ C 0 q p with ⟨x, hx, -⟩ | ⟨rq, g, -, hg, -, -⟩
  · exact ⟨x, forgeAct_of_pure S κ C hx _⟩
  · refine ⟨g (sigResDefault rq), ?_⟩
    rw [forgeAct_of_query S κ C hg, forgeRes_frozen S rq pk f hf, pure_bind]

/-- Until a forgery is recorded, an activation over the forger's resource, with its oracle calls
answered by signing with `sk`, is the activation of the signature protocol with the key pair
`(pk, sk)`. -/
private theorem simulate_sign_forgeAct (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (sk : List Bool) (q : SigExecQ) (p : SigSlots) (pk : List Bool) (f : ForgeState)
    (hf : f.latch = none) :
    (fun y => (y.1, (y.2.1, ((y.2.2.1, sk), y.2.2.2.reg)))) <$>
        ProbOracleComp.simulate (signCall S sk) (forgeAct S κ C q (p, (pk, f))) =
      realAct S κ C q (p, ((pk, sk), f.reg)) := by
  rcases hybAct_step κ C 0 q p with ⟨x, hx, -⟩ | ⟨rq, g, -, hg, -, -⟩
  · rw [forgeAct_of_pure S κ C hx, realAct_of_pure S κ C hx]
    rfl
  · rw [forgeAct_of_query S κ C hg, realAct_of_query S κ C hg,
      ← simulate_sign_forgeRes S κ sk rq pk f hf]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_bind, map_pure,
      bind_map_left]

/-- An activation from slots with a cut signature, with the signing oracle read up to `b` bits,
is the cut of the activation from the uncut slots. -/
private theorem lowerWith_forgeAct (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (b : ℕ) (q : SigExecQ) (p : SigSlots) (sP : List Bool × ForgeState) :
    ProbOracleComp.lowerWith sigOracleInterface b (forgeAct S κ C q (cutSlots b p, sP)) =
      (fun y => (cutReply b q y.1, (cutSlots b y.2.1, y.2.2))) <$>
        forgeAct S κ C q (p, sP) := by
  rcases hybAct_step κ C b q p with ⟨x, hx, hx'⟩ | ⟨rq, g, g', hg, hg', hcut⟩
  · rw [forgeAct_of_pure S κ C hx, forgeAct_of_pure S κ C hx']
    rfl
  · rw [forgeAct_of_query S κ C hg, forgeAct_of_query S κ C hg', ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ← ProbOracleComp.lowerWith, lowerWith_forgeRes]
    simp only [ProbOracleComp.simulate_pure, map_bind, map_pure, bind_map_left, hcut]

/-! ### Step functions on the joint state of the machine and the signing oracle -/

/-- The word interface of the routed signature protocol towards the environment. -/
private abbrev sigExecInterface : WordInterface sigExecSpec :=
  WordInterface.exec sigPartyPort sigRealNetPort

/-- The joint state of the machine under the forger and of the signing oracle: the slots, the
challenge key, the forger's bookkeeping, and the list of signed messages. -/
private abbrev ForgeRun : Type := (SigSlots × (List Bool × ForgeState)) × List (List Bool)

/-- The signing oracle of the unforgeability experiment for the secret key `sk`, as a step
function on its list of signed messages. -/
private noncomputable def signStep (S : WordSignatureScheme) (sk : List Bool)
    (q : Unit × List Bool) (l : List (List Bool)) : PMF (List Bool × List (List Bool)) :=
  (S.signingOracle sk q l).eval

/-- The reply of the signing oracle is a signature under `sk`, whatever the list of signed
messages is. -/
private theorem map_signStep (S : WordSignatureScheme) (sk : List Bool) {σ : Type} (u : σ)
    (m : Unit × List Bool) (l : List (List Bool)) :
    (signStep S sk m l).map (fun x => (x.1, u)) = (S.sign sk m.2).eval.map (·, u) := by
  simp only [signStep, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  rfl

/-- One activation of the machine under the forger against the signing oracle, on the joint
state. -/
private noncomputable def forgeStep (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (sk : List Bool) (q : SigExecQ) (t : ForgeRun) : PMF (sigExecSpec q × ForgeRun) :=
  (ProbOracleComp.runWith (signStep S sk) (forgeAct S κ C q t.1) t.2).map
    fun x => (x.1.1, x.1.2, x.2)

/-- Once a forgery is recorded, an activation changes neither the key, nor the forger's
bookkeeping, nor the list of signed messages. -/
private theorem forgeStep_frozen (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (sk : List Bool) (q : SigExecQ) (t : ForgeRun) (ht : t.1.2.2.latch.isSome)
    (a : sigExecSpec q) (t' : ForgeRun) (h : (a, t') ∈ (forgeStep S κ C sk q t).support) :
    t'.1.2 = t.1.2 ∧ t'.2 = t.2 := by
  obtain ⟨⟨p, pk, f⟩, l⟩ := t
  obtain ⟨x, hx⟩ := forgeAct_frozen S κ C q p pk f ht
  change (a, t') ∈ ((ProbOracleComp.runWith (signStep S sk)
    (forgeAct S κ C q (p, (pk, f))) l).map fun x => (x.1.1, x.1.2, x.2)).support at h
  rw [hx, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  exact ⟨rfl, rfl⟩

/-- The state of the signature protocol with the secret key `sk` that matches a joint state of
the machine under the forger. -/
private def toReal (sk : List Bool) (t : ForgeRun) :
    SigSlots × ((List Bool × List Bool) × Bool) :=
  (t.1.1, ((t.1.2.1, sk), t.1.2.2.reg))

/-- Until a forgery is recorded, every outcome of an activation against the signing oracle is an
outcome of the activation of the signature protocol from the matching state, with the same reply.
This is the agreement of the two runs in the form that carries the replies, hence their
lengths. -/
private theorem mem_support_realAct_of_forgeStep (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (sk : List Bool) {σ : Type} (b : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (q : SigExecQ) (t : ForgeRun) (ht : t.1.2.2.latch = none) (r : sigExecSpec q)
    (t' : ForgeRun) (sO : σ) (h : (r, t') ∈ (forgeStep S κ C sk q t).support) :
    ((r, toReal sk t'), sO) ∈ (ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith WordInterface.empty b (realAct S κ C q (toReal sk t)))
      sO).support := by
  obtain ⟨⟨p, pk, f⟩, l⟩ := t
  have hrun : ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b
        (realAct S κ C q (p, ((pk, sk), f.reg)))) sO =
      (ProbOracleComp.runWith
        (fun (m : Unit × List Bool) (u : σ) => (S.sign sk m.2).eval.map (·, u))
        (forgeAct S κ C q (p, (pk, f))) sO).map
        (Prod.map (fun y => (y.1, (y.2.1, ((y.2.2.1, sk), y.2.2.2.reg)))) id) := by
    rw [← simulate_sign_forgeAct S κ C sk q p pk f ht, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
      ProbOracleComp.runWith_simulate]
    refine congrArg (fun o => (ProbOracleComp.runWith o _ sO).map _)
      (funext fun m => funext fun u => ?_)
    exact ProbOracleComp.runWith_sample _ _ _
  have hlog : (ProbOracleComp.runWith (signStep S sk) (forgeAct S κ C q (p, (pk, f))) l).map
        (fun x => (x.1, sO)) =
      ProbOracleComp.runWith
        (fun (m : Unit × List Bool) (u : σ) => (S.sign sk m.2).eval.map (·, u))
        (forgeAct S κ C q (p, (pk, f))) sO :=
    ProbOracleComp.runWith_map_state (signStep S sk) _ (fun _ => sO)
      (fun m l' => map_signStep S sk sO m l') _ l
  change (r, t') ∈ ((ProbOracleComp.runWith (signStep S sk)
    (forgeAct S κ C q (p, (pk, f))) l).map fun x => (x.1.1, x.1.2, x.2)).support at h
  obtain ⟨x, hx, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  change ((x.1.1, toReal sk (x.1.2, x.2)), sO) ∈ (ProbOracleComp.runWith oracle
    (ProbOracleComp.lowerWith WordInterface.empty b
      (realAct S κ C q (p, ((pk, sk), f.reg)))) sO).support
  rw [hrun, ← hlog, PMF.map_comp]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩

/-! ### The window does not see the cut -/

/-- Reading at most `b + 3` bits of a party reply does not see a cut of its signature at `b`
bits: a signature reply carries three tag bits. -/
private theorem take_partyReply_cut (b : ℕ) {n : ℕ} (hn : n ≤ b + 3) (o : Option SigOutput) :
    (sigPartyPort.reply (o.map (cutOut b))).take n = (sigPartyPort.reply o).take n := by
  rcases o with _ | (pk | sig | ok)
  · rfl
  · rfl
  · have h : (sigPartyPort.reply (some (.signature (sig.take b)))).take (b + 3) =
        (sigPartyPort.reply (some (.signature sig))).take (b + 3) := by
      change (true :: true :: false :: sig.take b).take (b + 3) =
        (true :: true :: false :: sig).take (b + 3)
      simp only [List.take_succ_cons, List.take_take, min_self]
    change (sigPartyPort.reply (some (.signature (sig.take b)))).take n = _
    rw [← Nat.min_eq_left hn, ← List.take_take, h, List.take_take]
  · rfl

/-- Reading at most `b + 3` bits of a reply to the environment does not see a cut of its
signature at `b` bits. -/
private theorem take_reply_cutReply {b L : ℕ} (hL : L ≤ b + 3) (q : SigExecQ)
    (r : sigExecSpec q) :
    (sigExecInterface.reply q (cutReply b q r)).take L =
      (sigExecInterface.reply q r).take L := by
  rcases q with q | q
  · exact take_partyReply_cut b hL r
  · rcases r with o | u
    · change (false :: sigPartyPort.reply (o.map (cutOut b))).take L =
        (false :: sigPartyPort.reply o).take L
      rcases L with _ | L
      · rfl
      · rw [List.take_succ_cons, List.take_succ_cons, take_partyReply_cut b (by omega) o]
    · rfl

/-- One activation over the forger's resource with the signing oracle read up to `b` bits and
the reply read up to `L` bits: the step function of the word run of `sigCutForger`. -/
private noncomputable def cutStep (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (sk : List Bool) (b L : ℕ) (q : SigExecQ) (t : ForgeRun) : PMF (sigExecSpec q × ForgeRun) :=
  (ProbOracleComp.runWith (signStep S sk)
    (ProbOracleComp.lowerWith sigOracleInterface b (forgeAct S κ C q t.1)) t.2).map
    fun x => (sigExecInterface.decodeReply q ((sigExecInterface.reply q x.1.1).take L),
      x.1.2, x.2)

/-- The step function of the word run from slots with a cut signature is the cut of the
windowed step function of the uncut machine, for a window of at most `b + 3` bits. -/
private theorem cutStep_cutSlots (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (sk : List Bool) {b L : ℕ} (hL : L ≤ b + 3) (q : SigExecQ) (t : ForgeRun) :
    ((forgeStep S κ C sk q t).map fun x =>
        (sigExecInterface.decodeReply q ((sigExecInterface.reply q x.1).take L), x.2)).map
        (fun x => (x.1, ((cutSlots b x.2.1.1, x.2.1.2), x.2.2))) =
      cutStep S κ C sk b L q ((cutSlots b t.1.1, t.1.2), t.2) := by
  obtain ⟨⟨p, sP⟩, l⟩ := t
  change _ = (ProbOracleComp.runWith (signStep S sk)
    (ProbOracleComp.lowerWith sigOracleInterface b (forgeAct S κ C q (cutSlots b p, sP)))
      l).map _
  rw [lowerWith_forgeAct, ProbOracleComp.runWith_map]
  change (((ProbOracleComp.runWith (signStep S sk) (forgeAct S κ C q (p, sP)) l).map _).map
    _).map _ = _
  simp only [PMF.map_comp]
  refine congrArg (fun g => PMF.map g _) (funext fun x => ?_)
  obtain ⟨⟨r, s⟩, l'⟩ := x
  exact Prod.ext
    (congrArg (sigExecInterface.decodeReply q) (take_reply_cutReply hL q r).symm) rfl

/-! ### The two runs as runs of the environment against step functions -/

/-- A word activation at the canonical request of a typed query, from the encoding of a state,
is the lowered typed activation with its reply and its next state encoded. -/
private theorem wordHandle_canonical {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : ℕ → Finset (Fin n) → Machine I E) (iI : WordInterface I) (iE : WordInterface E)
    (codec : StateCodec M) (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State) :
    wordHandle M iI iE codec p (iE.channel q, iE.request q)
        ((codec p.secParam p.corrupted).enc s) =
      (fun res => (iE.reply q res.1, (codec p.secParam p.corrupted).enc res.2)) <$>
        ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle q).run s) := by
  have h : ∀ q', q' = q →
      (fun res : E q' × (M p.secParam p.corrupted).State =>
          (iE.reply q' res.1, (codec p.secParam p.corrupted).enc res.2)) <$>
        ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle q').run
            ((codec p.secParam p.corrupted).decode ((codec p.secParam p.corrupted).enc s))) =
      (fun res => (iE.reply q res.1, (codec p.secParam p.corrupted).enc res.2)) <$>
        ProbOracleComp.lowerWith iI p.replyBound
          (((M p.secParam p.corrupted).handle q).run s) := by
    rintro _ rfl
    rw [(codec p.secParam p.corrupted).decode_enc]
  exact h _ (iE.decodeQuery_request q)

/-- The word run under `sigCutForger`, against the signing oracle, is a run of the typed
environment against the cut and windowed step function, with the final state encoded. -/
private theorem runWith_wordRunFrom_sigForge (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (cut cap : EnvParam → ℕ) (e : EnvParam) (sk : List Bool)
    (s : SigSlots × (List Bool × ForgeState)) (l : List (List Bool)) :
    ProbOracleComp.runWith (signStep S sk)
        (wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) e
          (sigForgeCodec.enc s)) l =
      (ProbOracleComp.runWith (cutStep S e.secParam C sk (cut e) (cap e)) (Z e.secParam e.aux)
        (s, l)).map fun x => ((x.1, sigForgeCodec.enc x.2.1), x.2.2) := by
  have step : ∀ (q : SigExecQ) (t : ForgeRun),
      (cutStep S e.secParam C sk (cut e) (cap e) q t).map
          (fun x => (x.1, (sigForgeCodec.enc x.2.1, x.2.2))) =
        ProbOracleComp.runWith
          (fun (cw : sigExecInterface.Channel × List Bool)
              (st : List Bool × List (List Bool)) =>
            (ProbOracleComp.runWith (signStep S sk)
              (wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
                sigExecInterface (fun _ _ => sigForgeCodec) ⟨e.secParam, cut e, C⟩ cw st.1)
              st.2).map fun x => (x.1.1, x.1.2, x.2))
          (sigExecInterface.lowerQuery (cap e) q) (sigForgeCodec.enc t.1, t.2) := by
    intro q t
    have hw : wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
          sigExecInterface (fun _ _ => sigForgeCodec) ⟨e.secParam, cut e, C⟩
          (sigExecInterface.channel q, sigExecInterface.request q) (sigForgeCodec.enc t.1) =
        (fun res : sigExecSpec q × (SigSlots × (List Bool × ForgeState)) =>
            (sigExecInterface.reply q res.1, sigForgeCodec.enc res.2)) <$>
          ProbOracleComp.lowerWith sigOracleInterface (cut e)
            (forgeAct S e.secParam C q t.1) :=
      wordHandle_canonical (fun κ C => routeCorrupt C (sigForgeFamily S κ C))
        sigOracleInterface sigExecInterface (fun _ _ => sigForgeCodec)
        ⟨e.secParam, cut e, C⟩ q t.1
    rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query]
    simp only [hw, ProbOracleComp.runWith_map, PMF.map_comp, cutStep]
    rfl
  refine (ProbOracleComp.runWith_run_interpret
    (wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
      sigExecInterface (fun _ _ => sigForgeCodec) ⟨e.secParam, cut e, C⟩)
    (signStep S sk)
    (ProbOracleComp.simulate (sigExecInterface.lowerQuery (cap e)) (Z e.secParam e.aux))
    (sigForgeCodec.enc s) l).trans ?_
  rw [ProbOracleComp.runWith_simulate]
  exact (congrArg (PMF.map _) (ProbOracleComp.runWith_map_state
    (cutStep S e.secParam C sk (cut e) (cap e)) _
    (fun t : ForgeRun => (sigForgeCodec.enc t.1, t.2)) step (Z e.secParam e.aux)
    (s, l)).symm).trans (PMF.map_comp _ _ _)

/-- The joint state from which both forgers start on the challenge key `pk`: empty slots, no
registration, no signed message, no recorded forgery. -/
private abbrev forgeInit (pk : List Bool) : ForgeRun :=
  ((({} : SigSlots), (pk, ({} : ForgeState))), [])

/-- The run of `ucForger` against the signing oracle is a run of the environment against the
step function of the machine under the forger, as far as the recorded forgery and the list of
signed messages are concerned. -/
private theorem map_runWith_link_sigForgeMachine (S : WordSignatureScheme) (C : Finset (Fin 2))
    (κ : ℕ) (sk pk : List Bool) (prog : ProbOracleComp sigExecSpec Bool) :
    (ProbOracleComp.runWith (signStep S sk)
        ((sigForgeMachine S pk).runFrom ((routeCorrupt C (sigHybrid.toMachine κ C)).link prog)
          ({} : ForgeState)) []).map (fun x => (x.1.2.latch, x.2)) =
      (ProbOracleComp.runWith (forgeStep S κ C sk) prog (forgeInit pk)).map
        (fun x => (x.2.1.2.2.latch, x.2.2)) := by
  have hlink : (sigRouted κ C).link prog =
      Prod.fst <$> (sigRouted κ C).runFrom prog ({} : SigSlots) := by
    change (ProbOracleComp.sample (pure ({} : SigSlots)) >>= fun s =>
      Prod.fst <$> (sigRouted κ C).runFrom prog s) = _
    rw [ProbOracleComp.sample_pure, pure_bind]
  have hF : (routeCorrupt C (sigForgeFamily S κ C)).runFrom prog
        (({} : SigSlots), (pk, ({} : ForgeState))) =
      (fun x : (Bool × SigSlots) × ForgeState => (x.1.1, (x.1.2, (pk, x.2)))) <$>
        (sigForgeMachine S pk).runFrom ((sigRouted κ C).runFrom prog ({} : SigSlots))
          ({} : ForgeState) :=
    ((Machine.runFrom_map_state (routeCorrupt C (sigForgeFamily S κ C))
      ((sigRouted κ C).comp (sigForgeMachine S pk)) (Prod.map id fun fs => (pk, fs))
      (fun q s => (routeCorrupt_comp_handle C (sigHybrid.toMachine κ C) (sigForgeResource S) q
        _).trans (Machine.comp_handle_map_state (sigRouted κ C) (sigForgeResource S)
          (sigForgeMachine S pk) (fun fs => (pk, fs)) (fun _ _ => rfl) q s))
      prog (({} : SigSlots), ({} : ForgeState))).trans
      (congrArg (Functor.map _) (Machine.runFrom_comp (sigRouted κ C) (sigForgeMachine S pk)
        prog ({} : SigSlots) ({} : ForgeState)))).trans (Functor.map_map _ _ _)
  have h1 : (sigForgeMachine S pk).runFrom
        ((routeCorrupt C (sigHybrid.toMachine κ C)).link prog) ({} : ForgeState) =
      Prod.map Prod.fst id <$> (sigForgeMachine S pk).runFrom
        ((sigRouted κ C).runFrom prog ({} : SigSlots)) ({} : ForgeState) :=
    (congrArg (fun y => (sigForgeMachine S pk).runFrom y ({} : ForgeState)) hlink).trans
      (Machine.runFrom_map (sigForgeMachine S pk) Prod.fst
        ((sigRouted κ C).runFrom prog ({} : SigSlots)) ({} : ForgeState))
  have h2 : ProbOracleComp.runWith (signStep S sk)
        ((sigForgeMachine S pk).runFrom ((routeCorrupt C (sigHybrid.toMachine κ C)).link prog)
          ({} : ForgeState)) [] =
      (ProbOracleComp.runWith (signStep S sk)
        ((sigForgeMachine S pk).runFrom ((sigRouted κ C).runFrom prog ({} : SigSlots))
          ({} : ForgeState)) []).map (Prod.map (Prod.map Prod.fst id) id) :=
    (congrArg (fun y => ProbOracleComp.runWith (signStep S sk) y []) h1).trans
      (ProbOracleComp.runWith_map (signStep S sk) (Prod.map Prod.fst id) _ [])
  have h3 : ProbOracleComp.runWith (signStep S sk)
        ((routeCorrupt C (sigForgeFamily S κ C)).runFrom prog
          (({} : SigSlots), (pk, ({} : ForgeState)))) [] =
      (ProbOracleComp.runWith (signStep S sk)
        ((sigForgeMachine S pk).runFrom ((sigRouted κ C).runFrom prog ({} : SigSlots))
          ({} : ForgeState)) []).map
        (Prod.map (fun x : (Bool × SigSlots) × ForgeState => (x.1.1, (x.1.2, (pk, x.2)))) id) :=
    (congrArg (fun y => ProbOracleComp.runWith (signStep S sk) y []) hF).trans
      (ProbOracleComp.runWith_map (signStep S sk) _ _ [])
  have hstep : ProbOracleComp.runWith (signStep S sk)
        ((routeCorrupt C (sigForgeFamily S κ C)).runFrom prog
          (({} : SigSlots), (pk, ({} : ForgeState)))) [] =
      (ProbOracleComp.runWith (forgeStep S κ C sk) prog (forgeInit pk)).map
        fun x => ((x.1, x.2.1), x.2.2) :=
    ProbOracleComp.runWith_run_interpret _ (signStep S sk) prog _ []
  calc (ProbOracleComp.runWith (signStep S sk)
        ((sigForgeMachine S pk).runFrom ((routeCorrupt C (sigHybrid.toMachine κ C)).link prog)
          ({} : ForgeState)) []).map (fun x => (x.1.2.latch, x.2))
      = (ProbOracleComp.runWith (signStep S sk)
          ((sigForgeMachine S pk).runFrom ((sigRouted κ C).runFrom prog ({} : SigSlots))
            ({} : ForgeState)) []).map (fun x => (x.1.2.latch, x.2)) :=
        (congrArg (PMF.map fun x => (x.1.2.latch, x.2)) h2).trans (PMF.map_comp _ _ _)
    _ = (ProbOracleComp.runWith (signStep S sk)
          ((routeCorrupt C (sigForgeFamily S κ C)).runFrom prog
            (({} : SigSlots), (pk, ({} : ForgeState)))) []).map
          (fun y => (y.1.2.2.2.latch, y.2)) :=
        ((congrArg (PMF.map fun y : (Bool × (SigSlots × (List Bool × ForgeState))) ×
            List (List Bool) => (y.1.2.2.2.latch, y.2)) h3).trans (PMF.map_comp _ _ _)).symm
    _ = _ := (congrArg (PMF.map fun y : (Bool × (SigSlots × (List Bool × ForgeState))) ×
          List (List Bool) => (y.1.2.2.2.latch, y.2)) hstep).trans (PMF.map_comp _ _ _)

/-! ### The comparison -/

/-- The state of the signature protocol that matches the starting state of the forgers, for a
key pair of the scheme, is one of the initial states of the protocol. -/
private theorem toReal_forgeInit_mem_support (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) {pk sk : List Bool} (hkeys : (pk, sk) ∈ (S.keyGen κ).eval.support) :
    toReal sk (forgeInit pk) ∈ (corruptRouter C (sigProtocol S κ C)).init.eval.support := by
  have h : (corruptRouter C (sigProtocol S κ C)).init.eval =
      (S.keyGen κ).eval.bind fun keys => PMF.pure (({} : SigSlots), (keys, false)) := by
    change ProbComp.eval ((S.keyGen κ >>= fun keys => pure (keys, false)) >>= fun sP =>
      pure ({} : SigSlots) >>= fun sA => pure (sA, sP)) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [h]
  exact (PMF.mem_support_bind_iff _ _ _).mpr
    ⟨(pk, sk), hkeys, (PMF.mem_support_pure_iff _ _).mpr rfl⟩

/-- Cutting the replies of the signing oracle and reading the replies to the environment only up
to the reply cap `L` changes neither the recorded forgery nor the list of signed messages, along
a run on which the replies of the signature protocol fit `L` bits. -/
private theorem map_runWith_cutStep (S : WordSignatureScheme) (C : Finset (Fin 2)) (κ : ℕ)
    (sk pk : List Bool) {b L : ℕ} {σ : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)} {sO : σ}
    {prog : ProbOracleComp sigExecSpec Bool}
    (hfit : RepliesFitOn (corruptRouter C (sigProtocol S κ C)) WordInterface.empty
      sigExecInterface b L oracle prog (toReal sk (forgeInit pk)) sO) :
    (ProbOracleComp.runWith (cutStep S κ C sk L L) prog (forgeInit pk)).map
        (fun x => (x.2.1.2.2.latch, x.2.2)) =
      (ProbOracleComp.runWith (forgeStep S κ C sk) prog (forgeInit pk)).map
        (fun x => (x.2.1.2.2.latch, x.2.2)) := by
  have hcut : (ProbOracleComp.runWith
        (fun q t => (forgeStep S κ C sk q t).map fun x =>
          (sigExecInterface.decodeReply q ((sigExecInterface.reply q x.1).take L), x.2))
        prog (forgeInit pk)).map
        (fun x => (x.1, ((cutSlots L x.2.1.1, x.2.1.2), x.2.2))) =
      ProbOracleComp.runWith (cutStep S κ C sk L L) prog (forgeInit pk) :=
    ProbOracleComp.runWith_map_state _ (cutStep S κ C sk L L)
      (fun t : ForgeRun => ((cutSlots L t.1.1, t.1.2), t.2))
      (fun q t => cutStep_cutSlots S κ C sk (Nat.le_add_right L 3) q t) prog (forgeInit pk)
  have hlive : ∀ (q : SigExecQ) (t : ForgeRun), t.1.2.2.latch = none →
      ∀ (r : sigExecSpec q) (t' : ForgeRun) (sO' : σ),
      (r, t') ∈ (forgeStep S κ C sk q t).support →
      ((r, toReal sk t'), sO') ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith WordInterface.empty b
          (((corruptRouter C (sigProtocol S κ C)).handle q).run (toReal sk t))) sO').support :=
    fun q t hl r t' sO' h => mem_support_realAct_of_forgeStep S κ C sk b oracle q t hl r t' sO' h
  have hdead : ∀ (q : SigExecQ) (t : ForgeRun), ¬ t.1.2.2.latch = none →
      ∀ (r : sigExecSpec q) (t' : ForgeRun), (r, t') ∈ (forgeStep S κ C sk q t).support →
      ¬ t'.1.2.2.latch = none ∧ (t'.1.2.2.latch, t'.2) = (t.1.2.2.latch, t.2) := by
    intro q t hl r t' h
    obtain ⟨h1, h2⟩ := forgeStep_frozen S κ C sk q t (Option.ne_none_iff_isSome.mp hl) r t' h
    rw [h1, h2]
    exact ⟨hl, rfl⟩
  exact ((congrArg (PMF.map fun x => (x.2.1.2.2.latch, x.2.2)) hcut).symm.trans
    (PMF.map_comp _ _ _)).trans
    (map_runWith_window (mR := corruptRouter C (sigProtocol S κ C)) (iI := WordInterface.empty)
      (b := b) (L := L) (oracle := oracle) sigExecInterface (forgeStep S κ C sk)
      (fun t => t.1.2.2.latch = none) (toReal sk) (fun t => (t.1.2.2.latch, t.2)) hlive hdead
      hfit (forgeInit pk) rfl rfl)

/-- The unforgeability experiment as a run of the forger against the step function of the
signing oracle. -/
private theorem eval_eufCmaGame (S : WordSignatureScheme) (adv : Forger) (κ : ℕ) :
    (S.eufCmaGame adv κ).eval = (S.keyGen κ).eval.bind fun keys =>
      (ProbOracleComp.runWith (signStep S keys.2) (adv κ keys.1) []).map fun out =>
        !out.2.contains out.1.1 && S.verify keys.1 out.1.1 out.1.2 := by
  simp only [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  rfl

/-- The run of `ucForger` against the signing oracle, as a run of the environment against the
step function of the machine under the forger. -/
private theorem runWith_ucForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (κ : ℕ) (sk pk : List Bool) :
    ProbOracleComp.runWith (signStep S sk) (ucForger S C Z draw κ pk) [] =
      (draw κ).eval.bind fun z =>
        (ProbOracleComp.runWith (forgeStep S κ C sk) (Z κ z) (forgeInit pk)).map
          fun x => (x.2.1.2.2.latch.getD ([], []), x.2.2) := by
  refine (ProbOracleComp.runWith_sample_bind _ _ _ _).trans (congrArg _ (funext fun z => ?_))
  refine ((ProbOracleComp.runWith_bind (signStep S sk) _
      (fun out : Bool × ForgeState => pure (out.2.latch.getD ([], []))) []).trans
    (congrArg (PMF.bind _) (funext fun x => ProbOracleComp.runWith_pure _ _ _))).trans ?_
  exact ((PMF.map_comp
      (fun x : (Bool × ForgeState) × List (List Bool) => (x.1.2.latch, x.2)) _
      (fun y : Option (List Bool × List Bool) × List (List Bool) =>
        (y.1.getD ([], []), y.2))).symm.trans
    (congrArg (PMF.map _) (map_runWith_link_sigForgeMachine S C κ sk pk (Z κ z)))).trans
    (PMF.map_comp _ _ _)

/-- The run of `sigCutForger` against the signing oracle, as a run of the environment against
the cut and windowed step function. -/
private theorem runWith_sigCutForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (cap : EnvParam → ℕ) (κ : ℕ) (sk pk : List Bool) :
    ProbOracleComp.runWith (signStep S sk) (sigCutForger S C Z draw cap cap κ pk) [] =
      (draw κ).eval.bind fun z =>
        (ProbOracleComp.runWith (cutStep S κ C sk (cap ⟨κ, 0, z⟩) (cap ⟨κ, 0, z⟩)) (Z κ z)
          (forgeInit pk)).map fun x => (x.2.1.2.2.latch.getD ([], []), x.2.2) := by
  refine ((ProbOracleComp.runWith_map _ _ _ _).trans
    ((congrArg (PMF.map _) (ProbOracleComp.runWith_sample_bind _ _ _ _)).trans
      (PMF.map_bind _ _ _))).trans (congrArg _ (funext fun z => ?_))
  refine ((congrArg (PMF.map _) (runWith_wordRunFrom_sigForge S C Z cap cap ⟨κ, 0, z⟩ sk
    (({} : SigSlots), (pk, ({} : ForgeState))) [])).trans (PMF.map_comp _ _ _)).trans
    (congrArg (fun g => PMF.map g _) (funext fun x => ?_))
  change ((sigForgeCodec.decode (sigForgeCodec.enc x.2.1)).2.2.latch.getD ([], []), x.2.2) = _
  rw [sigForgeCodec.decode_enc]

/-- Library construction (no cited result): the forger `ucForger` of the security
reduction and the forger `sigCutForger`, which reads the replies of the signing oracle and the
replies to the environment only up to `cap`, win the unforgeability experiment with the same
probability, when the encoded replies of the corruption-routed signature protocol to the
environment `Z` fit `cap` on every run from an initial state of the protocol, against every
oracle. This is the condition inside `SigReplyFit`.

Until a forgery is recorded, the run under either forger is a run of the signature protocol with
the key pair of the experiment, with the same replies, so the replies fit `cap` and the cuts
remove nothing that is read. Once a forgery is recorded, the recorded forgery and the list of
signed messages do not change any more, whatever the replies are. -/
theorem eval_eufCmaGame_sigCutForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (cap : EnvParam → ℕ)
    (hfit : ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (sigProtocol S e.secParam C)).State),
      s0 ∈ (corruptRouter C (sigProtocol S e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (sigProtocol S e.secParam C)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound (cap e) oracle
        (Z e.secParam e.aux) s0 sO)
    (κ : ℕ) :
    (S.eufCmaGame (ucForger S C Z draw) κ).eval =
      (S.eufCmaGame (sigCutForger S C Z draw cap cap) κ).eval := by
  rw [eval_eufCmaGame, eval_eufCmaGame]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => congrArg (PMF.map _) ?_
  rw [runWith_ucForger, runWith_sigCutForger]
  refine congrArg _ (funext fun z => ?_)
  have hcore := map_runWith_cutStep S C κ keys.2 keys.1 (b := 0) (L := cap ⟨κ, 0, z⟩)
    (prog := Z κ z) (hfit ⟨κ, 0, z⟩ Unit (fun _ _ => PMF.pure ([], ())) () _
      (toReal_forgeInit_mem_support S κ C hkeys))
  exact ((PMF.map_comp (fun x : Bool × ForgeRun => (x.2.1.2.2.latch, x.2.2)) _
      (fun y : Option (List Bool × List Bool) × List (List Bool) =>
        (y.1.getD ([], []), y.2))).symm.trans
    (congrArg (PMF.map _) hcore.symm)).trans (PMF.map_comp _ _ _)

end Cslib.Crypto.Protocols.UC
